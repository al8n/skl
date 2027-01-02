//! Differential fuzz model for `skl::SkipMap` and `skl::unsync::SkipMap`
//! with `Expires` trailers against `BTreeMap`.
//!
//! Byte 0 picks the configuration:
//! - bit 0: `sync` (`skl::SkipMap`) vs `unsync` (`skl::unsync::SkipMap`)
//! - bit 1: `Ascend` vs `Descend`
//! - bit 2: arena capacity (`16 KiB` vs `32 KiB`, exercising both steady state and `Error::Full`)
//!
//! Each subsequent 3-byte chunk `[op, key, exp]` drives an operation or query against `BTreeMap`.
#![no_main]

use core::ops::Bound;
use std::collections::BTreeMap;

use libfuzzer_sys::fuzz_target;
use skl::{
  keyway::{Ascend, Descend},
  Error, Expires,
};

const EXP_BASE: u64 = 4_000_000_000_000;
const MAX_OPS: usize = 256;

fn visible_model(
  model: &BTreeMap<u64, (Option<u64>, u64)>,
  now: u64,
  descending: bool,
) -> Vec<(u64, u64, u64)> {
  let mut out: Vec<_> = model
    .iter()
    .filter_map(|(&k, &(val, exp))| (now < exp).then_some(val.map(|v| (k, v, exp)))?)
    .collect();
  if descending {
    out.reverse();
  }
  out
}

fn in_order_range(k: u64, start: Bound<u64>, end: Bound<u64>, descending: bool) -> bool {
  let cmp = |a: u64, b: u64| {
    if descending {
      b.cmp(&a)
    } else {
      a.cmp(&b)
    }
  };
  let ge = match start {
    Bound::Unbounded => true,
    Bound::Included(s) => cmp(k, s) != core::cmp::Ordering::Less,
    Bound::Excluded(s) => cmp(k, s) == core::cmp::Ordering::Greater,
  };
  let le = match end {
    Bound::Unbounded => true,
    Bound::Included(e) => cmp(k, e) != core::cmp::Ordering::Greater,
    Bound::Excluded(e) => cmp(k, e) == core::cmp::Ordering::Less,
  };
  ge && le
}

macro_rules! run_unversioned {
  ($fn_name:ident, $($map:ident)::+, $cmp_ty:ty, $cmp_val:expr, $descending:expr) => {
    fn $fn_name(capacity: u32, ops: &[u8]) {
      let map =
        <$($map)::+<u64, u64, $cmp_ty, Expires>>::with_comparator(capacity, $cmp_val)
          .expect("map init");
      let mut model = BTreeMap::<u64, (Option<u64>, u64)>::new();
      let mut next_val = 1u64;

      for chunk in ops.chunks_exact(3).take(MAX_OPS) {
        let op = chunk[0] % 7;
        let key = u64::from(chunk[1] & 0x3F);
        let exp = u64::from(chunk[2] & 0x3F);
        let trailer = Expires::at(EXP_BASE + exp);

        match op {
          0 | 1 => {
            let val = next_val;
            next_val += 1;
            let expected_prev = model.get(&key).and_then(|&(old, _)| old);
            match map.insert_with_trailer(key, val, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                model.insert(key, (Some(val), exp));
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected insert error: {other}"),
            }
          }
          2 => {
            let val = next_val;
            next_val += 1;
            let expected_prev = model.get(&key).and_then(|&(old, _)| old);
            match map.get_or_insert_with_trailer(key, val, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                if expected_prev.is_none() {
                  model.insert(key, (Some(val), exp));
                }
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected get_or_insert error: {other}"),
            }
          }
          3 => {
            let expected_prev = model.get(&key).and_then(|&(old, _)| old);
            match map.remove_with_trailer(key, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                if let Some(slot) = model.get_mut(&key) {
                  if slot.0.is_some() {
                    *slot = (None, exp);
                  }
                }
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected remove error: {other}"),
            }
          }
          4 => {
            let now = exp;
            let want = visible_model(&model, now, $descending);
            let view = map.valid_at(EXP_BASE + now);
            let expected_get = want.iter().copied().find(|&(k, _, _)| k == key);
            assert_eq!(view.contains(key), expected_get.is_some());
            assert_eq!(
              view
                .get(key)
                .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE)),
              expected_get
            );
            assert_eq!(
              view
                .first()
                .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE)),
              want.first().copied()
            );
            assert_eq!(
              view
                .last()
                .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE)),
              want.last().copied()
            );
          }
          5 => {
            let now = exp;
            let want = visible_model(&model, now, $descending);
            let view = map.valid_at(EXP_BASE + now);
            for b in [Bound::Unbounded, Bound::Included(key), Bound::Excluded(key)] {
              let want_lo = want
                .iter()
                .copied()
                .find(|&(k, _, _)| in_order_range(k, b, Bound::Unbounded, $descending));
              assert_eq!(
                view
                  .lower_bound(b)
                  .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE)),
                want_lo
              );
              let want_hi = want
                .iter()
                .copied()
                .rev()
                .find(|&(k, _, _)| in_order_range(k, Bound::Unbounded, b, $descending));
              assert_eq!(
                view
                  .upper_bound(b)
                  .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE)),
                want_hi
              );
            }
          }
          _ => {
            let now = exp;
            let a = key;
            let b = (key + u64::from(chunk[0] >> 4)).min(63);
            let (lo, hi) = if $descending && (chunk[0] & 0x80 == 0) {
              (b, a)
            } else {
              (a, b)
            };
            let want = visible_model(&model, now, $descending);
            let expected: Vec<_> = want
              .iter()
              .copied()
              .filter(|&(k, _, _)| {
                in_order_range(k, Bound::Included(lo), Bound::Included(hi), $descending)
              })
              .collect();
            let view = map.valid_at(EXP_BASE + now);
            let fwd: Vec<_> = view
              .range(lo..=hi)
              .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE))
              .collect();
            let mut bwd: Vec<_> = view
              .range(lo..=hi)
              .rev()
              .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE))
              .collect();
            bwd.reverse();
            assert_eq!(fwd, expected);
            assert_eq!(bwd, expected);
          }
        }
      }

      assert_eq!(map.len(), model.len());
      assert_eq!(map.is_empty(), model.is_empty());
      for now in [0u64, 16, 32, 63, 64] {
        let want = visible_model(&model, now, $descending);
        let view = map.valid_at(EXP_BASE + now);
        let fwd: Vec<_> = view
          .iter()
          .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE))
          .collect();
        let mut bwd: Vec<_> = view
          .iter()
          .rev()
          .map(|e| (e.key(), e.value(), e.trailer().seconds() - EXP_BASE))
          .collect();
        bwd.reverse();
        assert_eq!(fwd, want);
        assert_eq!(bwd, want);

        // Also exercise Entry::next and Entry::prev cursor stepping.
        if let Some(mut cur) = view.first() {
          let mut walked = vec![(cur.key(), cur.value(), cur.trailer().seconds() - EXP_BASE)];
          while let Some(next) = cur.next() {
            walked.push((
              next.key(),
              next.value(),
              next.trailer().seconds() - EXP_BASE,
            ));
            cur = next;
          }
          assert_eq!(walked, want);
          let mut back = vec![(cur.key(), cur.value(), cur.trailer().seconds() - EXP_BASE)];
          while let Some(prev) = cur.prev() {
            back.push((
              prev.key(),
              prev.value(),
              prev.trailer().seconds() - EXP_BASE,
            ));
            cur = prev;
          }
          back.reverse();
          assert_eq!(back, want);
        }
      }
    }
  };
}

run_unversioned!(run_sync_asc, skl::SkipMap, Ascend, Ascend, false);
run_unversioned!(run_sync_desc, skl::SkipMap, Descend, Descend, true);
run_unversioned!(run_unsync_asc, skl::unsync::SkipMap, Ascend, Ascend, false);
run_unversioned!(
  run_unsync_desc,
  skl::unsync::SkipMap,
  Descend,
  Descend,
  true
);

fuzz_target!(|data: &[u8]| {
  let Some((&cfg, ops)) = data.split_first() else {
    return;
  };
  let capacity = if cfg & 4 != 0 { 16 * 1024 } else { 32 * 1024 };
  match cfg & 3 {
    0 => run_sync_asc(capacity, ops),
    1 => run_unsync_asc(capacity, ops),
    2 => run_sync_desc(capacity, ops),
    _ => run_unsync_desc(capacity, ops),
  }
});
