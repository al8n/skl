//! Differential fuzz model for `skl::versioned::SkipMap` and `skl::unsync::versioned::SkipMap`
//! with `Expires` trailers against `BTreeMap`.
//!
//! Byte 0 picks the configuration:
//! - bit 0: `sync` (`skl::versioned::SkipMap`) vs `unsync` (`skl::unsync::versioned::SkipMap`)
//! - bit 1: `Ascend` vs `Descend`
//! - bit 2: arena capacity (`16 KiB` vs `32 KiB`, exercising both steady state and `Error::Full`)
//!
//! Each subsequent 4-byte chunk `[op, key, ver, exp]` drives an operation or snapshot check
//! against a reference `BTreeMap<(u64, Reverse<u64>), (Option<u64>, u64)>`.
#![no_main]

use core::{cmp::Reverse, ops::Bound};
use std::collections::BTreeMap;

use libfuzzer_sys::fuzz_target;
use skl::{
  keyway::{Ascend, Descend},
  Error, Expires,
};

/// Base timestamp far in the future so `Expires::now()` never falsely expires live entries
/// during writes, while `valid_at(EXP_BASE + now)` deterministically tests live and expired states.
const EXP_BASE: u64 = 4_000_000_000_000;

/// Maximum operations decoded per input so libFuzzer maintains high throughput.
const MAX_OPS: usize = 256;

/// Visible entries at `(snapshot_ver, now)` in map order.
fn visible_model(
  model: &BTreeMap<(u64, Reverse<u64>), (Option<u64>, u64)>,
  snapshot_ver: u64,
  now: u64,
  descending: bool,
) -> Vec<(u64, u64, u64, u64)> {
  let mut out = Vec::new();
  let mut last_k = None;
  for (&(k, Reverse(v)), &(val, exp)) in model {
    if v > snapshot_ver {
      continue;
    }
    if last_k == Some(k) {
      continue;
    }
    last_k = Some(k);
    if let Some(val) = val {
      if now < exp {
        out.push((k, v, val, exp));
      }
    }
  }
  if descending {
    out.reverse();
  }
  out
}

/// All entries (including removals and expired entries) at `snapshot_ver` in map order.
fn all_model(
  model: &BTreeMap<(u64, Reverse<u64>), (Option<u64>, u64)>,
  snapshot_ver: u64,
  now: u64,
  descending: bool,
) -> Vec<(u64, u64, Option<u64>, u64, bool)> {
  let mut by_key: Vec<(u64, Vec<(u64, Option<u64>, u64, bool)>)> = Vec::new();
  for (&(k, Reverse(v)), &(val, exp)) in model {
    if v > snapshot_ver {
      continue;
    }
    let valid = now < exp;
    if let Some(last) = by_key.last_mut() {
      if last.0 == k {
        last.1.push((v, val, exp, valid));
        continue;
      }
    }
    by_key.push((k, vec![(v, val, exp, valid)]));
  }
  if descending {
    by_key.reverse();
  }
  let mut out = Vec::new();
  for (k, entries) in by_key {
    for (v, val, exp, valid) in entries {
      out.push((k, v, val, exp, valid));
    }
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

macro_rules! run_versioned {
  ($fn_name:ident, $($map:ident)::+, $cmp_ty:ty, $cmp_val:expr, $descending:expr) => {
    fn $fn_name(capacity: u32, ops: &[u8]) {
      let map =
        <$($map)::+<u64, u64, $cmp_ty, Expires>>::with_comparator(capacity, $cmp_val)
          .expect("map init");
      let mut model = BTreeMap::<(u64, Reverse<u64>), (Option<u64>, u64)>::new();
      let mut next_val = 1u64;

      for chunk in ops.chunks_exact(4).take(MAX_OPS) {
        let op = chunk[0] % 8;
        let key = u64::from(chunk[1] & 0x1F);
        let ver = u64::from(chunk[2] & 0x0F);
        let exp = u64::from(chunk[3] & 0x3F);
        let trailer = Expires::at(EXP_BASE + exp);

        match op {
          0 | 1 => {
            // Insert / overwrite at (key, ver).
            let val = next_val;
            next_val += 1;
            let expected_prev = model.get(&(key, Reverse(ver))).and_then(|&(old, _)| old);
            match map.insert_with_trailer(ver, key, val, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                model.insert((key, Reverse(ver)), (Some(val), exp));
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected insert error: {other}"),
            }
          }
          2 => {
            // get_or_insert at (key, ver).
            let val = next_val;
            next_val += 1;
            let expected_prev = model.get(&(key, Reverse(ver))).and_then(|&(old, _)| old);
            match map.get_or_insert_with_trailer(ver, key, val, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                if expected_prev.is_none() {
                  model.insert((key, Reverse(ver)), (Some(val), exp));
                }
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected get_or_insert error: {other}"),
            }
          }
          3 => {
            // Remove (tombstone) at (key, ver).
            let expected_prev = model.get(&(key, Reverse(ver))).and_then(|&(old, _)| old);
            match map.remove_with_trailer(ver, key, trailer) {
              Ok(prev) => {
                assert_eq!(prev.map(|e| e.value()), expected_prev);
                model
                  .entry((key, Reverse(ver)))
                  .and_modify(|slot| {
                    if slot.0.is_some() {
                      *slot = (None, exp);
                    }
                  })
                  .or_insert((None, exp));
              }
              Err(Error::Full { needs, left }) => {
                assert!(needs > 0 && needs + 7 > left);
              }
              Err(other) => panic!("unexpected remove error: {other}"),
            }
          }
          4 => {
            // Point lookup + bounds at (ver, now).
            let now = exp;
            let want = visible_model(&model, ver, now, $descending);
            let view = map.at(ver).valid_at(EXP_BASE + now);
            let expected_get = want.iter().copied().find(|&(k, _, _, _)| k == key);
            assert_eq!(view.contains(key), expected_get.is_some());
            assert_eq!(
              view.get(key).map(|e| (
                e.key(),
                e.version(),
                e.value(),
                e.trailer().seconds() - EXP_BASE
              )),
              expected_get
            );
            assert_eq!(
              view.first().map(|e| (
                e.key(),
                e.version(),
                e.value(),
                e.trailer().seconds() - EXP_BASE
              )),
              want.first().copied()
            );
            assert_eq!(
              view.last().map(|e| (
                e.key(),
                e.version(),
                e.value(),
                e.trailer().seconds() - EXP_BASE
              )),
              want.last().copied()
            );
          }
          5 => {
            // lower_bound and upper_bound checks at (ver, now).
            let now = exp;
            let want = visible_model(&model, ver, now, $descending);
            let view = map.valid_at(EXP_BASE + now).at(ver);
            for b in [Bound::Unbounded, Bound::Included(key), Bound::Excluded(key)] {
              let want_lo = want
                .iter()
                .copied()
                .find(|&(k, _, _, _)| in_order_range(k, b, Bound::Unbounded, $descending));
              assert_eq!(
                view.lower_bound(b).map(|e| (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE
                )),
                want_lo
              );
              let want_hi = want
                .iter()
                .copied()
                .rev()
                .find(|&(k, _, _, _)| in_order_range(k, Bound::Unbounded, b, $descending));
              assert_eq!(
                view.upper_bound(b).map(|e| (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE
                )),
                want_hi
              );
            }
          }
          6 => {
            // Range scan forwards & backwards at (ver, now).
            let now = exp;
            let a = key;
            let b = (key + u64::from(chunk[2] >> 4)).min(31);
            let (lo, hi) = if $descending && (chunk[0] & 0x80 == 0) {
              (b, a)
            } else {
              (a, b)
            };
            let want = visible_model(&model, ver, now, $descending);
            let expected: Vec<_> = want
              .iter()
              .copied()
              .filter(|&(k, _, _, _)| {
                in_order_range(k, Bound::Included(lo), Bound::Included(hi), $descending)
              })
              .collect();
            let view = map.at(ver).valid_at(EXP_BASE + now);
            let fwd: Vec<_> = view
              .range(lo..=hi)
              .map(|e| {
                (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE,
                )
              })
              .collect();
            let mut bwd: Vec<_> = view
              .range(lo..=hi)
              .rev()
              .map(|e| {
                (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE,
                )
              })
              .collect();
            bwd.reverse();
            assert_eq!(fwd, expected);
            assert_eq!(bwd, expected);
          }
          _ => {
            // Full `all()` view check including removals and expired entries.
            let now = exp;
            let expected = all_model(&model, ver, now, $descending);
            let view = map.at(ver).all().valid_at(EXP_BASE + now);
            let fwd: Vec<_> = view
              .iter()
              .map(|e| {
                (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE,
                  e.is_valid(),
                )
              })
              .collect();
            let mut bwd: Vec<_> = view
              .iter()
              .rev()
              .map(|e| {
                (
                  e.key(),
                  e.version(),
                  e.value(),
                  e.trailer().seconds() - EXP_BASE,
                  e.is_valid(),
                )
              })
              .collect();
            bwd.reverse();
            assert_eq!(fwd, expected);
            assert_eq!(bwd, expected);
          }
        }
      }

      // Final full-sweep verification across multiple snapshot versions and expiry times.
      assert_eq!(map.len(), model.len());
      assert_eq!(map.is_empty(), model.is_empty());
      for ver in [0u64, 4, 8, 15, u64::MAX] {
        for now in [0u64, 16, 32, 63, 64] {
          let want = visible_model(&model, ver, now, $descending);
          let view = map.at(ver).valid_at(EXP_BASE + now);
          let fwd: Vec<_> = view
            .iter()
            .map(|e| {
              (
                e.key(),
                e.version(),
                e.value(),
                e.trailer().seconds() - EXP_BASE,
              )
            })
            .collect();
          let mut bwd: Vec<_> = view
            .iter()
            .rev()
            .map(|e| {
              (
                e.key(),
                e.version(),
                e.value(),
                e.trailer().seconds() - EXP_BASE,
              )
            })
            .collect();
          bwd.reverse();
          assert_eq!(fwd, want);
          assert_eq!(bwd, want);
        }
      }
    }
  };
}

run_versioned!(run_sync_asc, skl::versioned::SkipMap, Ascend, Ascend, false);
run_versioned!(
  run_sync_desc,
  skl::versioned::SkipMap,
  Descend,
  Descend,
  true
);
run_versioned!(
  run_unsync_asc,
  skl::unsync::versioned::SkipMap,
  Ascend,
  Ascend,
  false
);
run_versioned!(
  run_unsync_desc,
  skl::unsync::versioned::SkipMap,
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
