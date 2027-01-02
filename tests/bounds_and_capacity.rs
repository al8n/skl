use core::ops::Bound;
use std::{
  collections::BTreeMap,
  panic::{catch_unwind, AssertUnwindSafe},
};

use skl::{
  unsync::{versioned::SkipMap as LocalVersionedSkipMap, SkipMap as LocalSkipMap},
  versioned::SkipMap as SyncVersionedSkipMap,
  Error, Out, SkipMap as SyncSkipMap, Stored,
};

const ARENA: u32 = 1 << 16;

fn pattern_bytes(len: usize, salt: u8) -> Vec<u8> {
  (0..len)
    .map(|i| (i.wrapping_mul(37) ^ (i >> 8) ^ usize::from(salt)) as u8)
    .collect()
}

macro_rules! unversioned_capacity_and_bounds {
  ($mod_name:ident, $map:ident) => {
    mod $mod_name {
      use super::*;

      #[test]
      fn arena_capacity_byte_sweep_across_header_and_first_entry() {
        let mut saw_too_small = false;
        let mut saw_full = false;
        let mut saw_inserted = false;
        let mut first_ok_cap: Option<u32> = None;

        for cap in 0..=1024u32 {
          match $map::<[u8], [u8]>::new(cap) {
            Err(Error::ArenaTooSmall) => {
              assert!(
                first_ok_cap.is_none(),
                "capacity {cap} failed with ArenaTooSmall after {first_ok_cap:?} succeeded"
              );
              saw_too_small = true;
            }
            Ok(map) => {
              first_ok_cap.get_or_insert(cap);
              assert!(map.is_empty());
              assert_eq!(map.len(), 0);
              match map.insert(b"k0", b"v0") {
                Ok(old) => {
                  assert!(old.is_none());
                  assert!(!map.is_empty());
                  assert_eq!(map.len(), 1);
                  assert_eq!(map.get(b"k0").unwrap().value(), b"v0");
                  saw_inserted = true;
                }
                Err(Error::Full { needs, left }) => {
                  assert!(needs > 0);
                  assert!(needs + 7 > left);
                  assert!(map.is_empty());
                  assert_eq!(map.len(), 0);
                  assert!(map.get(b"k0").is_none());
                  saw_full = true;
                }
                Err(other) => panic!("unexpected error at capacity {cap}: {other}"),
              }
            }
            Err(other) => panic!("unexpected new({cap}) error: {other}"),
          }
        }

        assert!(saw_too_small);
        assert!(saw_full);
        assert!(saw_inserted);

        let room = $map::<[u8], [u8]>::new(1024).unwrap();
        assert!(room.insert(b"k0", b"v0").unwrap().is_none());
        assert_eq!(room.get(b"k0").unwrap().value(), b"v0");
      }

      #[test]
      fn oversized_lengths_rejected_without_corrupting_remaining() {
        let map = $map::<[u8], [u8]>::new(8192).unwrap();
        assert!(map.insert(b"base", b"ok").unwrap().is_none());
        let rem_before = map.remaining();
        let len_before = map.len();

        let large_key = vec![b'k'; 70_000];
        assert!(matches!(
          map.insert(large_key.as_slice(), b"v"),
          Err(Error::Full { needs, left }) if needs >= 70_000 && left == rem_before
        ));
        assert!(matches!(
          map.get_or_insert(large_key.as_slice(), b"v"),
          Err(Error::Full { needs, left }) if needs >= 70_000 && left == rem_before
        ));

        let mut called = false;
        assert!(matches!(
          map.insert_with(b"new_a", usize::MAX, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::ValueTooLarge { .. })
        ));
        assert!(matches!(
          map.get_or_insert_with(b"new_b", usize::MAX, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::ValueTooLarge { .. })
        ));
        assert!(matches!(
          map.insert_with(b"base", usize::MAX, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::ValueTooLarge { .. })
        ));

        if usize::BITS > 32 {
          assert!(matches!(
            map.insert_with(b"new_c", u32::MAX as usize, |_out: Out<'_>| {
              called = true;
              Ok(())
            }),
            Err(Error::ValueTooLarge { .. })
          ));
          assert!(matches!(
            map.insert_with(b"new_d", u32::MAX as usize - 1, |_out: Out<'_>| {
              called = true;
              Ok(())
            }),
            Err(Error::EntryTooLarge { .. })
          ));
          assert!(matches!(
            map.get_or_insert_with(b"new_e", u32::MAX as usize - 1, |_out: Out<'_>| {
              called = true;
              Ok(())
            }),
            Err(Error::EntryTooLarge { .. })
          ));
        }

        assert!(matches!(
          map.insert_with(b"new_f", 1 << 20, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::Full { .. })
        ));
        assert!(!called);

        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert_eq!(map.get(b"base").unwrap().value(), b"ok");
        assert!(map.insert(b"after", b"fine").unwrap().is_none());
        assert_eq!(map.get(b"after").unwrap().value(), b"fine");
      }

      #[test]
      fn is_empty_and_len_accounting_across_mutations() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        assert!(map.is_empty());
        assert_eq!(map.len(), 0);

        assert!(map.remove(1).is_none());
        assert!(map.is_empty());
        assert_eq!(map.len(), 0);

        assert!(map.insert(10, 100).unwrap().is_none());
        assert!(!map.is_empty());
        assert_eq!(map.len(), 1);

        // Overwrite and duplicate conditional insert keep `len()` unchanged.
        assert_eq!(map.insert(10, 101).unwrap().unwrap().value(), 100);
        assert!(!map.is_empty());
        assert_eq!(map.len(), 1);

        assert_eq!(map.get_or_insert(10, 102).unwrap().unwrap().value(), 101);
        assert!(!map.is_empty());
        assert_eq!(map.len(), 1);

        // Absent removal leaves `is_empty()` and `len()` unchanged.
        assert!(map.remove(999).is_none());
        assert!(!map.is_empty());
        assert_eq!(map.len(), 1);

        assert!(map.get_or_insert(20, 200).unwrap().is_none());
        assert!(!map.is_empty());
        assert_eq!(map.len(), 2);

        assert!(map
          .insert_with(30, 8, |out: Out<'_>| <u64 as Stored>::encode(&300, out))
          .unwrap()
          .is_none());
        assert_eq!(map.get(30).unwrap().value(), 300);
        assert!(!map.is_empty());
        assert_eq!(map.len(), 3);

        // Removing and reviving an existing entry retains its slot in `len()`.
        assert_eq!(map.remove(10).unwrap().value(), 101);
        assert!(!map.is_empty());
        assert_eq!(map.len(), 3);
        assert!(map.remove(10).is_none());
        assert_eq!(map.len(), 3);
        assert!(map.insert(10, 105).unwrap().is_none());
        assert!(!map.is_empty());
        assert_eq!(map.len(), 3);
      }

      #[test]
      fn get_or_insert_with_skips_closure_and_allocation_when_live() {
        let map = $map::<[u8], [u8]>::new(ARENA).unwrap();
        assert!(map.insert(b"live", b"initial").unwrap().is_none());

        let rem_before = map.remaining();
        let len_before = map.len();
        let mut invoked = false;

        let kept = map
          .get_or_insert_with(b"live", 256, |mut out: Out<'_>| {
            invoked = true;
            out.put(b"should_not_run")
          })
          .unwrap()
          .unwrap();
        assert_eq!(kept.key(), b"live");
        assert_eq!(kept.value(), b"initial");
        assert!(!invoked);
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);

        // After removal, the same key is no longer live so the closure runs to revive it.
        assert_eq!(map.remove(b"live").unwrap().value(), b"initial");
        let mut revived_called = false;
        assert!(map
          .get_or_insert_with(b"live", 16, |mut out: Out<'_>| {
            revived_called = true;
            out.put(b"revived")
          })
          .unwrap()
          .is_none());
        assert!(revived_called);
        assert_eq!(map.get(b"live").unwrap().value(), b"revived");
      }

      #[test]
      fn writer_closure_panic_unwinds_and_reclaims_arena() {
        let map = $map::<[u8], [u8]>::new(ARENA).unwrap();
        assert!(map.insert(b"kept", b"steady").unwrap().is_none());

        // Panic on a new key via `insert_with`.
        let rem_before = map.remaining();
        let len_before = map.len();
        let res = catch_unwind(AssertUnwindSafe(|| {
          let _ = map.insert_with(b"panicked_insert", 128, |mut out: Out<'_>| {
            let _ = out.put(b"partial");
            panic!("writer panic on insert_with");
          });
        }));
        assert!(res.is_err());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert!(map.get(b"panicked_insert").is_none());
        assert_eq!(map.get(b"kept").unwrap().value(), b"steady");

        // Panic on a new key via `get_or_insert_with`.
        let res = catch_unwind(AssertUnwindSafe(|| {
          let _ = map.get_or_insert_with(b"panicked_get_or", 128, |mut out: Out<'_>| {
            let _ = out.put(b"partial");
            panic!("writer panic on get_or_insert_with");
          });
        }));
        assert!(res.is_err());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert!(map.get(b"panicked_get_or").is_none());

        // Panic when replacing an existing key leaves the prior value untouched.
        let res = catch_unwind(AssertUnwindSafe(|| {
          let _ = map.insert_with(b"kept", 128, |mut out: Out<'_>| {
            let _ = out.put(b"partial");
            panic!("writer panic on replace");
          });
        }));
        assert!(res.is_err());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert_eq!(map.get(b"kept").unwrap().value(), b"steady");

        // Previously panicked keys remain usable for subsequent inserts.
        assert!(map.insert(b"panicked_insert", b"ok1").unwrap().is_none());
        assert!(map.insert(b"panicked_get_or", b"ok2").unwrap().is_none());
        assert_eq!(map.get(b"panicked_insert").unwrap().value(), b"ok1");
        assert_eq!(map.get(b"panicked_get_or").unwrap().value(), b"ok2");
      }

      #[test]
      fn empty_and_large_values_round_trip() {
        let map = $map::<[u8], [u8]>::new(2 * 1024 * 1024).unwrap();
        let big_100k = pattern_bytes(100_000, 0x11);
        let big_512k = pattern_bytes(512 * 1024, 0x73);

        assert!(map.insert(b"k0_empty", b"").unwrap().is_none());
        assert!(map
          .insert(b"k1_100k", big_100k.as_slice())
          .unwrap()
          .is_none());
        assert!(map
          .insert_with(b"k2_512k", big_512k.len(), |mut out: Out<'_>| {
            out.put(big_512k.as_slice())
          })
          .unwrap()
          .is_none());

        assert_eq!(map.get(b"k0_empty").unwrap().value(), b"");
        assert_eq!(map.get(b"k1_100k").unwrap().value(), big_100k.as_slice());
        assert_eq!(map.get(b"k2_512k").unwrap().value(), big_512k.as_slice());

        let walked: Vec<(&[u8], usize)> = map.iter().map(|e| (e.key(), e.value().len())).collect();
        assert_eq!(
          walked,
          [
            (b"k0_empty".as_slice(), 0),
            (b"k1_100k".as_slice(), big_100k.len()),
            (b"k2_512k".as_slice(), big_512k.len()),
          ]
        );

        let old_big = map.insert(b"k2_512k", b"").unwrap().unwrap();
        assert_eq!(old_big.value(), big_512k.as_slice());
        assert_eq!(map.get(b"k2_512k").unwrap().value(), b"");

        let old_empty = map
          .insert(b"k0_empty", big_100k.as_slice())
          .unwrap()
          .unwrap();
        assert_eq!(old_empty.value(), b"");
        assert_eq!(map.get(b"k0_empty").unwrap().value(), big_100k.as_slice());
      }

      #[test]
      fn all_tombstone_map_is_empty_to_visible_queries_but_visible_in_all() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in 0u64..12 {
          map.insert(k * 10, k + 1).unwrap();
        }
        for k in [0u64, 11, 5, 1, 10, 6, 2, 9, 7, 3, 8, 4] {
          assert_eq!(map.remove(k * 10).unwrap().value(), k + 1);
        }

        assert!(!map.is_empty());
        assert_eq!(map.len(), 12);
        assert!(map.first().is_none());
        assert!(map.last().is_none());
        assert!(map.lower_bound(Bound::Unbounded).is_none());
        assert!(map.lower_bound(Bound::Included(0)).is_none());
        assert!(map.lower_bound(Bound::Excluded(0)).is_none());
        assert!(map.upper_bound(Bound::Unbounded).is_none());
        assert!(map.upper_bound(Bound::Included(110)).is_none());
        assert!(map.upper_bound(Bound::Excluded(110)).is_none());
        assert!(map.iter().next().is_none());
        assert!(map.iter().next_back().is_none());
        assert!(map.iter().rev().next().is_none());
        assert!(map.range(..).next().is_none());
        assert!(map.range(..).next_back().is_none());
        assert!(map.range(0..=110).next().is_none());

        let all_fwd: Vec<(u64, bool, Option<u64>)> = map
          .all()
          .iter()
          .map(|e| (e.key(), e.is_removed(), e.value()))
          .collect();
        let expected: Vec<(u64, bool, Option<u64>)> =
          (0u64..12).map(|k| (k * 10, true, None)).collect();
        assert_eq!(all_fwd, expected);

        let mut all_bwd: Vec<(u64, bool, Option<u64>)> = map
          .all()
          .iter()
          .rev()
          .map(|e| (e.key(), e.is_removed(), e.value()))
          .collect();
        all_bwd.reverse();
        assert_eq!(all_bwd, expected);
      }

      #[test]
      fn first_and_last_skip_removed_entries_at_both_ends() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30, 40, 50] {
          map.insert(k, k * 2).unwrap();
        }
        assert_eq!(map.first().unwrap().key(), 10);
        assert_eq!(map.last().unwrap().key(), 50);

        assert_eq!(map.remove(10).unwrap().value(), 20);
        assert_eq!(map.first().unwrap().key(), 20);
        assert_eq!(map.last().unwrap().key(), 50);

        assert_eq!(map.remove(20).unwrap().value(), 40);
        assert_eq!(map.first().unwrap().key(), 30);
        assert_eq!(map.last().unwrap().key(), 50);

        assert_eq!(map.remove(50).unwrap().value(), 100);
        assert_eq!(map.first().unwrap().key(), 30);
        assert_eq!(map.last().unwrap().key(), 40);

        assert_eq!(map.remove(40).unwrap().value(), 80);
        assert_eq!(map.first().unwrap().key(), 30);
        assert_eq!(map.last().unwrap().key(), 30);

        assert_eq!(map.remove(30).unwrap().value(), 60);
        assert!(map.first().is_none());
        assert!(map.last().is_none());

        assert!(map.insert(50, 500).unwrap().is_none());
        assert_eq!(map.first().unwrap().key(), 50);
        assert_eq!(map.last().unwrap().key(), 50);

        assert!(map.insert(10, 100).unwrap().is_none());
        assert_eq!(map.first().unwrap().key(), 10);
        assert_eq!(map.last().unwrap().key(), 50);
      }

      #[test]
      fn unbounded_gap_and_tombstone_lower_and_upper_bounds() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        let mut model = BTreeMap::<u64, u64>::new();
        for k in [10u64, 20, 30, 40, 50, 60] {
          map.insert(k, k + 100).unwrap();
          model.insert(k, k + 100);
        }
        for removed in [10u64, 30, 60] {
          assert!(map.remove(removed).is_some());
          model.remove(&removed);
        }

        assert_eq!(
          map
            .lower_bound(Bound::Unbounded)
            .map(|e| (e.key(), e.value())),
          Some((20, 120))
        );
        assert_eq!(
          map
            .upper_bound(Bound::Unbounded)
            .map(|e| (e.key(), e.value())),
          Some((50, 150))
        );

        let live: Vec<(u64, u64)> = model.into_iter().collect();
        for q in 0u64..=70 {
          let exp_ge = live.iter().copied().find(|&(k, _)| k >= q);
          let exp_gt = live.iter().copied().find(|&(k, _)| k > q);
          let exp_le = live.iter().copied().rfind(|&(k, _)| k <= q);
          let exp_lt = live.iter().copied().rfind(|&(k, _)| k < q);

          assert_eq!(
            map
              .lower_bound(Bound::Included(q))
              .map(|e| (e.key(), e.value())),
            exp_ge,
            "lower_bound(Included({q}))"
          );
          assert_eq!(
            map
              .lower_bound(Bound::Excluded(q))
              .map(|e| (e.key(), e.value())),
            exp_gt,
            "lower_bound(Excluded({q}))"
          );
          assert_eq!(
            map
              .upper_bound(Bound::Included(q))
              .map(|e| (e.key(), e.value())),
            exp_le,
            "upper_bound(Included({q}))"
          );
          assert_eq!(
            map
              .upper_bound(Bound::Excluded(q))
              .map(|e| (e.key(), e.value())),
            exp_lt,
            "upper_bound(Excluded({q}))"
          );
        }
      }
    }
  };
}

macro_rules! versioned_capacity_and_bounds {
  ($mod_name:ident, $map:ident) => {
    mod $mod_name {
      use super::*;

      #[test]
      fn arena_capacity_byte_sweep_across_header_and_first_entry() {
        let mut saw_too_small = false;
        let mut saw_full = false;
        let mut saw_inserted = false;
        let mut first_ok_cap: Option<u32> = None;

        for cap in 0..=1024u32 {
          match $map::<[u8], [u8]>::new(cap) {
            Err(Error::ArenaTooSmall) => {
              assert!(
                first_ok_cap.is_none(),
                "capacity {cap} failed with ArenaTooSmall after {first_ok_cap:?} succeeded"
              );
              saw_too_small = true;
            }
            Ok(map) => {
              first_ok_cap.get_or_insert(cap);
              assert!(map.is_empty());
              assert_eq!(map.len(), 0);
              match map.insert(1, b"k0", b"v0") {
                Ok(old) => {
                  assert!(old.is_none());
                  assert!(!map.is_empty());
                  assert_eq!(map.len(), 1);
                  assert_eq!(map.at(1).get(b"k0").unwrap().value(), b"v0");
                  saw_inserted = true;
                }
                Err(Error::Full { needs, left }) => {
                  assert!(needs > 0);
                  assert!(needs + 7 > left);
                  assert!(map.is_empty());
                  assert_eq!(map.len(), 0);
                  assert!(map.at(1).get(b"k0").is_none());
                  saw_full = true;
                }
                Err(other) => panic!("unexpected error at capacity {cap}: {other}"),
              }
            }
            Err(other) => panic!("unexpected new({cap}) error: {other}"),
          }
        }

        assert!(saw_too_small);
        assert!(saw_full);
        assert!(saw_inserted);

        let room = $map::<[u8], [u8]>::new(1024).unwrap();
        assert!(room.insert(1, b"k0", b"v0").unwrap().is_none());
        assert_eq!(room.at(1).get(b"k0").unwrap().value(), b"v0");
      }

      #[test]
      fn oversized_lengths_rejected_without_corrupting_remaining() {
        let map = $map::<[u8], [u8]>::new(8192).unwrap();
        assert!(map.insert(1, b"base", b"ok").unwrap().is_none());
        let rem_before = map.remaining();
        let len_before = map.len();

        let large_key = vec![b'k'; 70_000];
        assert!(matches!(
          map.insert(1, large_key.as_slice(), b"v"),
          Err(Error::Full { needs, left }) if needs >= 70_000 && left == rem_before
        ));

        let mut called = false;
        assert!(matches!(
          map.insert_with(2, b"new_a", usize::MAX, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::ValueTooLarge { .. })
        ));
        assert!(matches!(
          map.get_or_insert_with(2, b"new_b", usize::MAX, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::ValueTooLarge { .. })
        ));

        if usize::BITS > 32 {
          assert!(matches!(
            map.insert_with(2, b"new_c", u32::MAX as usize, |_out: Out<'_>| {
              called = true;
              Ok(())
            }),
            Err(Error::ValueTooLarge { .. })
          ));
          assert!(matches!(
            map.insert_with(2, b"new_d", u32::MAX as usize - 1, |_out: Out<'_>| {
              called = true;
              Ok(())
            }),
            Err(Error::EntryTooLarge { .. })
          ));
        }

        assert!(matches!(
          map.insert_with(2, b"new_e", 1 << 20, |_out: Out<'_>| {
            called = true;
            Ok(())
          }),
          Err(Error::Full { .. })
        ));
        assert!(!called);

        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert_eq!(map.at(1).get(b"base").unwrap().value(), b"ok");
        assert!(map.insert(2, b"after", b"fine").unwrap().is_none());
        assert_eq!(map.at(2).get(b"after").unwrap().value(), b"fine");
      }

      #[test]
      fn is_empty_and_len_accounting_across_versions() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        assert!(map.is_empty());
        assert_eq!(map.len(), 0);

        assert!(map.insert(1, 10, 100).unwrap().is_none());
        assert!(!map.is_empty());
        assert_eq!(map.len(), 1);

        assert_eq!(map.insert(1, 10, 101).unwrap().unwrap().value(), 100);
        assert_eq!(map.len(), 1);
        assert_eq!(map.get_or_insert(1, 10, 102).unwrap().unwrap().value(), 101);
        assert_eq!(map.len(), 1);

        // Distinct `(key, version)` increments `len()`.
        assert!(map.insert(2, 10, 200).unwrap().is_none());
        assert_eq!(map.len(), 2);
        assert!(map.insert(1, 20, 300).unwrap().is_none());
        assert_eq!(map.len(), 3);

        assert_eq!(map.remove(1, 10).unwrap().unwrap().value(), 101);
        assert_eq!(map.len(), 3);
        assert!(map.remove(1, 10).unwrap().is_none());
        assert_eq!(map.len(), 3);
      }

      #[test]
      fn get_or_insert_with_skips_closure_and_allocation_when_live() {
        let map = $map::<[u8], [u8]>::new(ARENA).unwrap();
        assert!(map.insert(5, b"live", b"v5").unwrap().is_none());

        let rem_before = map.remaining();
        let len_before = map.len();
        let mut invoked = false;

        let kept = map
          .get_or_insert_with(5, b"live", 256, |mut out: Out<'_>| {
            invoked = true;
            out.put(b"should_not_run")
          })
          .unwrap()
          .unwrap();
        assert_eq!(kept.value(), b"v5");
        assert!(!invoked);
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);

        // A distinct version invokes the closure and inserts a new entry.
        let mut new_ver_called = false;
        assert!(map
          .get_or_insert_with(6, b"live", 16, |mut out: Out<'_>| {
            new_ver_called = true;
            out.put(b"v6")
          })
          .unwrap()
          .is_none());
        assert!(new_ver_called);
        assert_eq!(map.at(6).get(b"live").unwrap().value(), b"v6");
        assert_eq!(map.at(5).get(b"live").unwrap().value(), b"v5");
      }

      #[test]
      fn writer_closure_panic_unwinds_and_reclaims_arena() {
        let map = $map::<[u8], [u8]>::new(ARENA).unwrap();
        assert!(map.insert(1, b"kept", b"steady").unwrap().is_none());

        let rem_before = map.remaining();
        let len_before = map.len();

        let res = catch_unwind(AssertUnwindSafe(|| {
          let _ = map.insert_with(2, b"panicked", 128, |mut out: Out<'_>| {
            let _ = out.put(b"partial");
            panic!("versioned writer panic");
          });
        }));
        assert!(res.is_err());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        assert!(map.at(2).get(b"panicked").is_none());
        assert_eq!(map.at(2).get(b"kept").unwrap().value(), b"steady");

        let res = catch_unwind(AssertUnwindSafe(|| {
          let _ = map.get_or_insert_with(3, b"panicked", 128, |mut out: Out<'_>| {
            let _ = out.put(b"partial");
            panic!("versioned get_or_insert_with panic");
          });
        }));
        assert!(res.is_err());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);

        assert!(map.insert(2, b"panicked", b"ok").unwrap().is_none());
        assert_eq!(map.at(2).get(b"panicked").unwrap().value(), b"ok");
      }

      #[test]
      fn empty_and_large_values_round_trip() {
        let map = $map::<[u8], [u8]>::new(2 * 1024 * 1024).unwrap();
        let big_100k = pattern_bytes(100_000, 0x22);
        let big_512k = pattern_bytes(512 * 1024, 0x99);

        assert!(map.insert(1, b"k0", b"").unwrap().is_none());
        assert!(map.insert(1, b"k1", big_100k.as_slice()).unwrap().is_none());
        assert!(map
          .insert_with(2, b"k1", big_512k.len(), |mut out: Out<'_>| {
            out.put(big_512k.as_slice())
          })
          .unwrap()
          .is_none());

        assert_eq!(map.at(1).get(b"k0").unwrap().value(), b"");
        assert_eq!(map.at(1).get(b"k1").unwrap().value(), big_100k.as_slice());
        assert_eq!(map.at(2).get(b"k1").unwrap().value(), big_512k.as_slice());
      }

      #[test]
      fn all_tombstone_snapshot_and_end_extrema() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30] {
          map.insert(1, k, k * 10).unwrap();
        }
        map.remove(2, 10).unwrap();
        map.remove(2, 30).unwrap();
        assert_eq!(map.at(1).first().unwrap().key(), 10);
        assert_eq!(map.at(1).last().unwrap().key(), 30);
        assert_eq!(map.at(2).first().unwrap().key(), 20);
        assert_eq!(map.at(2).last().unwrap().key(), 20);

        map.remove(2, 20).unwrap();
        let v2 = map.at(2);
        assert!(v2.first().is_none());
        assert!(v2.last().is_none());
        assert!(v2.lower_bound(Bound::Unbounded).is_none());
        assert!(v2.upper_bound(Bound::Unbounded).is_none());
        assert!(v2.iter().next().is_none());
        assert!(v2.iter().rev().next().is_none());
        assert!(v2.range(..).next().is_none());
        assert_eq!(map.at(1).iter().count(), 3);
        assert_eq!(map.all().iter().count(), 6);
      }
    }
  };
}

unversioned_capacity_and_bounds!(sync_unversioned, SyncSkipMap);
unversioned_capacity_and_bounds!(local_unversioned, LocalSkipMap);
versioned_capacity_and_bounds!(sync_versioned, SyncVersionedSkipMap);
versioned_capacity_and_bounds!(local_versioned, LocalVersionedSkipMap);
