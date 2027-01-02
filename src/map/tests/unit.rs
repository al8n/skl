//! Unit and concurrency tests for unversioned `SkipMap` and `unsync::SkipMap`.

use core::ops::Bound;
use std::{string::String, vec::Vec};

use keyway::{Invalid, Natural, Out};
use rarena_allocator::segment::AnySegment as _;

#[cfg(feature = "std")]
use crate::SkipMap;
use crate::{error::Error, By, With};

#[cfg(feature = "std")]
use super::Ticking;
use super::{
  key, make_value, new_value, ByPersonId, FirstByte, LeU64, NoCase, Person, PersonStore,
  RejectingKey, RejectingVal, Ttl, ARENA_SIZE,
};

macro_rules! unversioned_suite {
  ($mod_name:ident, $map:path) => {
    mod $mod_name {
      use $map as Map;

      use super::*;

      #[test]
      fn empty() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let mut it = l.iter();

        assert!(it.seek_lower_bound(Bound::Unbounded).is_none());
        assert!(it.seek_upper_bound(Bound::Unbounded).is_none());
        assert!(it.seek_lower_bound(Bound::Included(b"aaa")).is_none());
        assert!(it.seek_upper_bound(Bound::Excluded(b"aaa")).is_none());
        assert!(it.seek_lower_bound(Bound::Excluded(b"aaa")).is_none());
        assert!(it.seek_upper_bound(Bound::Included(b"aaa")).is_none());
        assert!(l.first().is_none());
        assert!(l.last().is_none());
        assert!(l.get(b"aaa").is_none());
        assert!(!l.contains(b"aaa"));
        assert!(l.is_empty());
        assert_eq!(l.len(), 0);
        assert!(l.remaining() > 0);
        assert_eq!(l.discarded(), 0);
        l.check().unwrap();
      }

      #[test]
      fn discarded_tracks_dead_bytes() {
        let map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        assert_eq!(map.discarded(), 0);

        // Replacing a value discards the old value bytes.
        map.insert(b"k", b"12345678").unwrap();
        assert_eq!(map.discarded(), 0);
        map.insert(b"k", b"new").unwrap();
        assert_eq!(map.discarded(), 8);

        // Removing a key discards its value bytes.
        map.remove(b"k");
        assert_eq!(map.discarded(), 8 + 3);

        // An unused writer chunk tail that cannot be returned to the arena is discarded.
        let before = map.discarded();
        let mut writer = map.writer().with_chunk(512);
        writer.insert(b"w1", b"val").unwrap();
        map.insert(b"blocker", b"1").unwrap();
        drop(writer);
        assert!(map.discarded() > before + 300, "{}", map.discarded() - before);

        // A dropped reservation behind another write is discarded without a free list,
        // and reclaimed without increasing `discarded()` when a free list is enabled.
        let none: Map<[u8], [u8]> = crate::Builder::new(ARENA_SIZE)
          .with_freelist(crate::Freelist::None)
          .alloc()
          .unwrap();
        let res = none.reserve([(&b"big"[..], Some(&[7u8; 256][..]))]).unwrap();
        none.insert(b"pin", b"1").unwrap();
        let before_none = none.discarded();
        drop(res);
        assert!(none.discarded() >= before_none + 256);

        let opt: Map<[u8], [u8]> = crate::Builder::new(ARENA_SIZE)
          .with_freelist(crate::Freelist::Optimistic)
          .alloc()
          .unwrap();
        let res = opt.reserve([(&b"big"[..], Some(&[7u8; 256][..]))]).unwrap();
        opt.insert(b"pin", b"1").unwrap();
        let before_opt = opt.discarded();
        drop(res);
        assert_eq!(opt.discarded(), before_opt);
      }

      /// A type that refuses its own bytes breaks its contract. An order that looks at decoded keys
      /// cannot go on then, and the message says whose fault it is.
      #[test]
      #[should_panic(expected = "`Stored::decode` refused what `Stored::encode` gave")]
      fn a_type_that_refuses_its_own_query() {
        let map = Map::<RejectingKey, u64, _>::with_comparator(4096, By(Natural)).unwrap();
        map.insert(b"key", 1).unwrap();
        let _ = map.get(b"?key");
      }

      #[test]
      fn too_small_capacity() {
        assert!(matches!(Map::<[u8], [u8]>::new(0), Err(Error::ArenaTooSmall)));
        assert!(matches!(Map::<[u8], [u8]>::new(100), Err(Error::ArenaTooSmall)));
        assert!(matches!(Map::<[u8], [u8]>::new(600), Err(Error::ArenaTooSmall)));
      }

      #[test]
      fn full_preserves_map() {
        let l = Map::<[u8], [u8]>::new(1024).unwrap();
        let mut inserted = 0usize;
        let mut saw_full = false;

        for i in 0..100 {
          let k = key(i);
          let v = make_value(i);
          match l.get_or_insert(&k, &v) {
            Ok(old) => {
              assert!(old.is_none());
              inserted += 1;
            }
            Err(Error::Full { needs, left }) => {
              assert!(needs > left);
              saw_full = true;
              break;
            }
            Err(other) => panic!("unexpected error: {other}"),
          }
        }

        assert!(saw_full);
        assert_eq!(l.len(), inserted);
        for i in 0..inserted {
          assert_eq!(l.get(&key(i)).unwrap().value(), make_value(i).as_slice());
        }
        assert!(l.get(&key(inserted)).is_none());
        l.check().unwrap();
      }

      #[test]
      fn most_bounds_allocation() {
        assert_eq!(Map::<[u8], [u8]>::most(10, 20), 271 + 10 + 20);
        assert_eq!(
          Map::<[u8], [u8], keyway::Ascend, Ttl>::most(10, 20),
          271 + 8 + 10 + 20
        );

        let l = Map::<[u8], [u8]>::new(4096).unwrap();
        let mut i = 0usize;
        while l.remaining() >= Map::<[u8], [u8]>::most(5, 6) {
          l.insert(&key(i), &make_value(i)).unwrap();
          i += 1;
        }
        assert!(i > 0);
        assert_eq!(l.len(), i);
        l.check().unwrap();
      }

      #[test]
      fn basic() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        l.get_or_insert(b"key1", &make_value(1)).unwrap();
        l.get_or_insert(b"key3", &make_value(3)).unwrap();
        l.get_or_insert(b"key2", &make_value(2)).unwrap();

        {
          let mut it = l.iter();
          let ent = it.seek_lower_bound(Bound::Included(b"key1")).unwrap();
          assert_eq!(ent.key(), b"key1");
          assert_eq!(ent.value(), make_value(1).as_slice());
          let ent = it.seek_lower_bound(Bound::Included(b"key2")).unwrap();
          assert_eq!(ent.key(), b"key2");
          assert_eq!(ent.value(), make_value(2).as_slice());
          let ent = it.seek_lower_bound(Bound::Included(b"key3")).unwrap();
          assert_eq!(ent.key(), b"key3");
          assert_eq!(ent.value(), make_value(3).as_slice());
          assert_eq!(it.front().unwrap().key(), b"key3");
        }

        assert!(l.get_or_insert(b"a", b"").unwrap().is_none());
        let existing = l.get_or_insert(b"a", b"other").unwrap().unwrap();
        assert_eq!(existing.key(), b"a");
        assert_eq!(existing.value(), b"");

        assert!(l.get(b"key").is_none());
        assert_eq!(l.get(b"key1").unwrap().value(), make_value(1).as_slice());
        assert_eq!(l.get(b"key2").unwrap().value(), make_value(2).as_slice());
        assert_eq!(l.get(b"key3").unwrap().value(), make_value(3).as_slice());
        assert!(l.get(b"key4").is_none());
        l.check().unwrap();
      }

      #[test]
      fn get_and_bounds() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        l.get_or_insert(b"key1", &make_value(1)).unwrap();
        l.get_or_insert(b"key3", &make_value(3)).unwrap();
        l.get_or_insert(b"key2", &make_value(2)).unwrap();

        assert!(l.get(b"key").is_none());
        assert_eq!(l.get(b"key1").unwrap().value(), make_value(1).as_slice());
        assert_eq!(l.get(b"key2").unwrap().value(), make_value(2).as_slice());
        assert_eq!(l.get(b"key3").unwrap().value(), make_value(3).as_slice());
        assert!(l.get(b"key4").is_none());

        // gt (lower_bound Excluded)
        assert_eq!(l.lower_bound(Bound::Excluded(b"key")).unwrap().key(), b"key1");
        assert_eq!(l.lower_bound(Bound::Excluded(b"key1")).unwrap().key(), b"key2");
        assert_eq!(l.lower_bound(Bound::Excluded(b"key2")).unwrap().key(), b"key3");
        assert!(l.lower_bound(Bound::Excluded(b"key3")).is_none());

        // ge (lower_bound Included)
        assert_eq!(l.lower_bound(Bound::Included(b"key")).unwrap().key(), b"key1");
        assert_eq!(l.lower_bound(Bound::Included(b"key1")).unwrap().key(), b"key1");
        assert_eq!(l.lower_bound(Bound::Included(b"key2")).unwrap().key(), b"key2");
        assert_eq!(l.lower_bound(Bound::Included(b"key3")).unwrap().key(), b"key3");
        assert!(l.lower_bound(Bound::Included(b"key4")).is_none());

        // le (upper_bound Included)
        assert!(l.upper_bound(Bound::Included(b"key")).is_none());
        assert_eq!(l.upper_bound(Bound::Included(b"key1")).unwrap().key(), b"key1");
        assert_eq!(l.upper_bound(Bound::Included(b"key2")).unwrap().key(), b"key2");
        assert_eq!(l.upper_bound(Bound::Included(b"key3")).unwrap().key(), b"key3");
        assert_eq!(l.upper_bound(Bound::Included(b"key4")).unwrap().key(), b"key3");

        // lt (upper_bound Excluded)
        assert!(l.upper_bound(Bound::Excluded(b"key")).is_none());
        assert!(l.upper_bound(Bound::Excluded(b"key1")).is_none());
        assert_eq!(l.upper_bound(Bound::Excluded(b"key2")).unwrap().key(), b"key1");
        assert_eq!(l.upper_bound(Bound::Excluded(b"key3")).unwrap().key(), b"key2");
        assert_eq!(l.upper_bound(Bound::Excluded(b"key4")).unwrap().key(), b"key3");
        l.check().unwrap();
      }

      #[test]
      #[cfg(not(miri))]
      fn basic_large() {
        const N: usize = 1000;
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in 0..N {
          l.get_or_insert(&key(i), &new_value(i)).unwrap();
        }
        for i in 0..N {
          assert_eq!(l.get(&key(i)).unwrap().value(), new_value(i).as_slice());
        }
        assert_eq!(l.len(), N);
        l.check().unwrap();
      }

      #[test]
      fn an_empty_seek_ends_the_walk_until_the_next_seek() {
        macro_rules! check {
          ($walk:expr, $first:literal..=$last:literal) => {{
            let mut it = $walk;
            assert!(it.seek_lower_bound(Bound::Included(&key($last + 1))).is_none());
            assert!(it.next_back().is_none());
            assert!(it.next().is_none());
            assert!(it.seek_upper_bound(Bound::Included(&key($first - 1))).is_none());
            assert!(it.next().is_none());
            assert!(it.next_back().is_none());

            let found = it.seek_lower_bound(Bound::Included(&key(4))).unwrap();
            assert_eq!(found.key(), key(4).as_slice());
            assert_eq!(it.next().unwrap().key(), key(5).as_slice());
            assert_eq!(it.next_back().unwrap().key(), key($last).as_slice());
          }};
        }

        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in 1..=9 {
          l.insert(&key(i), &make_value(i)).unwrap();
        }
        check!(l.iter(), 1..=9);

        let (first, last) = (key(2), key(8));
        check!(l.range(first.as_slice()..=last.as_slice()), 2..=8);
      }

      #[test]
      fn iter_and_range_next_prev() {
        const N: usize = if cfg!(miri) { 30 } else { 100 };
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in (0..N).rev() {
          l.get_or_insert(&key(i), &make_value(i)).unwrap();
        }

        let mut it = l.iter();
        let mut ent = it.seek_lower_bound(Bound::Unbounded).unwrap();
        for i in 0..N {
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i).as_slice());
          if i != N - 1 {
            ent = it.next().unwrap();
          }
        }
        assert!(it.next().is_none());

        // `seek_upper_bound` sets the front cursor to the last matching entry; `prev()` walks back.
        let mut it = l.iter();
        let mut ent = it.seek_upper_bound(Bound::Unbounded).unwrap();
        assert!(it.next().is_none());
        assert!(it.next_back().is_none());
        for i in (0..N).rev() {
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i).as_slice());
          if i != 0 {
            ent = ent.prev().unwrap();
          }
        }
        assert!(ent.prev().is_none());

        let mut it = l.iter();
        for i in (0..N).rev() {
          let ent = it.next_back().unwrap();
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i).as_slice());
        }
        assert!(it.next_back().is_none());

        let mid = N / 2;
        let upper = key(mid);
        let mut i = 0;
        for ent in l.range(..=upper.as_slice()) {
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i).as_slice());
          i += 1;
        }
        assert_eq!(i, mid + 1);

        let lower = key(mid);
        let mut i = N;
        for ent in l.range(lower.as_slice()..).rev() {
          i -= 1;
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i).as_slice());
        }
        assert_eq!(i, mid);
        l.check().unwrap();
      }

      #[test]
      fn iter_seek_ge_and_lt() {
        const N: usize = if cfg!(miri) { 25 } else { 100 };
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in (0..N).rev() {
          let v = i * 10 + 1000;
          l.get_or_insert(&key(v), &make_value(v)).unwrap();
        }

        let mut it = l.iter();
        assert_eq!(it.seek_lower_bound(Bound::Included(b"")).unwrap().key(), key(1000).as_slice());
        assert_eq!(it.seek_lower_bound(Bound::Included(b"01000")).unwrap().key(), key(1000).as_slice());
        assert_eq!(it.seek_lower_bound(Bound::Included(b"01005")).unwrap().key(), key(1010).as_slice());
        assert_eq!(it.seek_lower_bound(Bound::Included(b"01010")).unwrap().key(), key(1010).as_slice());
        assert!(it.seek_lower_bound(Bound::Included(b"99999")).is_none());

        assert!(it.seek_upper_bound(Bound::Excluded(b"")).is_none());
        assert!(it.seek_upper_bound(Bound::Excluded(b"01000")).is_none());
        assert_eq!(it.seek_upper_bound(Bound::Excluded(b"01001")).unwrap().key(), key(1000).as_slice());
        let last_v = (N - 1) * 10 + 1000;
        assert_eq!(it.seek_upper_bound(Bound::Excluded(b"99999")).unwrap().key(), key(last_v).as_slice());

        l.get_or_insert(b"", b"").unwrap();
        assert_eq!(it.seek_lower_bound(Bound::Included(b"")).unwrap().key(), b"");
        assert!(it.seek_upper_bound(Bound::Excluded(b"")).is_none());
        assert_eq!(it.seek_upper_bound(Bound::Excluded(b"\x01")).unwrap().key(), b"");
        l.check().unwrap();
      }

      #[test]
      fn range_seeks() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in 1..10 {
          l.get_or_insert(&key(i), &make_value(i)).unwrap();
        }

        let k3 = key(3);
        let k7 = key(7);
        let mut it = l.range(k3.as_slice()..k7.as_slice()).clone();

        for i in 3..=6 {
          let ent = it.seek_lower_bound(Bound::Included(&key(i))).unwrap();
          assert_eq!(ent.key(), key(i).as_slice());
        }
        for i in 1..3 {
          let ent = it.seek_lower_bound(Bound::Included(&key(i))).unwrap();
          assert_eq!(ent.key(), key(3).as_slice());
        }
        for i in 7..10 {
          assert!(it.seek_lower_bound(Bound::Included(&key(i))).is_none());
          let ent = it.seek_upper_bound(Bound::Included(&key(i))).unwrap();
          assert_eq!(ent.key(), key(6).as_slice());
        }

        assert_eq!(it.seek_lower_bound(Bound::Included(&key(6))).unwrap().key(), key(6).as_slice());
        assert!(it.next().is_none());
        assert_eq!(it.seek_upper_bound(Bound::Included(&key(6))).unwrap().key(), key(6).as_slice());
        assert!(it.next().is_none());

        for i in 4..=7 {
          let ent = it.seek_upper_bound(Bound::Excluded(&key(i))).unwrap();
          assert_eq!(ent.key(), key(i - 1).as_slice());
        }
        for i in 1..4 {
          assert!(it.seek_upper_bound(Bound::Excluded(&key(i))).is_none());
        }
        assert_eq!(it.seek_upper_bound(Bound::Excluded(&key(4))).unwrap().key(), key(3).as_slice());
        assert_eq!(it.next_back().unwrap().key(), key(6).as_slice());
        l.check().unwrap();
      }

      #[test]
      fn iter_and_range_latest() {
        const N: usize = if cfg!(miri) { 20 } else { 100 };
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for i in 0..N {
          l.get_or_insert(&key(i), &make_value(i)).unwrap();
        }
        for i in (N / 2)..N {
          l.insert(&key(i), &make_value(i + 1000)).unwrap();
        }
        for i in 0..(N / 2) {
          l.insert(&key(i), &make_value(i + 1000)).unwrap();
        }

        for (i, ent) in l.iter().enumerate() {
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i + 1000).as_slice());
        }
        let mut count = 0;
        for (i, ent) in l.range(..).enumerate() {
          assert_eq!(ent.key(), key(i).as_slice());
          assert_eq!(ent.value(), make_value(i + 1000).as_slice());
          count += 1;
        }
        assert_eq!(count, N);
        l.check().unwrap();
      }

      #[test]
      fn insert_replaces_and_returns_old() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let k = 0u64.to_le_bytes();
        for i in 0..50 {
          let v = new_value(i);
          let old = l.insert(&k, &v).unwrap();
          if i == 0 {
            assert!(old.is_none());
          } else {
            let old = old.unwrap();
            assert_eq!(old.key(), k.as_slice());
            assert_eq!(old.value(), new_value(i - 1).as_slice());
          }
        }
        assert_eq!(l.get(&k).unwrap().value(), new_value(49).as_slice());
        assert_eq!(l.len(), 1);
        l.check().unwrap();
      }

      #[test]
      fn insert_with_and_get_or_insert_with() {
        let l = Map::<str, str>::new(ARENA_SIZE).unwrap();
        assert!(l
          .get_or_insert_with("alice", 10, |mut out: Out<'_>| {
            out.put(b"hello ")?;
            out.put(b"ada")
          })
          .unwrap()
          .is_none());
        assert_eq!(l.get("alice").unwrap().value(), "hello ada");

        let kept = l
          .get_or_insert_with("alice", 5, |mut out: Out<'_>| out.put(b"other"))
          .unwrap()
          .unwrap();
        assert_eq!(kept.value(), "hello ada");

        let old = l
          .insert_with("alice", 16, |mut out: Out<'_>| {
            let buf = out.zeros(5)?;
            buf.copy_from_slice(b"world");
            Ok(())
          })
          .unwrap()
          .unwrap();
        assert_eq!(old.value(), "hello ada");
        assert_eq!(l.get("alice").unwrap().value(), "world");

        // Writing invalid UTF-8 for `V = str` returns `Error::Invalid` and leaves the map intact.
        let before_len = l.len();
        let err = l
          .insert_with("alice", 4, |mut out: Out<'_>| out.put(&[0xff, 0xfe]))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(_)));
        assert_eq!(l.get("alice").unwrap().value(), "world");
        assert_eq!(l.len(), before_len);

        let err = l
          .insert_with("bob", 4, |mut out: Out<'_>| out.put(&[0xff, 0xfe]))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(_)));
        assert!(l.get("bob").is_none());
        assert_eq!(l.len(), before_len);

        // Overflowing `size` returns `Error::Invalid` and leaves the map intact.
        let err = l
          .get_or_insert_with("carol", 2, |mut out: Out<'_>| out.put(b"too long"))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(_)));
        assert!(l.get("carol").is_none());
        assert_eq!(l.len(), before_len);

        // Explicit user `Invalid` error leaves the map intact.
        let err = l
          .insert_with("dave", 4, |_out: Out<'_>| Err(Invalid::new("rejected")))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(inv) if inv.why() == "rejected"));
        assert!(l.get("dave").is_none());
        assert_eq!(l.len(), before_len);
        l.check().unwrap();
      }

      #[test]
      fn remove_semantics() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();

        // Removing an absent key writes nothing and returns `None`.
        let rem_before = l.remaining();
        assert!(l.remove(b"missing").is_none());
        assert_eq!(l.len(), 0);
        assert_eq!(l.remaining(), rem_before);

        const N: usize = if cfg!(miri) { 20 } else { 100 };
        for i in 0..N {
          l.insert(&key(i), &new_value(i)).unwrap();
        }
        for i in 0..N {
          let old = l.remove(&key(i)).unwrap();
          assert_eq!(old.key(), key(i).as_slice());
          assert_eq!(old.value(), new_value(i).as_slice());
          // Second remove sees already removed and returns `None`.
          assert!(l.remove(&key(i)).is_none());
        }
        for i in 0..N {
          assert!(l.get(&key(i)).is_none());
          let all = l.all().get(&key(i)).unwrap();
          assert!(all.is_removed());
          assert!(all.value().is_none());
        }
        // Re-inserting over a removed entry returns `None` (no prior live value).
        assert!(l.insert(&key(0), b"revived").unwrap().is_none());
        assert_eq!(l.get(&key(0)).unwrap().value(), b"revived");
        l.check().unwrap();
      }

      #[test]
      fn typed_and_custom_orders() {
        // README example shape: `str -> u64`, plain types with deref coercion and literal inference.
        let map = Map::<str, u64>::new(1 << 16).unwrap();
        let ada = String::from("ada");
        assert!(map.insert(&ada, 36).unwrap().is_none());
        assert!(map.insert("grace", 85).unwrap().is_none());
        assert_eq!(map.get(&ada).map(|e| e.value()), Some(36));
        assert_eq!(map.get("grace").map(|e| e.value()), Some(85));
        let keys: Vec<_> = map.range("b"..).map(|e| (e.key(), e.value())).collect();
        assert_eq!(keys, [("grace", 85)]);
        map.check().unwrap();

        // `LeU64` (`ORDERED = false`) with `By(Natural)`.
        let nums =
          Map::<LeU64, u64, By<Natural>>::with_comparator(1 << 16, By(Natural)).unwrap();
        for n in [1000u64, 1, 256, 2, 65535, 0] {
          nums.insert(n, n * 10).unwrap();
        }
        let ordered: Vec<_> = nums.iter().map(|e| (e.key(), e.value())).collect();
        assert_eq!(
          ordered,
          [(0, 0), (1, 10), (2, 20), (256, 2560), (1000, 10000), (65535, 655350)]
        );
        let back: Vec<_> = nums.iter().rev().map(|e| e.key()).collect();
        assert_eq!(back, [65535, 1000, 256, 2, 1, 0]);
        nums.check().unwrap();

        // `By(NoCase)` case-insensitive ordering over `str`.
        let names = Map::<str, u64, By<NoCase>>::with_comparator(1 << 16, By(NoCase)).unwrap();
        names.insert("Ada", 1).unwrap();
        let old = names.insert("ADA", 2).unwrap().unwrap();
        assert_eq!(old.key(), "Ada");
        assert_eq!(old.value(), 1);
        assert_eq!(names.get("ada").unwrap().value(), 2);
        names.check().unwrap();
      }

      #[test]
      fn trailer_and_remove_with_trailer_full() {
        let map = Map::<str, u64, keyway::Ascend, Ttl>::new(4096).unwrap();
        map.insert_with_trailer("a", 1, Ttl(10)).unwrap();
        map.insert_with_trailer("b", 2, Ttl(20)).unwrap();
        map.insert_with_trailer("c", 3, Ttl(30)).unwrap();

        // Absent key: `remove_with_trailer` writes nothing.
        let rem_before = map.remaining();
        assert!(map.remove_with_trailer("missing", Ttl(99)).unwrap().is_none());
        assert_eq!(map.remaining(), rem_before);

        // `valid_at(now)` filters expired entries and preserves `now` across `next`/`prev`.
        let v15 = map.valid_at(15);
        assert!(v15.get("a").is_none());
        let b = v15.get("b").unwrap();
        assert_eq!(b.value(), 2);
        assert_eq!(b.trailer(), Ttl(20));
        assert!(b.is_valid());
        assert_eq!(b.next().unwrap().key(), "c");
        assert!(b.prev().is_none());

        // `all()` shows expired and removed entries with their trailers and `is_valid()`.
        let removed = map.remove_with_trailer("b", Ttl(100)).unwrap().unwrap();
        assert_eq!(removed.value(), 2);
        assert_eq!(removed.trailer(), Ttl(20));

        let b_all = map.all().valid_at(15).get("b").unwrap();
        assert!(b_all.is_removed());
        assert!(b_all.value().is_none());
        assert_eq!(b_all.trailer(), Ttl(100));
        assert!(b_all.is_valid());

        let a_all = map.all().valid_at(15).get("a").unwrap();
        assert!(!a_all.is_removed());
        assert_eq!(a_all.value(), Some(1));
        assert_eq!(a_all.trailer(), Ttl(10));
        assert!(!a_all.is_valid());

        // Full map refuses `remove_with_trailer` and leaves the entry intact.
        let tight = Map::<[u8], [u8], keyway::Ascend, Ttl>::new(1024).unwrap();
        tight
          .insert_with_trailer(&key(0), b"1234567890", Ttl(100))
          .unwrap();
        for i in 1..100 {
          if tight
            .insert_with_trailer(&key(i), b"1234567890", Ttl(100))
            .is_err()
          {
            break;
          }
        }
        // Drain remaining space below 8 bytes by overwriting `key(0)` (needs no node header).
        let expected_zero = if tight.remaining() >= 8 {
          let fill = std::vec![b'x'; tight.remaining() - 8];
          tight
            .insert_with_trailer(&key(0), &fill, Ttl(100))
            .unwrap();
          fill
        } else {
          b"1234567890".to_vec()
        };
        assert!(tight.remaining() < 8);
        let res = tight.remove_with_trailer(&key(0), Ttl(200));
        assert!(matches!(res, Err(Error::Full { .. })));
        assert_eq!(
          tight.valid_at(0).get(&key(0)).unwrap().value(),
          expected_zero.as_slice()
        );
        tight.check().unwrap();
        map.check().unwrap();
      }

      /// An entry begins at a multiple of eight. So a map can have as many bytes as it needs, and no
      /// room for it. What the error says has to make sense then too.
      #[test]
      fn a_full_map_needs_more_than_it_has() {
        // An entry on one level has 24 bytes beside its key and its value, and so this has 33.
        let (key, value) = (b"key", b"values");
        let mut at_the_wrong_place = 0;
        for (rest, way) in (0..72).flat_map(|rest| [(rest, 0), (rest, 1), (rest, 2)]) {
          let map = Map::<[u8], [u8]>::new(1024).unwrap();
          let taken = map.remaining() - rest;
          let mut bytes = map.arena().alloc_uninit(taken as u32).unwrap();
          bytes.fill_zero(taken).unwrap();
          bytes.commit();

          let full = match way {
            0 => map.insert(key, value).map(|_| ()),
            1 => map.writer().insert(key, value).map(|_| ()),
            _ => map.reserve([(&key[..], Some(&value[..]))]).map(|_| ()),
          };
          match full {
            Ok(()) => assert!(rest >= 33),
            Err(Error::Full { needs, left }) => {
              assert!(needs > left && left == rest, "needs {needs}, {left} left");
              at_the_wrong_place += usize::from(needs - 7 <= left);
            }
            Err(error) => panic!("{error}"),
          }
        }
        assert!(at_the_wrong_place > 0);
      }

      /// If the clock were asked a second time, an entry could come back as the one that is there, and
      /// say of itself that it is not.
      #[cfg(feature = "std")]
      #[test]
      fn one_look_at_the_clock_decides() {
        let map = Map::<str, u64, keyway::Ascend, Ticking>::new(4096).unwrap();
        let mut writer = map.writer();
        for (key, by_writer) in [("a", false), ("b", true)] {
          // A new key, which needs no look at the clock. It is there for one look more.
          let until = Ticking::next() + 1;
          map.insert_with_trailer(key, 1, Ticking(until)).unwrap();
          assert_eq!(Ticking::next() + 1, until);
          let kept = if by_writer {
            writer.get_or_insert_with_trailer(key, 2, Ticking(until))
          } else {
            map.get_or_insert_with_trailer(key, 2, Ticking(until))
          };
          let kept = kept.unwrap().unwrap();
          assert_eq!((kept.value(), kept.is_valid()), (1, true));
          assert_eq!(Ticking::next(), until);
        }
      }

      #[test]
      fn expired_trailer_writes_and_removals() {
        // `Ttl::now()` is `0`, so `Ttl(0)` is already expired (`0 < 0 == false`).
        let map = Map::<str, u64, keyway::Ascend, Ttl>::new(4096).unwrap();

        assert!(map
          .insert_with_trailer("k", 1, Ttl(0))
          .unwrap()
          .is_none());
        assert!(map.get("k").is_none());
        let expired = map.all().get("k").unwrap();
        assert_eq!(expired.value(), Some(1));
        assert!(!expired.is_valid());

        // Replacing an expired entry returns `Ok(None)`, not the expired entry.
        assert!(map
          .insert_with_trailer("k", 2, Ttl(0))
          .unwrap()
          .is_none());
        assert_eq!(map.all().get("k").unwrap().value(), Some(2));
        assert_eq!(map.all().get("k").unwrap().trailer(), Ttl(0));

        // `get_or_insert_with_trailer` overwrites an expired entry instead of keeping it.
        assert!(map
          .get_or_insert_with_trailer("k", 3, Ttl(10))
          .unwrap()
          .is_none());
        assert_eq!(map.get("k").unwrap().value(), 3);
        assert_eq!(map.get("k").unwrap().trailer(), Ttl(10));

        // Once live, `get_or_insert_with_trailer` keeps the live entry.
        let kept = map
          .get_or_insert_with_trailer("k", 4, Ttl(20))
          .unwrap()
          .unwrap();
        assert_eq!(kept.value(), 3);
        assert_eq!(kept.trailer(), Ttl(10));

        // Replacing the live entry with an expired one returns the old live entry.
        let prev = map
          .insert_with_trailer("k", 5, Ttl(0))
          .unwrap()
          .unwrap();
        assert_eq!(prev.value(), 3);
        assert_eq!(prev.trailer(), Ttl(10));

        // Removing an expired entry records the removal trailer and returns `Ok(None)`.
        assert!(map.remove_with_trailer("k", Ttl(99)).unwrap().is_none());
        let removed = map.all().get("k").unwrap();
        assert!(removed.is_removed());
        assert_eq!(removed.trailer(), Ttl(99));
        assert!(removed.is_valid());
        map.check().unwrap();
      }

      #[test]
      fn remove_absent_key_in_present_with_group_writes_nothing() {
        let map =
          Map::<[u8], u64, With<keyway::Ascend, FirstByte>>::with_comparator(
            4096,
            With(keyway::Ascend, FirstByte),
          )
          .unwrap();
        map.insert(b"a1", 1).unwrap();
        map.insert(b"a3", 3).unwrap();
        map.insert(b"b1", 10).unwrap();

        // `get(b"a2")` finds `"a3"` (first equivalent from probe on), while `"a2"` is absent.
        assert_eq!(map.get(b"a2").unwrap().key(), b"a3");
        let len_before = map.len();
        let rem_before = map.remaining();

        // Removing absent keys in the same equivalence group writes nothing and returns `None`.
        assert!(map.remove(b"a2").is_none());
        assert!(map.remove(b"a0").is_none());
        assert_eq!(map.len(), len_before);
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.all().iter().count(), 3);
        assert_eq!(map.get(b"a1").unwrap().value(), 1);
        assert_eq!(map.get(b"a3").unwrap().value(), 3);
        map.check().unwrap();

        // Same invariant for `remove_with_trailer`.
        let tmap =
          Map::<[u8], u64, With<keyway::Ascend, FirstByte>, Ttl>::with_comparator(
            4096,
            With(keyway::Ascend, FirstByte),
          )
          .unwrap();
        tmap.insert_with_trailer(b"a1", 1, Ttl(10)).unwrap();
        tmap.insert_with_trailer(b"a3", 3, Ttl(30)).unwrap();
        let tlen_before = tmap.len();
        let trem_before = tmap.remaining();
        assert!(tmap.remove_with_trailer(b"a2", Ttl(50)).unwrap().is_none());
        assert!(tmap.remove_with_trailer(b"a0", Ttl(50)).unwrap().is_none());
        assert_eq!(tmap.len(), tlen_before);
        assert_eq!(tmap.remaining(), trem_before);
        assert_eq!(tmap.get(b"a1").unwrap().value(), 1);
        assert_eq!(tmap.get(b"a3").unwrap().value(), 3);
        tmap.check().unwrap();
      }

      #[test]
      fn heap_backed_range_bounds() {
        let map = Map::<[u8], u64>::new(16 * 1024).unwrap();
        let k64 = std::vec![b'a'; 64]; // inline boundary (`INLINE_BYTES == 64`)
        let k65 = std::vec![b'b'; 65]; // heap path (`> 64`)
        let k80 = std::vec![b'c'; 80];
        let k100 = std::vec![b'd'; 100];
        let k101 = std::vec![b'e'; 101];

        for (k, v) in [
          (&k64, 1u64),
          (&k65, 2),
          (&k80, 3),
          (&k100, 4),
          (&k101, 5),
        ] {
          map.insert(k.as_slice(), v).unwrap();
        }

        // Mixed inline start + heap end.
        let fwd: Vec<u64> = map
          .range(k64.as_slice()..=k100.as_slice())
          .map(|e| e.value())
          .collect();
        let bwd: Vec<u64> = map
          .range(k64.as_slice()..=k100.as_slice())
          .rev()
          .map(|e| e.value())
          .collect();
        assert_eq!(fwd, [1, 2, 3, 4]);
        assert_eq!(bwd, [4, 3, 2, 1]);

        // Both ends on the heap, including `Clone` and seeks.
        let mut r1 = map.range(k65.as_slice()..k101.as_slice());
        assert_eq!(r1.next().unwrap().value(), 2);
        let mut r2 = r1.clone();
        assert_eq!(r1.next().unwrap().value(), 3);
        assert_eq!(r1.next().unwrap().value(), 4);
        assert!(r1.next().is_none());

        assert_eq!(r2.next_back().unwrap().value(), 4);
        assert_eq!(r2.next_back().unwrap().value(), 3);
        assert!(r2.next_back().is_none());

        let mut r3 = map.range(k65.as_slice()..=k100.as_slice());
        assert_eq!(
          r3.seek_lower_bound(Bound::Included(k64.as_slice()))
            .unwrap()
            .value(),
          2
        );
        assert_eq!(
          r3.seek_upper_bound(Bound::Excluded(k101.as_slice()))
            .unwrap()
            .value(),
          4
        );
        map.check().unwrap();
      }

      #[test]
      fn unencodable_keys_and_values_handling() {
        let map = Map::<RejectingKey, RejectingVal>::new(4096).unwrap();
        assert!(map.insert(b"good", 1).unwrap().is_none());

        // `get`, `contains`, and unversioned `remove` return `None`/`false` on unencodable keys.
        assert!(map.get(b"!bad").is_none());
        assert!(!map.contains(b"!bad"));
        assert!(map.remove(b"!bad").is_none());
        assert_eq!(map.len(), 1);

        // Failing `K::encode`, `K::decode`, `V::encode`, and `V::decode` return `Error::Invalid`
        // and leave the map unchanged.
        assert!(matches!(
          map.insert(b"!bad", 2),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(b"?bad", 2),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(b"k2", u64::MAX),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(b"k2", u64::MAX - 1),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(b"good", u64::MAX),
          Err(Error::Invalid(_))
        ));
        assert_eq!(map.len(), 1);
        assert_eq!(map.get(b"good").unwrap().value(), 1);
        assert!(map.get(b"k2").is_none());
        map.check().unwrap();

        // `remove_with_trailer` and `insert_with_trailer` surface `Error::Invalid` on bad keys.
        let tmap = Map::<RejectingKey, RejectingVal, keyway::Ascend, Ttl>::new(4096).unwrap();
        assert!(matches!(
          tmap.insert_with_trailer(b"!bad", 1, Ttl(10)),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          tmap.remove_with_trailer(b"!bad", Ttl(10)),
          Err(Error::Invalid(_))
        ));
        assert_eq!(tmap.len(), 0);
        tmap.check().unwrap();
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn range_panics_on_unencodable_start() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let _ = map.range(b"!bad".as_slice()..);
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn range_panics_on_unencodable_end() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let _ = map.range(..=b"!bad".as_slice());
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn lower_bound_panics_on_unencodable_key() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let _ = map.lower_bound(Bound::Included(b"!bad"));
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn upper_bound_panics_on_unencodable_key() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let _ = map.upper_bound(Bound::Excluded(b"!bad"));
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn seek_lower_bound_panics_on_unencodable_key() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let mut it = map.iter();
        let _ = it.seek_lower_bound(Bound::Included(b"!bad"));
      }

      #[test]
      #[should_panic(expected = "failed to encode")]
      fn seek_upper_bound_panics_on_unencodable_key() {
        let map = Map::<RejectingKey, u64>::new(4096).unwrap();
        let mut it = map.iter();
        let _ = it.seek_upper_bound(Bound::Excluded(b"!bad"));
      }

      #[test]
      fn seek_by_and_range_by_cursors() {
        let map =
          Map::<PersonStore, u64, By<ByPersonId>>::with_comparator(16 * 1024, By(ByPersonId))
            .unwrap();
        let rows = [
          (Person { id: 1, name: "ada" }, 10u64),
          (Person { id: 1, name: "alan" }, 11),
          (Person { id: 2, name: "bob" }, 20),
          (Person { id: 3, name: "carol" }, 30),
          (Person { id: 3, name: "cindy" }, 31),
          (Person { id: 4, name: "dave" }, 40),
          (Person { id: 5, name: "eve" }, 50),
        ];
        for (p, v) in rows {
          map.insert(p, v).unwrap();
        }

        // `Iter::seek_lower_bound_by` and `Iter::seek_upper_bound_by`.
        let mut it = map.iter();
        assert_eq!(
          it.seek_lower_bound_by(Bound::Included(2u64)).unwrap().key(),
          Person { id: 2, name: "bob" }
        );
        assert_eq!(it.front().unwrap().key(), Person { id: 2, name: "bob" });
        assert_eq!(
          it.seek_lower_bound_by(Bound::Excluded(2u64)).unwrap().key(),
          Person { id: 3, name: "carol" }
        );
        assert!(it.seek_lower_bound_by(Bound::Included(6u64)).is_none());
        assert_eq!(
          it.seek_lower_bound_by(Bound::<u64>::Unbounded)
            .unwrap()
            .key(),
          Person { id: 1, name: "ada" }
        );

        assert_eq!(
          it.seek_upper_bound_by(Bound::Included(3u64)).unwrap().key(),
          Person { id: 3, name: "cindy" }
        );
        assert_eq!(
          it.seek_upper_bound_by(Bound::Excluded(3u64)).unwrap().key(),
          Person { id: 2, name: "bob" }
        );
        assert!(it.seek_upper_bound_by(Bound::Excluded(1u64)).is_none());
        assert_eq!(
          it.seek_upper_bound_by(Bound::<u64>::Unbounded)
            .unwrap()
            .key(),
          Person { id: 5, name: "eve" }
        );

        // `Range::seek_lower_bound_by` and `Range::seek_upper_bound_by` clamp to range bounds.
        let mut r = map.range(
          Person { id: 2, name: "bob" }..=Person {
            id: 4,
            name: "dave",
          },
        );
        assert_eq!(
          r.seek_lower_bound_by(Bound::Included(1u64)).unwrap().key(),
          Person { id: 2, name: "bob" }
        );
        assert_eq!(
          r.seek_lower_bound_by(Bound::Included(3u64)).unwrap().key(),
          Person { id: 3, name: "carol" }
        );
        assert!(r.seek_lower_bound_by(Bound::Included(5u64)).is_none());
        assert_eq!(
          r.seek_upper_bound_by(Bound::Included(5u64)).unwrap().key(),
          Person { id: 4, name: "dave" }
        );
        assert_eq!(
          r.seek_upper_bound_by(Bound::Excluded(3u64)).unwrap().key(),
          Person { id: 2, name: "bob" }
        );
        assert!(r.seek_upper_bound_by(Bound::Included(1u64)).is_none());

        // `RangeBy::{front, back, seek_lower_bound, seek_upper_bound, seek_*_by}` clamp to `2..=4`.
        let mut rb = map.range_by(2u64..=4u64);
        assert!(rb.front().is_none());
        assert!(rb.back().is_none());
        assert_eq!(rb.next().unwrap().key(), Person { id: 2, name: "bob" });
        assert_eq!(rb.front().unwrap().key(), Person { id: 2, name: "bob" });
        assert!(rb.back().is_none());
        assert_eq!(
          rb.next_back().unwrap().key(),
          Person { id: 4, name: "dave" }
        );
        assert_eq!(rb.back().unwrap().key(), Person { id: 4, name: "dave" });

        assert_eq!(
          rb.seek_lower_bound(Bound::Included(Person { id: 1, name: "ada" }))
            .unwrap()
            .key(),
          Person { id: 2, name: "bob" }
        );
        assert_eq!(
          rb.seek_lower_bound(Bound::Excluded(Person {
            id: 3,
            name: "carol",
          }))
          .unwrap()
          .key(),
          Person { id: 3, name: "cindy" }
        );
        assert!(rb
          .seek_lower_bound(Bound::Included(Person { id: 5, name: "eve" }))
          .is_none());

        assert_eq!(
          rb.seek_upper_bound(Bound::Included(Person { id: 5, name: "eve" }))
            .unwrap()
            .key(),
          Person { id: 4, name: "dave" }
        );
        assert_eq!(
          rb.seek_upper_bound(Bound::Excluded(Person {
            id: 3,
            name: "cindy",
          }))
          .unwrap()
          .key(),
          Person { id: 3, name: "carol" }
        );
        assert!(rb
          .seek_upper_bound(Bound::Included(Person {
            id: 1,
            name: "alan",
          }))
          .is_none());

        assert_eq!(
          rb.seek_lower_bound_by(Bound::Included(1u64)).unwrap().key(),
          Person { id: 2, name: "bob" }
        );
        assert_eq!(
          rb.seek_lower_bound_by(Bound::Excluded(3u64)).unwrap().key(),
          Person { id: 4, name: "dave" }
        );
        assert!(rb.seek_lower_bound_by(Bound::Included(5u64)).is_none());

        assert_eq!(
          rb.seek_upper_bound_by(Bound::Included(5u64)).unwrap().key(),
          Person { id: 4, name: "dave" }
        );
        assert_eq!(
          rb.seek_upper_bound_by(Bound::Excluded(4u64)).unwrap().key(),
          Person { id: 3, name: "cindy" }
        );
        assert!(rb.seek_upper_bound_by(Bound::Included(1u64)).is_none());
        map.check().unwrap();
      }

      #[test]
      fn mid_walk_iterator_clone_independence() {
        let map =
          Map::<PersonStore, u64, By<ByPersonId>>::with_comparator(16 * 1024, By(ByPersonId))
            .unwrap();
        for (id, name, val) in [
          (1u64, "a", 10u64),
          (2, "b", 20),
          (3, "c", 30),
          (4, "d", 40),
          (5, "e", 50),
          (6, "f", 60),
        ] {
          map.insert(Person { id, name }, val).unwrap();
        }

        // `Iter::clone` mid-walk.
        let mut it = map.iter();
        assert_eq!(it.next().unwrap().value(), 10);
        assert_eq!(it.next_back().unwrap().value(), 60);
        let mut it_clone = it.clone();
        let orig_rest: Vec<u64> = it.map(|e| e.value()).collect();
        assert_eq!(orig_rest, [20, 30, 40, 50]);
        assert_eq!(it_clone.front().unwrap().value(), 10);
        assert_eq!(it_clone.back().unwrap().value(), 60);
        assert_eq!(it_clone.next_back().unwrap().value(), 50);
        assert_eq!(it_clone.next().unwrap().value(), 20);
        let clone_rest: Vec<u64> = it_clone.map(|e| e.value()).collect();
        assert_eq!(clone_rest, [30, 40]);

        // `Range::clone` mid-walk.
        let mut r = map.range(
          Person { id: 2, name: "b" }..=Person { id: 5, name: "e" },
        );
        assert_eq!(r.next().unwrap().value(), 20);
        let r_clone = r.clone();
        assert_eq!(r.next().unwrap().value(), 30);
        assert_eq!(r.next_back().unwrap().value(), 50);
        assert_eq!(r.next().unwrap().value(), 40);
        assert!(r.next().is_none());
        assert_eq!(r_clone.front().unwrap().value(), 20);
        assert!(r_clone.back().is_none());
        let r_clone_rest: Vec<u64> = r_clone.rev().map(|e| e.value()).collect();
        assert_eq!(r_clone_rest, [50, 40, 30]);

        // `RangeBy::clone` mid-walk.
        let mut rb = map.range_by(2u64..=5u64);
        assert_eq!(rb.next().unwrap().value(), 20);
        assert_eq!(rb.next_back().unwrap().value(), 50);
        let rb_clone = rb.clone();
        let rb_rest: Vec<u64> = rb.map(|e| e.value()).collect();
        assert_eq!(rb_rest, [30, 40]);
        assert_eq!(rb_clone.front().unwrap().value(), 20);
        assert_eq!(rb_clone.back().unwrap().value(), 50);
        let rb_clone_rest: Vec<u64> = rb_clone.rev().map(|e| e.value()).collect();
        assert_eq!(rb_clone_rest, [40, 30]);
        map.check().unwrap();
      }

      #[cfg(feature = "std")]
      #[test]
      fn expires_trailer() {
        use crate::Expires;

        let map = Map::<str, u64, keyway::Ascend, Expires>::new(4096).unwrap();
        map.insert_with_trailer("past", 1, Expires::at(100)).unwrap();
        map.insert_with_trailer("future", 2, Expires::never()).unwrap();

        assert_eq!(map.valid_at(50).get("past").unwrap().value(), 1);
        assert!(map.valid_at(100).get("past").is_none());
        assert_eq!(map.valid_at(100).get("future").unwrap().value(), 2);
        assert_eq!(Expires::at(100).seconds(), 100);
        assert_eq!(Expires::never().seconds(), u64::MAX);

        #[cfg(not(miri))]
        {
          use core::time::Duration;
          use std::time::{SystemTime, UNIX_EPOCH};

          let start = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
          let half = Expires::after(Duration::from_millis(500));
          assert!(
            half.seconds() > start,
            "expected half-second expiration {} to be above start second {start}",
            half.seconds()
          );
          assert_eq!(Expires::after(Duration::MAX).seconds(), u64::MAX);

          let exp = Expires::after(Duration::from_secs(3600));
          map.insert_with_trailer("live", 3, exp).unwrap();
          assert_eq!(map.get("live").unwrap().value(), 3);
        }
        map.check().unwrap();
      }
    }
  };
}

unversioned_suite!(sync_map, crate::SkipMap);
unversioned_suite!(unsync_map, crate::unsync::SkipMap);

#[cfg(feature = "std")]
mod concurrent {
  use core::sync::atomic::{AtomicUsize, Ordering};
  use std::{sync::Mutex, thread, vec::Vec};

  use super::super::int_key;
  use super::*;

  #[test]
  fn concurrent_basic() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 16 };
    const PER_THREAD: usize = if cfg!(miri) { 10 } else { 64 };
    const N: usize = THREADS * PER_THREAD;

    let map = SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in (t * PER_THREAD..(t + 1) * PER_THREAD).rev() {
            assert!(map.get_or_insert(&key(i), &new_value(i)).unwrap().is_none());
          }
        });
      }
    });
    assert_eq!(map.len(), N);
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            assert_eq!(map.get(&key(i)).unwrap().value(), new_value(i).as_slice());
          }
        });
      }
    });
    map.check().unwrap();
  }

  #[test]
  fn concurrent_basic2() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 16 };
    const PER_THREAD: usize = if cfg!(miri) { 8 } else { 64 };
    const N: usize = THREADS * PER_THREAD;

    let map = SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        for _ in 0..2 {
          let map = map.clone();
          s.spawn(move || {
            for i in t * PER_THREAD..(t + 1) * PER_THREAD {
              map.insert(&int_key(i), &new_value(i)).unwrap();
            }
          });
        }
      }
    });
    assert_eq!(map.len(), N);
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            assert_eq!(
              map.get(&int_key(i)).unwrap().value(),
              new_value(i).as_slice()
            );
          }
        });
      }
    });
    map.check().unwrap();
  }

  #[test]
  #[cfg(not(miri))]
  fn concurrent_basic_big_values() {
    // 64 entries * 1 MiB value in an 80 MiB arena; every thread is joined and must succeed.
    const THREADS: usize = 8;
    const PER_THREAD: usize = 8;
    const N: usize = THREADS * PER_THREAD;
    const VALUE_LEN: usize = 1 << 20;

    fn big_value(i: usize) -> Vec<u8> {
      let mut v = vec![b'0'; VALUE_LEN];
      let tag = std::format!("{i:05}");
      v[VALUE_LEN - tag.len()..].copy_from_slice(tag.as_bytes());
      v
    }

    let map = SkipMap::<[u8], [u8]>::new(80 << 20).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            assert!(map.get_or_insert(&key(i), &big_value(i)).unwrap().is_none());
          }
        });
      }
    });
    assert_eq!(map.len(), N);
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            assert_eq!(map.get(&key(i)).unwrap().value(), big_value(i).as_slice());
          }
        });
      }
    });
    map.check().unwrap();
  }

  #[test]
  fn concurrent_one_key() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 16 };
    const PER_THREAD: usize = if cfg!(miri) { 5 } else { 32 };
    const N: usize = THREADS * PER_THREAD;

    let map = SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            let _ = map.get_or_insert(b"thekey", &make_value(i)).unwrap();
          }
        });
      }
    });

    let saw = AtomicUsize::new(0);
    thread::scope(|s| {
      for _ in 0..THREADS {
        let map = map.clone();
        let saw = &saw;
        s.spawn(move || {
          for _ in 0..PER_THREAD {
            let ent = map.get(b"thekey").unwrap();
            let num: usize = core::str::from_utf8(&ent.value()[1..])
              .unwrap()
              .parse()
              .unwrap();
            assert!(num < N);

            let mut it = map.iter();
            let ent = it.seek_lower_bound(Bound::Included(b"thekey")).unwrap();
            assert_eq!(ent.key(), b"thekey");
            saw.fetch_add(1, Ordering::Relaxed);
          }
        });
      }
    });
    assert_eq!(saw.load(Ordering::Relaxed), N);
    assert_eq!(map.len(), 1);
    map.check().unwrap();
  }

  #[test]
  fn concurrent_one_key2() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 16 };
    const PER_THREAD: usize = if cfg!(miri) { 5 } else { 16 };
    const N: usize = THREADS * PER_THREAD;

    let map = SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            let _ = map.insert(b"thekey", &make_value(i)).unwrap();
          }
        });
      }
    });

    let ent = map.get(b"thekey").unwrap();
    let num: usize = core::str::from_utf8(&ent.value()[1..])
      .unwrap()
      .parse()
      .unwrap();
    assert!(num < N);
    assert_eq!(map.len(), 1);
    map.check().unwrap();
  }

  /// Every value written to a key is claimed as removed or replaced at most once across racing
  /// writers and removers.
  #[test]
  fn concurrent_insert_and_remove_claim_each_value_once() {
    const WRITERS: usize = if cfg!(miri) { 2 } else { 4 };
    const OPS: usize = if cfg!(miri) { 12 } else { 200 };
    const TOTAL: usize = WRITERS * OPS;

    let map = SkipMap::<str, u64>::new(ARENA_SIZE).unwrap();
    let claimed = Mutex::new(Vec::<u64>::new());

    thread::scope(|s| {
      for w in 0..WRITERS {
        let map = map.clone();
        let claimed = &claimed;
        s.spawn(move || {
          let mut local = Vec::new();
          for i in 0..OPS {
            let val = (w * OPS + i) as u64;
            if let Some(old) = map.insert("k", val).unwrap() {
              local.push(old.value());
            }
            if i.is_multiple_of(2) {
              if let Some(old) = map.remove("k") {
                local.push(old.value());
              }
            }
          }
          claimed.lock().unwrap().extend(local);
        });
      }
    });

    let mut all = claimed.into_inner().unwrap();
    if let Some(final_ent) = map.get("k") {
      all.push(final_ent.value());
    }
    all.sort_unstable();
    let expected: Vec<u64> = (0..TOTAL as u64).collect();
    assert_eq!(all, expected);
    map.check().unwrap();
  }

  #[test]
  fn same_seed_gives_same_remaining_and_heights() {
    use crate::{unsync, Builder, Options};

    const N: usize = if cfg!(miri) { 64 } else { 10_000 };
    const CAP: u32 = if cfg!(miri) { 32 << 10 } else { 2 << 20 };
    const SEED: u64 = 0x0123_4567_89ab_cdef;

    let run_sync = || -> (usize, Vec<usize>, Vec<usize>) {
      let map: SkipMap<[u8], [u8]> = Builder::from(Options::new(CAP).with_seed(SEED))
        .alloc()
        .unwrap();
      let mut heights = Vec::with_capacity(N);
      let mut used = Vec::with_capacity(N);
      for i in 0..N {
        let k = (i as u64).to_be_bytes();
        let v = (i as u64).to_le_bytes();
        let h = map.next_height();
        let before = map.remaining();
        map.insert(&k, &v).unwrap();
        let delta = before - map.remaining();
        heights.push(h);
        used.push(delta);
      }
      // Every entry's arena delta reflects its actual allocated tower height (`+8` bytes per level).
      let base_delta = used
        .iter()
        .zip(heights.iter())
        .find_map(|(&d, &h)| (h == 1).then_some(d))
        .unwrap();
      for (&d, &h) in used.iter().zip(heights.iter()) {
        assert_eq!(d, base_delta + 8 * (h - 1));
      }
      let rem = map.remaining();
      map.check().unwrap();
      (rem, heights, used)
    };

    let (rem1, h1, u1) = run_sync();
    let (rem2, h2, u2) = run_sync();
    assert_eq!(rem1, rem2);
    assert_eq!(h1, h2);
    assert_eq!(u1, u2);

    let (t1, t2) = thread::scope(|s| {
      let a = s.spawn(run_sync);
      let b = s.spawn(run_sync);
      (a.join().unwrap(), b.join().unwrap())
    });
    assert_eq!(t1, (rem1, h1.clone(), u1.clone()));
    assert_eq!(t2, (rem1, h1.clone(), u1.clone()));

    let unsync_map: unsync::SkipMap<[u8], [u8]> =
      Builder::new(CAP).with_seed(SEED).alloc().unwrap();
    let mut uh = Vec::with_capacity(N);
    for i in 0..N {
      let k = (i as u64).to_be_bytes();
      let v = (i as u64).to_le_bytes();
      uh.push(unsync_map.next_height());
      unsync_map.insert(&k, &v).unwrap();
    }
    assert_eq!(unsync_map.remaining(), rem1);
    assert_eq!(uh, h1);
    unsync_map.check().unwrap();
  }

  #[test]
  fn maps_without_seed_differ() {
    const N: usize = if cfg!(miri) { 48 } else { 128 };
    const CAP: u32 = 1 << 16;

    let fill = || -> Vec<usize> {
      let map = SkipMap::<[u8], [u8]>::new(CAP).unwrap();
      let mut heights = Vec::with_capacity(N);
      for i in 0..N {
        let k = (i as u64).to_be_bytes();
        heights.push(map.next_height());
        map.insert(&k, &k).unwrap();
      }
      heights
    };

    let h1 = fill();
    let h2 = fill();
    assert_eq!(h1.len(), N);
    assert_eq!(h2.len(), N);
    assert_ne!(h1, h2);
  }

  #[cfg(not(miri))]
  #[test]
  fn million_heights_distribution() {
    use crate::{list::MAX_HEIGHT, unsync, Builder};

    const BATCHES: usize = 10;
    const PER_BATCH: usize = 100_000;
    const TOTAL: usize = BATCHES * PER_BATCH;

    let mut fixed_counts = [0usize; MAX_HEIGHT + 1];
    for batch in 0..BATCHES {
      let map: unsync::SkipMap<[u8], [u8]> = Builder::new(16 << 20)
        .with_seed(0x9e37_79b9_7f4a_7c15u64.wrapping_mul((batch + 1) as u64))
        .alloc()
        .unwrap();
      for i in (0..PER_BATCH as u64).rev() {
        let k = [
          (i >> 24) as u8,
          (i >> 16) as u8,
          (i >> 8) as u8,
          i as u8,
          0xaa,
          0xbb,
          0xcc,
          0xdd,
          0x11,
          0x22,
          0x33,
          0x44,
          0x55,
          0x66,
          0x77,
          0x88,
        ];
        let v = i.to_le_bytes();
        let h = map.next_height();
        map.insert(&k, &v).unwrap();
        fixed_counts[h] += 1;
      }
    }
    assert_eq!(fixed_counts.iter().sum::<usize>(), TOTAL);
    assert_eq!(fixed_counts[0], 0);
    assert!(
      fixed_counts[1].abs_diff(TOTAL / 2) <= TOTAL / 200,
      "fixed-length height 1 out of 1% bound: {fixed_counts:?}"
    );
    assert!(
      fixed_counts[2].abs_diff(TOTAL / 4) <= TOTAL / 400,
      "fixed-length height 2 out of 1% bound: {fixed_counts:?}"
    );

    let mut rand_counts = [0usize; MAX_HEIGHT + 1];
    let mut key_buf = [0u8; 52];
    let mut val_buf = [0u8; 16];
    for batch in 0..BATCHES {
      let map: unsync::SkipMap<[u8], [u8]> = Builder::new(24 << 20)
        .with_seed(0xbf58_476d_1ce4_e5b9u64.wrapping_mul((batch + 1) as u64))
        .alloc()
        .unwrap();
      let mut state = 0x243f_6a88_85a3_08d3u64.wrapping_add(batch as u64);
      for i in (0..PER_BATCH as u64).rev() {
        state = crate::splitmix64(state.wrapping_add(0x9e37_79b9_7f4a_7c15));
        let extra_k = (state as usize) % 49;
        let v_len = ((state >> 16) as usize) % 17;
        key_buf[..4].copy_from_slice(&(i as u32).to_be_bytes());
        for (j, byte) in key_buf[4..4 + extra_k].iter_mut().enumerate() {
          *byte = (state.wrapping_shr(((j % 8) * 8) as u32)) as u8;
        }
        val_buf[..v_len].fill((state >> 32) as u8);
        let h = map.next_height();
        map
          .insert(&key_buf[..4 + extra_k], &val_buf[..v_len])
          .unwrap();
        rand_counts[h] += 1;
      }
    }
    assert_eq!(rand_counts.iter().sum::<usize>(), TOTAL);
    assert_eq!(rand_counts[0], 0);
    assert!(
      rand_counts[1].abs_diff(TOTAL / 2) <= TOTAL / 200,
      "random-length height 1 out of 1% bound: {rand_counts:?}"
    );
    assert!(
      rand_counts[2].abs_diff(TOTAL / 4) <= TOTAL / 400,
      "random-length height 2 out of 1% bound: {rand_counts:?}"
    );
  }
}
