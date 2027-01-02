//! Unit and concurrency tests for `versioned::SkipMap` and `unsync::versioned::SkipMap`.

use core::ops::Bound;
use std::vec::Vec;

use keyway::{Invalid, Out};

#[cfg(feature = "std")]
use crate::versioned;
use crate::{error::Error, By};

#[cfg(feature = "std")]
use super::Ticking;
use super::{
  key, make_value, new_value, ByPersonId, Person, PersonStore, RejectingKey, RejectingVal, Ttl,
  ARENA_SIZE,
};

macro_rules! versioned_suite {
  ($mod_name:ident, $map:path) => {
    mod $mod_name {
      use $map as Map;

      use super::*;

      #[test]
      fn empty() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let v0 = l.at(0);
        let mut it = v0.iter();

        assert!(it.seek_lower_bound(Bound::Unbounded).is_none());
        assert!(it.seek_upper_bound(Bound::Unbounded).is_none());
        assert!(it.seek_lower_bound(Bound::Included(b"aaa")).is_none());
        assert!(it.seek_upper_bound(Bound::Excluded(b"aaa")).is_none());
        assert!(v0.first().is_none());
        assert!(v0.last().is_none());
        assert!(v0.get(b"aaa").is_none());
        assert!(!v0.contains(b"aaa"));
        assert!(l.is_empty());
        assert_eq!(l.len(), 0);
        assert!(l.remaining() > 0);
        assert_eq!(l.discarded(), 0);
        assert_eq!(l.minimum_version(), None);
        assert_eq!(l.maximum_version(), None);
        l.check().unwrap();
      }

      #[test]
      fn discarded_tracks_dead_bytes() {
        let map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        assert_eq!(map.discarded(), 0);

        map.insert(1, b"k", b"12345678").unwrap();
        assert_eq!(map.discarded(), 0);
        map.insert(1, b"k", b"new").unwrap();
        assert_eq!(map.discarded(), 8);

        let before = map.discarded();
        let mut writer = map.writer().with_chunk(512);
        writer.insert(2, b"w1", b"val").unwrap();
        map.insert(3, b"blocker", b"1").unwrap();
        drop(writer);
        assert!(map.discarded() > before + 300, "{}", map.discarded() - before);

        let none: Map<[u8], [u8]> = crate::Builder::new(ARENA_SIZE)
          .with_freelist(crate::Freelist::None)
          .alloc()
          .unwrap();
        let res = none
          .reserve([(1_u64, &b"big"[..], Some(&[7u8; 256][..]))])
          .unwrap();
        none.insert(2, b"pin", b"1").unwrap();
        let before_none = none.discarded();
        drop(res);
        assert!(none.discarded() >= before_none + 256);

        let opt: Map<[u8], [u8]> = crate::Builder::new(ARENA_SIZE)
          .with_freelist(crate::Freelist::Optimistic)
          .alloc()
          .unwrap();
        let res = opt
          .reserve([(1_u64, &b"big"[..], Some(&[7u8; 256][..]))])
          .unwrap();
        opt.insert(2, b"pin", b"1").unwrap();
        let before_opt = opt.discarded();
        drop(res);
        assert_eq!(opt.discarded(), before_opt);
      }

      #[test]
      fn version_bounds() {
        let zero = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        assert_eq!((zero.minimum_version(), zero.maximum_version()), (None, None));
        zero.insert(0, b"k", b"v").unwrap();
        assert_eq!(
          (zero.minimum_version(), zero.maximum_version()),
          (Some(0), Some(0))
        );

        let top = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        top.insert(u64::MAX, b"k", b"v").unwrap();
        assert_eq!(
          (top.minimum_version(), top.maximum_version()),
          (Some(u64::MAX), Some(u64::MAX))
        );

        let map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        assert_eq!((map.minimum_version(), map.maximum_version()), (None, None));
        map.insert(50, b"b", b"1").unwrap();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(50), Some(50))
        );

        let mut writer = map.writer();
        writer.insert(20, b"a", b"2").unwrap();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(20), Some(50))
        );
        writer.remove(90, b"b").unwrap();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(20), Some(90))
        );
        drop(writer);

        let mut owned = map.writer_owned();
        owned.insert(10, b"c", b"3").unwrap();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(10), Some(90))
        );
        drop(owned);

        let batch = [
          (5_u64, &b"d"[..], Some(&b"4"[..])),
          (120_u64, &b"e"[..], None),
        ];
        let reserved = map.reserve(batch).unwrap();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(10), Some(90))
        );
        reserved.insert();
        assert_eq!(
          (map.minimum_version(), map.maximum_version()),
          (Some(5), Some(120))
        );
        map.check().unwrap();
      }

      #[test]
      fn full_preserves_map() {
        let l = Map::<[u8], [u8]>::new(1024).unwrap();
        let mut inserted = 0usize;
        let mut saw_full = false;

        for i in 0..100 {
          match l.get_or_insert(0, &key(i), &make_value(i)) {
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
        assert_eq!(Map::<[u8], [u8]>::most(10, 20), 279 + 10 + 20);
        l.check().unwrap();
      }

      #[test]
      fn basic_and_all_mvcc() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        l.get_or_insert(0, b"key1", &make_value(1)).unwrap();
        l.get_or_insert(0, b"key3", &make_value(3)).unwrap();
        l.get_or_insert(0, b"key2", &make_value(2)).unwrap();

        {
          let mut it = l.at(0).all().iter();
          let ent = it.seek_lower_bound(Bound::Included(b"key1")).unwrap();
          assert_eq!(ent.key(), b"key1");
          assert_eq!(ent.value().unwrap(), make_value(1).as_slice());
          assert_eq!(ent.version(), 0);

          let ent = it.seek_lower_bound(Bound::Included(b"key2")).unwrap();
          assert_eq!(ent.key(), b"key2");
          assert_eq!(ent.value().unwrap(), make_value(2).as_slice());
          assert_eq!(ent.version(), 0);

          let ent = it.seek_lower_bound(Bound::Included(b"key3")).unwrap();
          assert_eq!(ent.key(), b"key3");
          assert_eq!(ent.value().unwrap(), make_value(3).as_slice());
          assert_eq!(ent.version(), 0);
        }

        l.get_or_insert(1, b"a", b"").unwrap();
        l.get_or_insert(2, b"a", b"").unwrap();
        {
          let mut it = l.at(2).all().iter();
          let ent = it.seek_lower_bound(Bound::Included(b"a")).unwrap();
          assert_eq!(ent.version(), 2);
          let ent = it.next().unwrap();
          assert_eq!(ent.version(), 1);
          assert_eq!(it.front().unwrap().version(), 1);
        }

        assert!(l.get_or_insert(2, b"a", b"x").unwrap().is_some());
        assert!(l.get_or_insert(2, b"c", b"").unwrap().is_none());
        l.check().unwrap();
      }

      #[test]
      fn iter_all_and_get_mvcc() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        l.get_or_insert(1, b"a", b"a1").unwrap();
        l.get_or_insert(3, b"a", b"a2").unwrap();
        l.get_or_insert(1, b"c", b"c1").unwrap();
        l.get_or_insert(3, b"c", b"c2").unwrap();

        assert_eq!(l.at(0).all().iter().count(), 0);
        assert_eq!(l.at(1).all().iter().count(), 2);
        assert_eq!(l.at(2).all().iter().count(), 2);
        assert_eq!(l.at(3).all().iter().count(), 4);
        assert_eq!(l.all().iter().count(), 4);

        assert!(l.at(0).get(b"a").is_none());
        assert_eq!(l.at(1).get(b"a").unwrap().value(), b"a1");
        assert_eq!(l.at(2).get(b"a").unwrap().value(), b"a1");
        assert_eq!(l.at(3).get(b"a").unwrap().value(), b"a2");
        assert_eq!(l.at(4).get(b"a").unwrap().value(), b"a2");

        // `prev()` in `all()` steps from older to newer version of the same key.
        let mut it = l.at(3).all().iter();
        let ent = it.seek_upper_bound(Bound::Excluded(b"b")).unwrap();
        assert_eq!((ent.key(), ent.version()), (b"a".as_slice(), 1));
        let prev = ent.prev().unwrap();
        assert_eq!((prev.key(), prev.version()), (b"a".as_slice(), 3));

        // `next()` in a snapshot view preserves the snapshot version, not the entry's own version.
        l.insert(2, b"b", b"b2").unwrap();
        let a_at_2 = l.at(2).get(b"a").unwrap();
        assert_eq!(a_at_2.version(), 1);
        let b_next = a_at_2.next().unwrap();
        assert_eq!(
          (b_next.key(), b_next.version(), b_next.value()),
          (b"b".as_slice(), 2, b"b2".as_slice())
        );
        l.check().unwrap();
      }

      #[test]
      fn bounds_mvcc() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        l.insert(1, b"k1", b"v1_1").unwrap();
        l.insert(3, b"k1", b"v1_3").unwrap();
        l.insert(2, b"k2", b"v2_2").unwrap();
        l.insert(1, b"k3", b"v3_1").unwrap();
        l.remove(3, b"k2").unwrap();

        assert_eq!(
          l.at(1).lower_bound(Bound::Excluded(b"k1")).unwrap().key(),
          b"k3"
        );
        assert_eq!(
          l.at(2).lower_bound(Bound::Excluded(b"k1")).unwrap().key(),
          b"k2"
        );
        assert_eq!(
          l.at(3).lower_bound(Bound::Excluded(b"k1")).unwrap().key(),
          b"k3"
        );

        assert_eq!(
          l.at(2).upper_bound(Bound::Excluded(b"k3")).unwrap().key(),
          b"k2"
        );
        assert_eq!(
          l.at(3).upper_bound(Bound::Excluded(b"k3")).unwrap().key(),
          b"k1"
        );
        assert_eq!(
          l.at(3)
            .upper_bound(Bound::Excluded(b"k3"))
            .unwrap()
            .version(),
          3
        );
        l.check().unwrap();
      }

      #[test]
      fn remove_and_get_or_remove_mvcc() {
        let l = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        const N: usize = if cfg!(miri) { 20 } else { 100 };

        for i in 0..N {
          l.insert(1, &key(i), &new_value(i)).unwrap();
        }
        // `get_or_remove` at version 1 returns the existing live entry without removing it.
        for i in 0..N {
          let ent = l.get_or_remove(1, &key(i)).unwrap().unwrap();
          assert_eq!(ent.value(), new_value(i).as_slice());
          assert_eq!(
            l.at(1).get(&key(i)).unwrap().value(),
            new_value(i).as_slice()
          );
        }
        // `get_or_remove` at version 2 inserts a tombstone shadowing version 1.
        for i in 0..N {
          assert!(l.get_or_remove(2, &key(i)).unwrap().is_none());
          assert!(l.at(2).get(&key(i)).is_none());
          assert_eq!(
            l.at(1).get(&key(i)).unwrap().value(),
            new_value(i).as_slice()
          );
        }
        // `remove` at version 1 removes version 1 and returns its value; second remove returns `None`.
        for i in 0..N {
          let old = l.remove(1, &key(i)).unwrap().unwrap();
          assert_eq!(old.value(), new_value(i).as_slice());
          assert!(l.remove(1, &key(i)).unwrap().is_none());
          assert!(l.at(1).get(&key(i)).is_none());
        }
        l.check().unwrap();
      }

      #[test]
      fn insert_with_and_get_or_insert_with_mvcc() {
        let l = Map::<str, str>::new(ARENA_SIZE).unwrap();
        assert!(l
          .get_or_insert_with(1, "k", 8, |mut out: Out<'_>| out.put(b"v1"))
          .unwrap()
          .is_none());
        let kept = l
          .get_or_insert_with(1, "k", 8, |mut out: Out<'_>| out.put(b"other"))
          .unwrap()
          .unwrap();
        assert_eq!(kept.value(), "v1");

        let old = l
          .insert_with(1, "k", 8, |mut out: Out<'_>| out.put(b"v1b"))
          .unwrap()
          .unwrap();
        assert_eq!(old.value(), "v1");
        assert_eq!(l.at(1).get("k").unwrap().value(), "v1b");

        let before = l.len();
        let err = l
          .insert_with(2, "k", 4, |mut out: Out<'_>| out.put(&[0xff]))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(_)));
        assert_eq!(l.len(), before);
        assert_eq!(l.at(2).get("k").unwrap().value(), "v1b");

        let err = l
          .get_or_insert_with(3, "m", 4, |_| Err(Invalid::new("bad")))
          .unwrap_err();
        assert!(matches!(err, Error::Invalid(_)));
        assert_eq!(l.len(), before);
        l.check().unwrap();
      }

      #[test]
      fn trailer_expiry_hides_older_versions() {
        let l = Map::<str, u64, keyway::Ascend, Ttl>::new(4096).unwrap();
        l.insert_with_trailer(1, "k", 10, Ttl(100)).unwrap();
        l.insert_with_trailer(2, "k", 20, Ttl(50)).unwrap();

        // At now = 10, v2 is visible.
        assert_eq!(l.at(2).valid_at(10).get("k").unwrap().value(), 20);
        // At now = 60, v2 has expired and hides v1 (which would still be valid at 60).
        assert!(l.at(2).valid_at(60).get("k").is_none());
        assert!(l.valid_at(60).at(2).get("k").is_none());
        // Reading snapshot at v1 still sees v1.
        assert_eq!(l.valid_at(60).at(1).get("k").unwrap().value(), 10);
        // `all()` shows both versions with their validity flags.
        let entries: Vec<_> = l
          .all()
          .valid_at(60)
          .iter()
          .map(|e| (e.version(), e.value(), e.is_valid(), e.trailer()))
          .collect();
        assert_eq!(
          entries,
          [(2, Some(20), false, Ttl(50)), (1, Some(10), true, Ttl(100))]
        );
        l.check().unwrap();
      }

      /// As in the map without versions.
      #[cfg(feature = "std")]
      #[test]
      fn one_look_at_the_clock_decides() {
        let map = Map::<str, u64, keyway::Ascend, Ticking>::new(4096).unwrap();
        let mut writer = map.writer();
        for (key, by_writer) in [("a", false), ("b", true)] {
          let until = Ticking::next() + 1;
          map.insert_with_trailer(1, key, 1, Ticking(until)).unwrap();
          assert_eq!(Ticking::next() + 1, until);
          let kept = if by_writer {
            writer.get_or_insert_with_trailer(1, key, 2, Ticking(until))
          } else {
            map.get_or_insert_with_trailer(1, key, 2, Ticking(until))
          };
          let kept = kept.unwrap().unwrap();
          assert_eq!((kept.value(), kept.is_valid()), (1, true));
          assert_eq!(Ticking::next(), until);
        }
      }

      #[test]
      fn expired_trailer_writes_and_removals_mvcc() {
        let map = Map::<str, u64, keyway::Ascend, Ttl>::new(4096).unwrap();

        // `Ttl::now()` is `0`, so `Ttl(0)` is already expired at write time.
        assert!(map
          .insert_with_trailer(1, "k", 1, Ttl(0))
          .unwrap()
          .is_none());
        assert!(map.at(1).get("k").is_none());

        // Replacing an expired entry at `(key, version)` returns `Ok(None)`.
        assert!(map
          .insert_with_trailer(1, "k", 2, Ttl(0))
          .unwrap()
          .is_none());
        assert_eq!(map.all().get("k").unwrap().value(), Some(2));

        // `get_or_insert_with_trailer` overwrites an expired entry at `(key, version)`.
        assert!(map
          .get_or_insert_with_trailer(1, "k", 3, Ttl(10))
          .unwrap()
          .is_none());
        assert_eq!(map.at(1).get("k").unwrap().value(), 3);

        // Once live, `get_or_insert_with_trailer` keeps it.
        let kept = map
          .get_or_insert_with_trailer(1, "k", 4, Ttl(20))
          .unwrap()
          .unwrap();
        assert_eq!(kept.value(), 3);
        assert_eq!(kept.trailer(), Ttl(10));

        // `remove_with_trailer` on a live entry returns it with its trailer; a second remove returns `None`.
        let old = map.remove_with_trailer(1, "k", Ttl(50)).unwrap().unwrap();
        assert_eq!(old.value(), 3);
        assert_eq!(old.trailer(), Ttl(10));
        assert!(map.remove_with_trailer(1, "k", Ttl(60)).unwrap().is_none());

        // `remove_with_trailer` on an expired entry writes the removal trailer and returns `Ok(None)`.
        assert!(map
          .insert_with_trailer(2, "k", 7, Ttl(0))
          .unwrap()
          .is_none());
        assert!(map.remove_with_trailer(2, "k", Ttl(80)).unwrap().is_none());
        let top = map.all().get("k").unwrap();
        assert_eq!(top.version(), 2);
        assert!(top.is_removed());
        assert_eq!(top.trailer(), Ttl(80));
        map.check().unwrap();
      }

      #[test]
      fn versioned_tombstone_full_and_duplicate_get_or_remove() {
        // Calling `get_or_remove` when `(key, version)` already holds a tombstone is a no-op.
        let map = Map::<[u8], [u8]>::new(4096).unwrap();
        assert!(map.get_or_remove(2, b"k").unwrap().is_none());
        let rem_before = map.remaining();
        let len_before = map.len();
        assert!(map.get_or_remove(2, b"k").unwrap().is_none());
        assert_eq!(map.remaining(), rem_before);
        assert_eq!(map.len(), len_before);
        map.check().unwrap();

        // Full unversioned-trailer map refuses new versioned tombstones and preserves existing state.
        let full: Map<[u8], [u8]> = crate::Builder::new(1024)
          .with_seed(0x0123_4567_89ab_cdef)
          .alloc()
          .unwrap();
        for i in 0..100 {
          if full.insert(1, &key(i), &make_value(i)).is_err() {
            break;
          }
        }
        let len_full = full.len();
        assert!(len_full > 0);
        // `insert` failed on a 6-byte value, so enough bytes can remain for a zero-value tombstone
        // at the same height; drain the remaining bytes in place on `(key(0), 1)`.
        let expected_zero = if full.remaining() > 0 {
          let fill = std::vec![b'x'; full.remaining()];
          full.insert(1, &key(0), &fill).unwrap();
          fill
        } else {
          make_value(0)
        };
        assert_eq!(full.remaining(), 0);
        assert!(matches!(full.remove(2, &key(0)), Err(Error::Full { .. })));
        assert!(matches!(
          full.get_or_remove(2, &key(0)),
          Err(Error::Full { .. })
        ));
        assert_eq!(full.len(), len_full);
        assert_eq!(
          full.at(2).get(&key(0)).unwrap().value(),
          expected_zero.as_slice()
        );
        full.check().unwrap();

        // Full trailer map refuses `remove_with_trailer` both on existing and new versions.
        let tight: Map<[u8], [u8], keyway::Ascend, Ttl> = crate::Builder::new(1024)
          .with_seed(0x0123_4567_89ab_cdef)
          .alloc()
          .unwrap();
        tight
          .insert_with_trailer(1, &key(0), b"1234567890", Ttl(100))
          .unwrap();
        for i in 1..100 {
          if tight
            .insert_with_trailer(1, &key(i), b"1234567890", Ttl(100))
            .is_err()
          {
            break;
          }
        }
        let expected_zero = if tight.remaining() >= 8 {
          let fill = std::vec![b'x'; tight.remaining() - 8];
          tight
            .insert_with_trailer(1, &key(0), &fill, Ttl(100))
            .unwrap();
          fill
        } else {
          b"1234567890".to_vec()
        };
        assert!(tight.remaining() < 8);
        assert!(matches!(
          tight.remove_with_trailer(1, &key(0), Ttl(200)),
          Err(Error::Full { .. })
        ));
        assert!(matches!(
          tight.remove_with_trailer(2, &key(0), Ttl(200)),
          Err(Error::Full { .. })
        ));
        assert_eq!(
          tight.at(2).valid_at(0).get(&key(0)).unwrap().value(),
          expected_zero.as_slice()
        );
        tight.check().unwrap();
      }

      #[test]
      fn most_bounds_height_31_allocation() {
        assert_eq!(Map::<[u8], [u8]>::most(10, 20), 279 + 10 + 20);
        assert_eq!(
          Map::<[u8], [u8], keyway::Ascend, Ttl>::most(10, 20),
          279 + 8 + 10 + 20
        );

        let plain = Map::<[u8], [u8]>::new(4096).unwrap();
        let mut i = 0usize;
        while plain.remaining() >= Map::<[u8], [u8]>::most(5, 6) {
          assert!(plain
            .insert_at_height(i as u64 + 1, 31, &key(i), &make_value(i), ())
            .unwrap()
            .is_none());
          i += 1;
        }
        assert!(i > 0);
        assert_eq!(plain.len(), i);
        plain.check().unwrap();

        let trailed = Map::<[u8], [u8], keyway::Ascend, Ttl>::new(4096).unwrap();
        let mut j = 0usize;
        while trailed.remaining() >= Map::<[u8], [u8], keyway::Ascend, Ttl>::most(5, 6) {
          assert!(trailed
            .insert_at_height(j as u64 + 1, 31, &key(j), &make_value(j), Ttl(100))
            .unwrap()
            .is_none());
          j += 1;
        }
        assert!(j > 0);
        assert_eq!(trailed.len(), j);
        trailed.check().unwrap();
      }

      #[test]
      fn heap_backed_range_bounds_mvcc() {
        let map = Map::<[u8], u64>::new(16 * 1024).unwrap();
        let k64 = std::vec![b'a'; 64];
        let k65 = std::vec![b'b'; 65];
        let k90 = std::vec![b'c'; 90];
        let k100 = std::vec![b'd'; 100];

        map.insert(1, k64.as_slice(), 1).unwrap();
        map.insert(1, k65.as_slice(), 2).unwrap();
        map.insert(2, k65.as_slice(), 20).unwrap();
        map.insert(1, k90.as_slice(), 3).unwrap();
        map.insert(1, k100.as_slice(), 4).unwrap();

        let fwd: Vec<u64> = map
          .at(2)
          .range(k65.as_slice()..=k100.as_slice())
          .map(|e| e.value())
          .collect();
        let bwd: Vec<u64> = map
          .at(2)
          .range(k65.as_slice()..=k100.as_slice())
          .rev()
          .map(|e| e.value())
          .collect();
        assert_eq!(fwd, [20, 3, 4]);
        assert_eq!(bwd, [4, 3, 20]);
        map.check().unwrap();
      }

      #[test]
      fn unencodable_keys_and_values_mvcc() {
        let map = Map::<RejectingKey, RejectingVal>::new(4096).unwrap();
        assert!(map.insert(1, b"good", 1).unwrap().is_none());

        assert!(map.at(1).get(b"!bad").is_none());
        assert!(!map.at(1).contains(b"!bad"));
        assert!(matches!(
          map.insert(1, b"!bad", 2),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(1, b"?bad", 2),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(1, b"k2", u64::MAX),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.insert(1, b"k2", u64::MAX - 1),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.remove(1, b"!bad"),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.remove(1, b"?bad"),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.get_or_remove(1, b"!bad"),
          Err(Error::Invalid(_))
        ));
        assert!(matches!(
          map.get_or_remove(1, b"?bad"),
          Err(Error::Invalid(_))
        ));
        assert_eq!(map.len(), 1);
        assert_eq!(map.at(1).get(b"good").unwrap().value(), 1);
        map.check().unwrap();
      }

      #[test]
      fn seek_by_range_by_and_clone_mvcc() {
        let map =
          Map::<PersonStore, u64, By<ByPersonId>>::with_comparator(16 * 1024, By(ByPersonId))
            .unwrap();
        map.insert(1, Person { id: 1, name: "ada" }, 10).unwrap();
        map.insert(1, Person { id: 2, name: "bob" }, 20).unwrap();
        map.insert(2, Person { id: 2, name: "bob" }, 200).unwrap();
        map.insert(1, Person { id: 3, name: "carol" }, 30).unwrap();
        map.insert(2, Person { id: 3, name: "cindy" }, 31).unwrap();
        map.insert(1, Person { id: 4, name: "dave" }, 40).unwrap();
        map.remove(2, Person { id: 4, name: "dave" }).unwrap();
        map.insert(1, Person { id: 5, name: "eve" }, 50).unwrap();

        let v2 = map.at(2);
        let mut it = v2.iter();
        assert_eq!(
          it.seek_lower_bound_by(Bound::Included(2u64))
            .unwrap()
            .value(),
          200
        );
        assert_eq!(
          it.seek_upper_bound_by(Bound::Included(4u64))
            .unwrap()
            .value(),
          31
        );

        let mut rb = v2.range_by(2u64..=5u64);
        assert_eq!(rb.next().unwrap().value(), 200);
        assert_eq!(rb.next_back().unwrap().value(), 50);
        let rb_clone = rb.clone();
        assert_eq!(
          rb.seek_lower_bound_by(Bound::Included(3u64))
            .unwrap()
            .value(),
          30
        );
        assert_eq!(
          rb.seek_upper_bound_by(Bound::Included(4u64))
            .unwrap()
            .value(),
          31
        );
        assert_eq!(rb_clone.front().unwrap().value(), 200);
        assert_eq!(rb_clone.back().unwrap().value(), 50);
        let mid: Vec<u64> = rb_clone.map(|e| e.value()).collect();
        assert_eq!(mid, [30, 31]);
        map.check().unwrap();
      }

      #[test]
      fn same_seed_gives_same_remaining_and_heights_mvcc() {
        use crate::{Builder, Options};

        const N: usize = if cfg!(miri) { 64 } else { 2_000 };
        const CAP: u32 = if cfg!(miri) { 32 << 10 } else { 512 << 10 };
        const SEED: u64 = 0xfedc_ba98_7654_3210;

        let from_opts = Builder::from(Options::new(CAP).with_seed(SEED));
        let from_builder = Builder::new(CAP).with_seed(SEED);
        assert_eq!(from_opts.seed(), Some(SEED));
        assert_eq!(from_builder.seed(), Some(SEED));

        let run = |builder: Builder| -> (usize, Vec<usize>, Vec<usize>) {
          let map: Map<[u8], [u8]> = builder.alloc().unwrap();
          let mut heights = Vec::with_capacity(N);
          let mut deltas = Vec::with_capacity(N);
          for i in 0..N {
            let k = (i as u64).to_be_bytes();
            let v = (i as u64).to_le_bytes();
            let h = map.next_height();
            let before = map.remaining();
            map.insert(i as u64 + 1, &k, &v).unwrap();
            heights.push(h);
            deltas.push(before - map.remaining());
          }
          let rem = map.remaining();
          map.check().unwrap();
          (rem, heights, deltas)
        };

        let r1 = run(from_opts);
        let r2 = run(from_builder);
        assert_eq!(r1, r2);
      }
    }
  };
}

versioned_suite!(sync_versioned, crate::versioned::SkipMap);
versioned_suite!(unsync_versioned, crate::unsync::versioned::SkipMap);

#[cfg(feature = "std")]
mod concurrent {
  use std::thread;

  use super::super::int_key;
  use super::*;

  #[test]
  fn concurrent_basic_mvcc() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 16 };
    const PER_THREAD: usize = if cfg!(miri) { 10 } else { 64 };
    const N: usize = THREADS * PER_THREAD;

    let map = versioned::SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in (t * PER_THREAD..(t + 1) * PER_THREAD).rev() {
            assert!(map
              .get_or_insert(i as u64, &key(i), &new_value(i))
              .unwrap()
              .is_none());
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
            let ent = map.at(i as u64).get(&key(i)).unwrap();
            assert_eq!(ent.value(), new_value(i).as_slice());
            assert_eq!(ent.version(), i as u64);
          }
        });
      }
    });
    map.check().unwrap();
  }

  #[test]
  fn concurrent_one_key_many_versions() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 8 };
    const PER_THREAD: usize = if cfg!(miri) { 6 } else { 32 };
    const N: usize = THREADS * PER_THREAD;

    let map = versioned::SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            map.insert(i as u64 + 1, b"same", &make_value(i)).unwrap();
          }
        });
      }
    });
    assert_eq!(map.len(), N);
    for i in 0..N {
      let ent = map.at(i as u64 + 1).get(b"same").unwrap();
      assert_eq!(ent.version(), i as u64 + 1);
      assert_eq!(ent.value(), make_value(i).as_slice());
    }
    map.check().unwrap();
  }

  #[test]
  fn concurrent_replace_same_version() {
    const THREADS: usize = if cfg!(miri) { 4 } else { 12 };
    const PER_THREAD: usize = if cfg!(miri) { 6 } else { 32 };

    let map = versioned::SkipMap::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        for _ in 0..2 {
          let map = map.clone();
          s.spawn(move || {
            for i in t * PER_THREAD..(t + 1) * PER_THREAD {
              map.insert(1, &int_key(i), &new_value(i)).unwrap();
            }
          });
        }
      }
    });
    assert_eq!(map.len(), THREADS * PER_THREAD);
    for i in 0..THREADS * PER_THREAD {
      assert_eq!(
        map.at(1).get(&int_key(i)).unwrap().value(),
        new_value(i).as_slice()
      );
    }
    map.check().unwrap();
  }

  #[test]
  #[cfg(not(miri))]
  fn concurrent_basic_big_values_mvcc() {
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

    let map = versioned::SkipMap::<[u8], [u8]>::new(80 << 20).unwrap();
    thread::scope(|s| {
      for t in 0..THREADS {
        let map = map.clone();
        s.spawn(move || {
          for i in t * PER_THREAD..(t + 1) * PER_THREAD {
            assert!(map
              .get_or_insert(i as u64, &key(i), &big_value(i))
              .unwrap()
              .is_none());
          }
        });
      }
    });
    assert_eq!(map.len(), N);
    for i in 0..N {
      assert_eq!(
        map.at(i as u64).get(&key(i)).unwrap().value(),
        big_value(i).as_slice()
      );
    }
    map.check().unwrap();
  }

  #[test]
  fn concurrent_version_bounds() {
    let map = versioned::SkipMap::<[u8], [u8]>::new(1 << 20).unwrap();
    let ranges: [(u64, u64); 4] = [(10, 40), (100, 140), (0, 10), (500, 540)];
    thread::scope(|s| {
      for (t, (lo, hi)) in ranges.into_iter().enumerate() {
        let map = map.clone();
        s.spawn(move || {
          let mut writer = map.writer();
          for v in lo..hi {
            let k = std::format!("t{t}-{v:04}");
            writer.insert(v, k.as_bytes(), b"v").unwrap();
          }
          if t == 3 {
            writer.insert(u64::MAX, b"max", b"top").unwrap();
          }
        });
      }
    });
    let min = map.minimum_version().unwrap();
    let max = map.maximum_version().unwrap();
    assert_eq!((min, max), (0, u64::MAX));
    for entry in map.all().iter() {
      assert!(min <= entry.version() && entry.version() <= max);
    }
    map.check().unwrap();
  }
}
