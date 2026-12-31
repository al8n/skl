//! Unit and concurrency tests for `versioned::SkipMap` and `unsync::versioned::SkipMap`.

use core::ops::Bound;
use std::vec::Vec;

use keyway::{Invalid, Out};

use crate::error::Error;
#[cfg(feature = "std")]
use crate::versioned;

use super::{key, make_value, new_value, Ttl, ARENA_SIZE};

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
        l.check().unwrap();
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
              // Node reservations align up to `LINK` (8 bytes), so `requested` can be up to 7
              // bytes below `available` when alignment padding pushes the allocation past capacity.
              assert!(needs > 0 && needs + 7 > left);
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
}
