//! Searches and iteration, in both lists: where a walk ends, how often it compares, what each end
//! yields, and what other threads can do meanwhile.

use core::{
  cmp::Ordering,
  num::NonZeroU32,
  ops::{Bound, RangeBounds},
  sync::atomic::{AtomicBool, AtomicUsize, Ordering as Atomic},
};
use std::{
  format,
  sync::{Arc, Mutex},
  vec,
  vec::Vec,
};

use dbutils::{
  equivalentor::{
    BytesComparator, BytesEquivalentor, Comparator, Equivalentor, TypeRefComparator,
    TypeRefEquivalentor, TypeRefQueryComparator, TypeRefQueryEquivalentor,
  },
  types::Type,
};

use crate::{
  dynamic::{
    multiple_version::{
      sync::SkipMap as DynVersions, unsync::SkipMap as DynVersionsUnsync, Map as DynVersionsMap,
    },
    unique::{sync::SkipMap as DynUnique, unsync::SkipMap as DynUniqueUnsync, Map as DynUniqueMap},
    Builder as DynBuilder,
  },
  generic::{
    multiple_version::{
      sync::SkipMap as GenVersions, unsync::SkipMap as GenVersionsUnsync, Map as GenVersionsMap,
    },
    unique::{sync::SkipMap as GenUnique, unsync::SkipMap as GenUniqueUnsync, Map as GenUniqueMap},
    Builder as GenBuilder,
  },
  traits::List as _,
  Height, Version,
};

/// How a [`Probe`] orders two keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Order {
  Ascend,
  Descend,
  /// As `Ascend`, but keys are equivalent if they begin with the same byte.
  FirstByte,
  /// Something else for every call.
  Lies,
}

/// A comparator that writes down what it is asked.
#[derive(Debug, Clone)]
struct Probe {
  order: Order,
  /// Every question.
  calls: Arc<AtomicUsize>,
  /// Those whether two keys are equivalent.
  equal: Arc<AtomicUsize>,
  /// The keys that were put in an order, while [`Probe::keys_of`] runs.
  log: Arc<Mutex<Option<Vec<Vec<u8>>>>>,
}

impl Probe {
  fn new(order: Order) -> Self {
    Self {
      order,
      calls: Arc::new(AtomicUsize::new(0)),
      equal: Arc::new(AtomicUsize::new(0)),
      log: Arc::new(Mutex::new(None)),
    }
  }

  fn order(&self, a: &[u8], b: &[u8]) -> Ordering {
    if let Some(log) = self.log.lock().unwrap().as_mut() {
      log.push(a.to_vec());
      log.push(b.to_vec());
    }
    self.answer(a, b)
  }

  fn answer(&self, a: &[u8], b: &[u8]) -> Ordering {
    let call = self.calls.fetch_add(1, Atomic::Relaxed);
    match self.order {
      Order::Ascend | Order::FirstByte => a.cmp(b),
      Order::Descend => b.cmp(a),
      Order::Lies if crate::splitmix64(call as u64 + 1) % 2 == 0 => Ordering::Less,
      Order::Lies => Ordering::Greater,
    }
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    self.equal.fetch_add(1, Atomic::Relaxed);
    let equal = self.answer(a, b).is_eq();
    match self.order {
      Order::FirstByte => a.first() == b.first(),
      _ => equal,
    }
  }

  /// Returns what `f` returns, and how many comparisons it took.
  fn count<T>(&self, f: impl FnOnce() -> T) -> (T, usize) {
    let before = self.calls.load(Atomic::Relaxed);
    let out = f();
    (out, self.calls.load(Atomic::Relaxed) - before)
  }

  /// Returns the keys that `key` was put in an order with while `f` ran.
  fn keys_of(&self, key: &[u8], f: impl FnOnce()) -> Vec<Vec<u8>> {
    *self.log.lock().unwrap() = Some(Vec::new());
    f();
    let log = self.log.lock().unwrap().take().unwrap();
    log.into_iter().filter(|other| other != key).collect()
  }
}

impl BytesEquivalentor for Probe {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    self.same(a, b)
  }
}

impl BytesComparator for Probe {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.order(a, b)
  }
}

impl Equivalentor<[u8]> for Probe {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    self.same(a, b)
  }
}

impl Comparator<[u8]> for Probe {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.order(a, b)
  }
}

impl<'a> TypeRefEquivalentor<'a, [u8]> for Probe {
  fn equivalent_ref(&self, a: &[u8], b: &<[u8] as Type>::Ref<'a>) -> bool {
    self.same(a, b)
  }

  fn equivalent_refs(&self, a: &<[u8] as Type>::Ref<'a>, b: &<[u8] as Type>::Ref<'a>) -> bool {
    self.same(a, b)
  }
}

impl<'a> TypeRefComparator<'a, [u8]> for Probe {
  fn compare_ref(&self, a: &[u8], b: &<[u8] as Type>::Ref<'a>) -> Ordering {
    self.order(a, b)
  }

  fn compare_refs(&self, a: &<[u8] as Type>::Ref<'a>, b: &<[u8] as Type>::Ref<'a>) -> Ordering {
    self.order(a, b)
  }
}

impl<'a, Q> TypeRefQueryEquivalentor<'a, [u8], Q> for Probe
where
  Q: ?Sized + AsRef<[u8]>,
{
  fn query_equivalent_ref(&self, a: &<[u8] as Type>::Ref<'a>, b: &Q) -> bool {
    self.same(a, b.as_ref())
  }
}

impl<'a, Q> TypeRefQueryComparator<'a, [u8], Q> for Probe
where
  Q: ?Sized + AsRef<[u8]>,
{
  fn query_compare_ref(&self, a: &<[u8] as Type>::Ref<'a>, b: &Q) -> Ordering {
    self.order(a, b.as_ref())
  }
}

fn key(i: usize) -> Vec<u8> {
  format!("{i:05}").into_bytes()
}

/// The heights of a list that halves on every level, so that a search has no bad luck.
fn even_height(i: usize) -> Height {
  Height::from_u8_unchecked((i.trailing_zeros().min(13) + 1) as u8)
}

const CAPACITY: u32 = 4 << 20;

#[cfg(miri)]
const LARGE: usize = 1_000;
#[cfg(not(miri))]
const LARGE: usize = 10_000;

/// More comparisons than two searches of the largest list take.
const TWO_SEARCHES: usize = 80;

/// Runs a block with a map of each list. `$key` makes the argument that the list takes for a key.
macro_rules! both_lists {
  (($gen:ty, $dyn:ty), $probe:expr, |$map:ident| $body:block) => {{
    {
      let $map = GenBuilder::with($probe)
        .with_capacity(CAPACITY)
        .alloc::<$gen>()
        .unwrap();
      $body
    }
    {
      let $map = DynBuilder::with($probe)
        .with_capacity(CAPACITY)
        .alloc::<$dyn>()
        .unwrap();
      $body
    }
  }};
}

/// The key and version of an entry, whichever list it is from.
macro_rules! id {
  ($entry:expr) => {{
    let entry = $entry;
    let key: &[u8] = entry.key().as_ref();
    (key.to_vec(), entry.version())
  }};
}

macro_rules! key_of {
  ($entry:expr) => {{
    let entry = $entry;
    let key: &[u8] = entry.key().as_ref();
    key.to_vec()
  }};
}

#[test]
fn a_scan_ends_at_the_bound() {
  for order in [Order::Ascend, Order::Descend] {
    for len in [100, LARGE] {
      let probe = Probe::new(order);
      both_lists!(
        (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
        probe.clone(),
        |map| {
          for i in 0..len {
            map
              .insert_at_height(even_height(i + 1), key(i).as_slice(), b"v".as_slice())
              .unwrap();
          }
          let (from, to) = match order {
            Order::Ascend => (key(40), key(50)),
            _ => (key(49), key(39)),
          };
          let range = || map.range(from.as_slice()..to.as_slice());
          let wanted: Vec<_> = match order {
            Order::Ascend => (40..50).map(key).collect(),
            _ => (40..50).rev().map(key).collect(),
          };

          // Each entry is held against the far bound, and the first one behind it as well. And each is
          // asked whether it is equivalent to its neighbour, where one of the two came before.
          let mut it = range();
          let mut seen = vec![key_of!(it.next().unwrap())];
          let ((), calls) = probe.count(|| seen.extend(it.by_ref().map(|ent| key_of!(ent))));
          assert_eq!(seen, wanted);
          assert_eq!(calls, 10 + 9);

          let mut it = range();
          let mut seen = vec![key_of!(it.next_back().unwrap())];
          let ((), calls) = probe.count(|| seen.extend(it.by_ref().rev().map(|ent| key_of!(ent))));
          seen.reverse();
          assert_eq!(seen, wanted);
          assert_eq!(calls, 10 + 9);

          // A seek into the range, from either side.
          let mut it = range();
          let fifth = wanted[5].as_slice();
          for seek in [true, false] {
            let found = if seek {
              it.seek_lower_bound(Bound::Included(fifth))
            } else {
              it.seek_upper_bound(Bound::Included(fifth))
            };
            assert_eq!(key_of!(found.unwrap()), fifth);
            let (rest, calls) =
              probe.count(|| it.by_ref().map(|ent| key_of!(ent)).collect::<Vec<_>>());
            assert_eq!(rest, wanted[6..]);
            assert_eq!(calls, 5 + 4);
          }

          // A seek that begins outside of the range does not walk there.
          let (before, behind) = match order {
            Order::Ascend => (key(3), key(len - 3)),
            _ => (key(len - 3), key(3)),
          };
          let (before, behind) = (before.as_slice(), behind.as_slice());
          for bound in [Bound::Included(before), Bound::Excluded(before)] {
            let (found, calls) =
              probe.count(|| range().seek_lower_bound(bound).map(|ent| key_of!(ent)));
            assert_eq!(found.as_ref(), wanted.first());
            assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
            let (found, calls) =
              probe.count(|| range().seek_upper_bound(bound).map(|ent| key_of!(ent)));
            assert_eq!(found, None);
            assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
          }
          for bound in [Bound::Included(behind), Bound::Excluded(behind)] {
            let (found, calls) =
              probe.count(|| range().seek_upper_bound(bound).map(|ent| key_of!(ent)));
            assert_eq!(found.as_ref(), wanted.last());
            assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
            let (found, calls) =
              probe.count(|| range().seek_lower_bound(bound).map(|ent| key_of!(ent)));
            assert_eq!(found, None);
            assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
          }
        }
      );
    }
  }
}

#[test]
fn a_scan_of_versions_ends_at_the_bound() {
  let mut takes = Vec::new();
  for len in [60, LARGE / 4] {
    let probe = Probe::new(Order::Ascend);
    both_lists!(
      (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
      probe.clone(),
      |map| {
        for i in 0..len {
          for version in [1, 2, 9] {
            let height = even_height(3 * i + version as usize);
            map
              .insert_at_height(version, height, key(i).as_slice(), b"v".as_slice())
              .unwrap();
          }
        }
        let (from, to) = (key(40), key(50));
        // Version 9 of every key is not visible. What lies behind the range is not looked at for a
        // visible one either.
        let range = || map.range(5, from.as_slice()..to.as_slice());
        let wanted: Vec<_> = (40..50).map(|i| (key(i), 2)).collect();

        let mut it = range();
        let first = id!(it.next().unwrap());
        let (rest, forward) = probe.count(|| it.by_ref().map(|ent| id!(ent)).collect::<Vec<_>>());
        assert_eq!(first, wanted[0]);
        assert_eq!(rest, wanted[1..]);

        let mut it = range();
        let last = id!(it.next_back().unwrap());
        let (rest, backward) =
          probe.count(|| it.by_ref().rev().map(|ent| id!(ent)).collect::<Vec<_>>());
        assert_eq!(last, wanted[9]);
        assert_eq!(rest, wanted[..9].iter().rev().cloned().collect::<Vec<_>>());

        // Three nodes for each key, and no more than two comparisons for each node.
        assert!(forward <= 60, "{forward} comparisons");
        assert!(backward <= 60, "{backward} comparisons");
        takes.push((forward, backward));
      }
    );
  }
  assert!(takes.iter().all(|take| *take == takes[0]), "{takes:?}");
}

#[test]
fn a_search_compares_no_node_twice() {
  let probe = Probe::new(Order::Ascend);
  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    probe.clone(),
    |map| {
      let once = |key: &[u8], f: &dyn Fn()| {
        let mut asked = probe.keys_of(key, f);
        let all = asked.len();
        asked.sort();
        asked.dedup();
        assert_eq!(asked.len(), all, "a node was compared twice");
      };
      for i in 0..LARGE / 10 {
        let k = key(2 * i);
        once(&k, &|| {
          map
            .insert_at_height(even_height(i + 1), k.as_slice(), b"v".as_slice())
            .unwrap();
        });
      }
      for i in (0..LARGE / 5).step_by(37) {
        let k = key(i);
        let equal = probe.equal.load(Atomic::Relaxed);
        once(&k, &|| {
          assert_eq!(map.get(k.as_slice()).is_some(), i % 2 == 0)
        });
        // A key that the order does not find can still be equivalent to the one behind its place.
        assert_eq!(probe.equal.load(Atomic::Relaxed) - equal, i % 2);
      }
    }
  );

  // An entry that is older than the version asked for is found without comparing its key again:
  // there is one new node on each of the eight levels at most.
  let probe = Probe::new(Order::Ascend);
  both_lists!(
    (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
    probe.clone(),
    |map| {
      for i in 0..200 {
        map
          .insert_at_height(1, even_height(i + 1), key(i).as_slice(), b"v".as_slice())
          .unwrap();
      }
      for i in (0..200).step_by(7) {
        let k = key(i);
        let (found, calls) = probe.count(|| map.get(5, k.as_slice()).is_some());
        assert!(found);
        assert!(calls <= 8, "{calls} comparisons");
      }
    }
  );
}

#[test]
fn an_iterator_that_has_ended_stays_so() {
  let probe = Probe::new(Order::Ascend);
  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    probe.clone(),
    |map| {
      for i in 0..20 {
        map.insert(key(i).as_slice(), b"v".as_slice()).unwrap();
      }
      let (from, to) = (key(5), key(9));

      macro_rules! check {
        ($it:expr, $len:expr) => {{
          let mut it = $it;
          assert_eq!(it.by_ref().count(), $len);
          for _ in 0..3 {
            assert!(it.next().is_none());
            assert!(it.next_back().is_none());
          }
          assert!(it.clone().last().is_none());

          // A seek starts again.
          let ent = it
            .seek_lower_bound(Bound::Included(from.as_slice()))
            .unwrap();
          assert_eq!(key_of!(ent), from);
          assert!(it.next().is_some());

          let mut it = $it;
          assert_eq!(it.by_ref().rev().count(), $len);
          for _ in 0..3 {
            assert!(it.next_back().is_none());
            assert!(it.next().is_none());
          }

          let mut it = $it;
          for i in 0..$len {
            assert!(if i % 2 == 0 {
              it.next()
            } else {
              it.next_back()
            }
            .is_some());
          }
          for _ in 0..3 {
            assert!(it.next().is_none());
            assert!(it.next_back().is_none());
          }
        }};
      }
      check!(map.iter(), 20);
      check!(map.iter_with_tombstone(), 20);
      check!(map.range(from.as_slice()..to.as_slice()), 4);
      check!(map.range(from.as_slice()..=to.as_slice()), 5);

      // What was used up already is not the first or the last again.
      let mut it = map.iter();
      it.next();
      it.next_back();
      assert_eq!(key_of!(it.clone().last().unwrap()), key(18));
      assert_eq!(key_of!(it.next().unwrap()), key(1));

      // An empty range, and one that is upside down.
      assert!(map.range(from.as_slice()..from.as_slice()).next().is_none());
      assert!(map.range(to.as_slice()..from.as_slice()).next().is_none());
      assert!(map
        .range(to.as_slice()..from.as_slice())
        .next_back()
        .is_none());
    }
  );
}

#[test]
fn both_ends_meet_anywhere() {
  for order in [Order::Ascend, Order::Descend] {
    both_lists!(
      (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
      Probe::new(order),
      |map| {
        for i in 0..5 {
          for version in 1..=4 {
            map
              .insert(version, key(i).as_slice(), b"v".as_slice())
              .unwrap();
          }
        }
        // The newest visible version of one key is a tombstone.
        map
          .compare_remove(3, key(2).as_slice(), Atomic::AcqRel, Atomic::Acquire)
          .unwrap();
        let (from, to) = match order {
          Order::Ascend => (key(1), key(3)),
          _ => (key(3), key(1)),
        };

        macro_rules! check {
          ($it:expr, $len:expr) => {{
            let all: Vec<_> = $it.map(|ent| id!(ent)).collect();
            assert_eq!(all.len(), $len);
            for split in 0..=all.len() {
              let mut it = $it;
              let mut seen: Vec<_> = it.by_ref().take(split).map(|ent| id!(ent)).collect();
              let mut rest: Vec<_> = it.rev().map(|ent| id!(ent)).collect();
              rest.reverse();
              seen.extend(rest);
              assert_eq!(seen, all, "the front ends after {split}");
            }
          }};
        }
        check!(map.iter_all(3), 15);
        check!(map.range_all(3, from.as_slice()..=to.as_slice()), 9);
        check!(map.iter(3), 4);
        check!(map.range(3, from.as_slice()..=to.as_slice()), 2);
      }
    );
  }
}

#[test]
fn the_neighbour_of_an_entry_has_another_key() {
  both_lists!(
    (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
    Probe::new(Order::Ascend),
    |map| {
      for i in 0..4 {
        for version in 1..=3 {
          map
            .insert(version, key(i).as_slice(), b"v".as_slice())
            .unwrap();
        }
      }
      map
        .compare_remove(2, key(1).as_slice(), Atomic::AcqRel, Atomic::Acquire)
        .unwrap();

      let ent = map.get(2, key(0).as_slice()).unwrap();
      let next = ent.next().unwrap();
      assert_eq!(id!(&next), (key(2), 2));
      assert_eq!(id!(next.prev().unwrap()), (key(0), 2));
      assert_eq!(id!(next.next().unwrap()), (key(3), 2));
      assert!(next.next().unwrap().next().is_none());
      assert!(ent.prev().is_none());

      // With all versions, it is the next version.
      let ent = map.first_with_tombstone(2).unwrap();
      assert_eq!(id!(ent.next().unwrap()), (key(0), 1));
    }
  );
}

#[test]
fn a_map_knows_its_oldest_version() {
  macro_rules! check {
    ($map:expr) => {{
      let map = $map;
      assert_eq!(map.minimum_version(), Version::MAX);
      assert!(!map.may_contain_version(5));
      for version in [7, 3, 9] {
        map
          .insert(version, b"k".as_slice(), b"v".as_slice())
          .unwrap();
      }
      assert_eq!(map.minimum_version(), 3);
      assert_eq!(map.maximum_version(), 9);
      assert!(map.may_contain_version(3));
      assert!(!map.may_contain_version(2));
      assert!(map.get(2, b"k".as_slice()).is_none());
      assert_eq!(map.get(3, b"k".as_slice()).unwrap().version(), 3);
    }};
  }
  both_lists!(
    (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
    Probe::new(Order::Ascend),
    |map| { check!(map) }
  );
  both_lists!(
    (
      GenVersionsUnsync<[u8], [u8], Probe>,
      DynVersionsUnsync<Probe>
    ),
    Probe::new(Order::Ascend),
    |map| { check!(map) }
  );
}

/// A writer remembers its place on every level. Other inserts can change the upper levels and leave
/// the lowest one as it was.
#[test]
fn a_writer_and_its_map_take_turns() {
  macro_rules! check {
    ($map:expr) => {{
      let map = $map;
      let high = Height::from_u8_unchecked(4);
      // As high as the list gets: a writer that sees it grow searches from the top.
      map
        .insert_at_height(high, key(99_999).as_slice(), b"v".as_slice())
        .unwrap();
      let mut writer = map
        .writer_with_chunk_size(NonZeroU32::new(1024).unwrap())
        .unwrap();
      for round in 0..8 {
        let k = |i: usize| key(100 * round + i);
        writer
          .insert_at_height(Height::MIN, k(20).as_slice(), b"v".as_slice())
          .unwrap();
        writer
          .insert_at_height(Height::MIN, k(10).as_slice(), b"v".as_slice())
          .unwrap();
        // Behind 20 on the lowest level, and in the gap around the writer's place on the others.
        map
          .insert_at_height(high, k(30).as_slice(), b"v".as_slice())
          .unwrap();
        writer
          .insert_at_height(high, k(11).as_slice(), b"v".as_slice())
          .unwrap();
        writer
          .insert_at_height(Height::MIN, k(12).as_slice(), b"v".as_slice())
          .unwrap();
        map.as_ref().debug_assert_tower_invariants(true);
      }
      drop(writer);
      assert_eq!(map.iter().count(), 8 * 5 + 1);
    }};
  }
  both_lists!(
    (GenUniqueUnsync<[u8], [u8], Probe>, DynUniqueUnsync<Probe>),
    Probe::new(Order::Ascend),
    |map| { check!(map) }
  );
  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::Ascend),
    |map| { check!(map) }
  );
}

/// No order at all must do no more harm than to put entries into the wrong place.
#[test]
fn a_comparator_that_lies_stays_inside_the_list() {
  const N: usize = if cfg!(miri) { 40 } else { 2_000 };

  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::Lies),
    |map| {
      std::thread::scope(|s| {
        for t in 0..2 {
          let map = &map;
          s.spawn(move || {
            let mut writer = map
              .writer_with_chunk_size(NonZeroU32::new(1024).unwrap())
              .unwrap();
            for i in 0..N {
              let k = key(2 * i + t);
              let height = even_height(i + 1);
              if i % 3 == 0 {
                map
                  .insert_at_height(height, k.as_slice(), b"v".as_slice())
                  .unwrap();
              } else {
                writer
                  .insert_at_height(height, k.as_slice(), b"v".as_slice())
                  .unwrap();
              }
              assert!(
                map.get(k.as_slice()).is_none(),
                "no two keys are equal here"
              );
            }
          });
        }
      });

      assert_eq!(map.len(), 2 * N);
      assert_eq!(map.iter().count(), 2 * N);
      let (from, to) = (key(3), key(N));
      let range = || map.range(from.as_slice()..to.as_slice());
      assert!(range().count() <= 2 * N);
      assert!(range().rev().count() <= 2 * N);
      let _ = range().seek_lower_bound(Bound::Included(to.as_slice()));
      let _ = range().seek_upper_bound(Bound::Included(from.as_slice()));
    }
  );
}

/// An entry can be removed in place while an iterator looks at it, and a removal can fail because
/// the value was replaced. Both see one whole value or none.
#[test]
fn removals_and_readers_do_not_disturb_each_other() {
  const ROUNDS: usize = if cfg!(miri) { 60 } else { 20_000 };
  const VALUE: usize = 24;

  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::Ascend),
    |map| {
      for i in 0..3 {
        map
          .insert(key(i).as_slice(), [0u8; VALUE].as_slice())
          .unwrap();
      }
      let done = AtomicBool::new(false);
      let whole = |value: &[u8]| {
        assert_eq!(value.len(), VALUE);
        assert!(value.iter().all(|byte| *byte == value[0]), "{value:?}");
      };

      std::thread::scope(|s| {
        s.spawn(|| {
          for round in 0..ROUNDS {
            map
              .insert(key(1).as_slice(), [round as u8; VALUE].as_slice())
              .unwrap();
          }
          done.store(true, Atomic::Release);
        });
        for _ in 0..2 {
          s.spawn(|| {
            while !done.load(Atomic::Acquire) {
              if let Some(current) = map.remove(key(1).as_slice()).unwrap() {
                whole(current.value().as_ref());
              }
            }
          });
        }
        while !done.load(Atomic::Acquire) {
          let forward = map
            .iter()
            .inspect(|ent| whole(ent.value().as_ref()))
            .count();
          assert!((2..=3).contains(&forward));
          let backward = map
            .iter()
            .rev()
            .inspect(|ent| whole(ent.value().as_ref()))
            .count();
          assert!((2..=3).contains(&backward));
        }
      });
    }
  );
}

/// Whoever replaces a value gets the one that was there, so no value is reported twice.
#[test]
fn an_insert_returns_what_it_replaced() {
  const THREADS: usize = 3;
  const ROUNDS: usize = if cfg!(miri) { 20 } else { 5_000 };

  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::Ascend),
    |map| {
      let mut seen = Vec::new();
      std::thread::scope(|s| {
        let threads: Vec<_> = (0..THREADS)
          .map(|t| {
            let map = &map;
            s.spawn(move || {
              let mut seen = Vec::new();
              for round in 0..ROUNDS {
                let value = ((t * ROUNDS + round) as u32).to_be_bytes();
                if let Some(old) = map.insert(b"k".as_slice(), value.as_slice()).unwrap() {
                  let old: &[u8] = &old.value();
                  seen.push(u32::from_be_bytes(old.try_into().unwrap()));
                }
              }
              seen
            })
          })
          .collect();
        for thread in threads {
          seen.extend(thread.join().unwrap());
        }
      });
      let last = map.get(b"k".as_slice()).unwrap();
      let last: &[u8] = &last.value();
      seen.push(u32::from_be_bytes(last.try_into().unwrap()));

      seen.sort_unstable();
      assert_eq!(seen, (0..(THREADS * ROUNDS) as u32).collect::<Vec<_>>());
    }
  );
}

/// A removed entry has no value, so `get_or_insert` gives it one and says so.
#[test]
fn a_removed_entry_can_be_inserted_again() {
  macro_rules! value {
    ($entry:expr) => {{
      $entry.map(|entry| {
        let value: &[u8] = &entry.value();
        value.to_vec()
      })
    }};
  }

  const THREADS: usize = 3;
  const ROUNDS: usize = if cfg!(miri) { 10 } else { 2_000 };

  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::Ascend),
    |map| {
      let k = b"k".as_slice();
      map.insert(k, b"first".as_slice()).unwrap();
      map.remove(k).unwrap();
      assert!(map.get(k).is_none());
      for new in [b"second".as_slice(), b""] {
        assert_eq!(value!(map.get_or_insert(k, new).unwrap()), None);
        assert_eq!(value!(map.get(k)).as_deref(), Some(new));
        let kept = map.get_or_insert(k, b"other".as_slice()).unwrap();
        assert_eq!(value!(kept).as_deref(), Some(new));
        assert_eq!(value!(map.get(k)).as_deref(), Some(new));
        map.remove(k).unwrap();
        // A second removal has nothing to do.
        assert!(map.get_or_remove(k).unwrap().is_none());
        assert!(map.get(k).is_none());
      }
      assert_eq!(map.len(), 1);

      // One of many is the first, and all others get its value.
      for _ in 0..ROUNDS {
        map.remove(k).unwrap();
        let answers: Vec<_> = std::thread::scope(|s| {
          let threads: Vec<_> = (0..THREADS as u8)
            .map(|t| {
              let map = &map;
              s.spawn(move || (t, value!(map.get_or_insert(k, [t].as_slice()).unwrap())))
            })
            .collect();
          threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        let first: Vec<_> = answers.iter().filter(|(_, kept)| kept.is_none()).collect();
        assert_eq!(first.len(), 1, "{answers:?}");
        let winner = Some(vec![first[0].0]);
        assert!(answers
          .iter()
          .all(|(_, kept)| kept.is_none() || *kept == winner));
        assert_eq!(value!(map.get(k)), winner);
      }
    }
  );

  both_lists!(
    (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
    Probe::new(Order::Ascend),
    |map| {
      let k = b"k".as_slice();
      map.insert(3, k, b"old".as_slice()).unwrap();
      map
        .compare_remove(3, k, Atomic::AcqRel, Atomic::Acquire)
        .unwrap();
      let new = b"new".as_slice();
      assert!(map.get_or_insert(3, k, new).unwrap().is_none());
      assert_eq!(value!(map.get(3, k)).as_deref(), Some(new));
      assert_eq!(map.len(), 1);
    }
  );
}

/// A comparator can call keys equivalent that it puts in an order. They are one key for a lookup and
/// for an iterator that yields one entry for each key.
#[test]
fn equivalent_keys_need_not_be_equal() {
  let bytes = |keys: &[&str]| -> Vec<_> {
    keys
      .iter()
      .map(|key| key.as_bytes().to_vec())
      .collect::<Vec<_>>()
  };

  both_lists!(
    (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
    Probe::new(Order::FirstByte),
    |map| {
      for key in ["1bob", "1carl", "2ann"] {
        map.insert(key.as_bytes(), b"v".as_slice()).unwrap();
      }
      for (key, found) in [
        ("1", Some("1bob")),
        ("1bob", Some("1bob")),
        ("1bz", Some("1carl")),
        ("1zoe", None),
        ("2", Some("2ann")),
        ("3", None),
      ] {
        let entry = map.get(key.as_bytes()).map(|ent| key_of!(ent));
        assert_eq!(entry.as_deref(), found.map(str::as_bytes), "{key}");
      }
      let forward: Vec<_> = map.iter().map(|ent| key_of!(ent)).collect();
      assert_eq!(forward, bytes(&["1bob", "2ann"]));
      let backward: Vec<_> = map.iter().rev().map(|ent| key_of!(ent)).collect();
      assert_eq!(backward, bytes(&["2ann", "1bob"]));

      // What comes in front of an entry that the back has yielded is not yielded as well.
      let mut it = map.iter();
      let backward: Vec<_> = it.by_ref().rev().take(2).map(|ent| key_of!(ent)).collect();
      assert_eq!(backward, bytes(&["2ann", "1bob"]));
      map.insert(b"1ann".as_slice(), b"v".as_slice()).unwrap();
      assert!(it.next().is_none());
    }
  );

  both_lists!(
    (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
    Probe::new(Order::FirstByte),
    |map| {
      for (key, version) in [("1ann", 5), ("1ann", 2), ("1bob", 9), ("1bob", 3), ("2", 9)] {
        map
          .insert(version, key.as_bytes(), b"v".as_slice())
          .unwrap();
      }
      for (key, version, found) in [
        ("1", 9, Some(("1ann", 5))),
        ("1", 4, Some(("1ann", 2))),
        ("1", 1, None),
        ("1b", 4, Some(("1bob", 3))),
        ("1bob", 2, None),
        ("2", 8, None),
      ] {
        let entry = map.get(version, key.as_bytes()).map(|ent| id!(ent));
        let found = found.map(|(key, version)| (key.as_bytes().to_vec(), version));
        assert_eq!(entry, found, "{key} at {version}");
      }
      // Version 9 of "1bob" stands between the two that are visible.
      let forward: Vec<_> = map.iter(4).map(|ent| id!(ent)).collect();
      assert_eq!(forward, [(b"1ann".to_vec(), 2)]);
      let backward: Vec<_> = map.iter(4).rev().map(|ent| id!(ent)).collect();
      assert_eq!(backward, forward);
    }
  );
}

/// A key, its version, and whether it is removed.
type Row = (Vec<u8>, Version, bool);

/// What an iterator has to yield, of rows in their order. Of those that `version` sees and `inside`
/// admits, it is every one, or the first of those with equivalent keys. If that one is removed, it is
/// none of them.
fn yields(
  rows: &[Row],
  order: Order,
  version: Version,
  every: bool,
  inside: impl Fn(&[u8]) -> bool,
) -> Vec<(Vec<u8>, Version)> {
  let mut all = Vec::new();
  let mut settled: Option<&[u8]> = None;
  for (key, its, removed) in rows {
    if *its > version || !inside(key) {
      continue;
    }
    if !every {
      if settled.is_some_and(|k| equivalent(order, k, key)) {
        continue;
      }
      settled = Some(key);
    }
    if every || !removed {
      all.push((key.clone(), *its));
    }
  }
  all
}

fn equivalent(order: Order, a: &[u8], b: &[u8]) -> bool {
  match order {
    Order::FirstByte => a.first() == b.first(),
    _ => a == b,
  }
}

fn is_between(key: &[u8], start: Bound<&[u8]>, end: Bound<&[u8]>) -> bool {
  RangeBounds::<[u8]>::contains(&(start, end), key)
}

struct Random(u64);

impl Random {
  fn below(&mut self, n: usize) -> usize {
    self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
    (crate::splitmix64(self.0) % n as u64) as usize
  }

  /// Half of all entries that a map with these versions can have. The newest version stands first.
  fn rows(&mut self, versions: &[Version]) -> Vec<Row> {
    let mut rows = Vec::new();
    for key in ["1a", "1b", "1c", "2a", "2b", "2c", "3a", "3b", "3c"] {
      for version in versions {
        if self.below(2) == 0 {
          rows.push((key.as_bytes().to_vec(), *version, self.below(4) == 0));
        }
      }
    }
    rows
  }

  fn bound<'a>(&mut self, keys: &'a [Vec<u8>]) -> Bound<&'a [u8]> {
    let key = keys[self.below(keys.len())].as_slice();
    match self.below(9) {
      0 => Bound::Unbounded,
      1..=4 => Bound::Included(key),
      _ => Bound::Excluded(key),
    }
  }
}

/// Every iterator yields the same from the front, from the back, from both ends until they meet, and
/// after a seek, wherever its bounds stand among keys that are equivalent.
#[test]
fn an_iterator_yields_the_first_of_equivalent_keys() {
  const ROUNDS: usize = if cfg!(miri) { 2 } else { 100 };

  /// `$make` makes the iterator over the rows, order and version `$of`. `$every` says whether it
  /// yields all entries, and `$inside` which keys its range has.
  macro_rules! check {
    ($make:expr, $id:ident, $of:expr, $every:expr, $inside:expr, $keys:expr, $random:expr) => {{
      let (rows, order, version) = $of;
      let (rows, every, inside) = (&rows[..], $every, $inside);
      let what = || format!("{order:?} at {version}, every: {every}, of {rows:?}");
      let wanted = yields(rows, order, version, every, &inside);

      let forward: Vec<_> = $make.map(|ent| $id!(ent)).collect();
      assert_eq!(forward, wanted, "forward, {}", what());
      let mut backward: Vec<_> = $make.rev().map(|ent| $id!(ent)).collect();
      backward.reverse();
      assert_eq!(backward, wanted, "backward, {}", what());

      let mut it = $make;
      let (mut front, mut back) = (Vec::new(), Vec::new());
      loop {
        let (next, side) = if $random.below(2) == 0 {
          (it.next(), &mut front)
        } else {
          (it.next_back(), &mut back)
        };
        let Some(ent) = next else { break };
        side.push($id!(ent));
      }
      assert!(it.next().is_none() && it.next_back().is_none());
      back.reverse();
      front.append(&mut back);
      assert_eq!(front, wanted, "from both ends, {}", what());

      for _ in 0..3 {
        let to = $random.bound($keys);
        let from_there = yields(rows, order, version, every, |key| {
          inside(key) && is_between(key, to, Bound::Unbounded)
        });
        let mut it = $make;
        let found = it.seek_lower_bound(to).map(|ent| $id!(ent));
        assert_eq!(found.as_ref(), from_there.first(), "{to:?}, {}", what());
        if found.is_some() {
          let forward: Vec<_> = it.map(|ent| $id!(ent)).collect();
          assert_eq!(forward, from_there[1..], "behind {to:?}, {}", what());
          let mut it = $make;
          it.seek_lower_bound(to);
          let mut backward: Vec<_> = it.rev().map(|ent| $id!(ent)).collect();
          backward.reverse();
          assert_eq!(backward, from_there[1..], "back to {to:?}, {}", what());
        }

        // This moves the back, and the front stays where it is.
        if to == Bound::Unbounded {
          continue;
        }
        let up_to_there = yields(rows, order, version, every, |key| {
          inside(key) && is_between(key, Bound::Unbounded, to)
        });
        let mut it = $make;
        let found = it.seek_upper_bound(to).map(|ent| $id!(ent));
        assert_eq!(found.as_ref(), up_to_there.last(), "{to:?}, {}", what());
        if let Some(found) = found {
          let at = wanted.iter().position(|id| *id == found).unwrap();
          let forward: Vec<_> = it.map(|ent| $id!(ent)).collect();
          assert_eq!(forward, wanted[at + 1..], "behind {to:?}, {}", what());
          let mut it = $make;
          it.seek_upper_bound(to);
          let mut backward: Vec<_> = it.rev().map(|ent| $id!(ent)).collect();
          backward.reverse();
          assert_eq!(backward, wanted[at + 1..], "back to {to:?}, {}", what());
        }
      }
    }};
  }

  /// The neighbours of an entry are those that an iterator over the whole map yields.
  macro_rules! check_neighbours {
    ($make:expr, $id:ident) => {{
      let all: Vec<_> = $make.collect();
      let ids: Vec<_> = $make.map(|ent| $id!(ent)).collect();
      for (i, ent) in all.iter().enumerate() {
        assert_eq!(ent.next().map(|ent| $id!(ent)).as_ref(), ids.get(i + 1));
        let before = i.checked_sub(1).map(|i| &ids[i]);
        assert_eq!(ent.prev().map(|ent| $id!(ent)).as_ref(), before);
      }
    }};
  }

  macro_rules! id_without_version {
    ($entry:expr) => {{
      (key_of!($entry), Version::MIN)
    }};
  }

  let mut random = Random(1);
  let mut keys = Vec::new();
  for first in ["0", "1", "2", "3"] {
    for second in ["", "a", "ab", "b", "c", "z"] {
      keys.push([first, second].concat().into_bytes());
    }
  }
  let get = |rows: &[Row], order, version, key: &[u8]| {
    let same = |k: &[u8]| k >= key && equivalent(order, k, key);
    yields(rows, order, version, false, same).pop()
  };

  for _ in 0..ROUNDS {
    for order in [Order::Ascend, Order::FirstByte] {
      let rows = random.rows(&[0]);
      both_lists!(
        (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
        Probe::new(order),
        |map| {
          for (i, (key, _, removed)) in rows.iter().enumerate() {
            map
              .insert_at_height(even_height(i + 1), key.as_slice(), b"v".as_slice())
              .unwrap();
            if *removed {
              map.remove(key.as_slice()).unwrap();
            }
          }
          let of = (&rows, order, Version::MIN);
          for key in &keys {
            let found = map.get(key.as_slice()).map(|ent| id_without_version!(ent));
            assert_eq!(
              found,
              get(&rows, order, Version::MIN, key),
              "{key:?} in {rows:?}"
            );
          }
          let all = |_: &[u8]| true;
          check!(
            map.iter(),
            id_without_version,
            of,
            false,
            all,
            &keys,
            random
          );
          check!(
            map.iter_with_tombstone(),
            id_without_version,
            of,
            true,
            all,
            &keys,
            random
          );
          check_neighbours!(map.iter(), id_without_version);
          check_neighbours!(map.iter_with_tombstone(), id_without_version);
          for _ in 0..6 {
            let (start, end) = (random.bound(&keys), random.bound(&keys));
            let inside = |key: &[u8]| is_between(key, start, end);
            let range = || map.range::<[u8], _>((start, end));
            check!(
              range(),
              id_without_version,
              of,
              false,
              inside,
              &keys,
              random
            );
            let range = || map.range_with_tombstone::<[u8], _>((start, end));
            check!(range(), id_without_version, of, true, inside, &keys, random);
          }
        }
      );

      let rows = random.rows(&[4, 3, 2, 1]);
      both_lists!(
        (GenVersions<[u8], [u8], Probe>, DynVersions<Probe>),
        Probe::new(order),
        |map| {
          for (i, (key, version, removed)) in rows.iter().enumerate() {
            let height = even_height(i + 1);
            map
              .insert_at_height(*version, height, key.as_slice(), b"v".as_slice())
              .unwrap();
            if *removed {
              map
                .compare_remove(*version, key.as_slice(), Atomic::AcqRel, Atomic::Acquire)
                .unwrap();
            }
          }
          let version = random.below(5) as Version;
          let of = (&rows, order, version);
          for key in &keys {
            let found = map.get(version, key.as_slice()).map(|ent| id!(ent));
            let wanted = get(&rows, order, version, key);
            assert_eq!(found, wanted, "{key:?} at {version} in {rows:?}");
          }
          let all = |_: &[u8]| true;
          check!(map.iter(version), id, of, false, all, &keys, random);
          check!(map.iter_all(version), id, of, true, all, &keys, random);
          check_neighbours!(map.iter(version), id);
          check_neighbours!(map.iter_all(version), id);
          for _ in 0..6 {
            let (start, end) = (random.bound(&keys), random.bound(&keys));
            let inside = |key: &[u8]| is_between(key, start, end);
            let range = || map.range::<[u8], _>(version, (start, end));
            check!(range(), id, of, false, inside, &keys, random);
            let range = || map.range_all::<[u8], _>(version, (start, end));
            check!(range(), id, of, true, inside, &keys, random);
          }
        }
      );
    }
  }
}

/// Entries that are there all the time are yielded while other threads insert between them. All come in
/// their order, and of those with equivalent keys only one.
#[test]
fn others_insert_while_an_iterator_walks() {
  const GROUPS: usize = if cfg!(miri) { 8 } else { 200 };
  const INSERTS: usize = if cfg!(miri) { 30 } else { 20_000 };

  for order in [Order::Ascend, Order::FirstByte] {
    both_lists!(
      (GenUnique<[u8], [u8], Probe>, DynUnique<Probe>),
      Probe::new(order),
      |map| {
        // One of every second group. Others come before and behind it.
        let from_the_start: Vec<_> = (0..GROUPS as u8)
          .step_by(2)
          .map(|group| vec![group, 128])
          .collect();
        for key in &from_the_start {
          map.insert(key.as_slice(), b"v".as_slice()).unwrap();
        }
        let check = |keys: &[Vec<u8>]| {
          for two in keys.windows(2) {
            assert!(
              two[0] < two[1] && !equivalent(order, &two[0], &two[1]),
              "{two:?}"
            );
          }
          for key in &from_the_start {
            let found = match order {
              Order::FirstByte => keys.binary_search_by_key(&key[0], |key| key[0]),
              _ => keys.binary_search(key),
            };
            assert!(found.is_ok(), "{key:?} is missing");
          }
        };

        let left = AtomicUsize::new(2);
        std::thread::scope(|s| {
          for seed in 0..2 {
            let (map, left) = (&map, &left);
            s.spawn(move || {
              let mut random = Random(seed);
              for _ in 0..INSERTS {
                let key = [random.below(GROUPS) as u8, random.below(256) as u8];
                map.insert(key.as_slice(), b"w".as_slice()).unwrap();
              }
              left.fetch_sub(1, Atomic::Release);
            });
          }
          let mut random = Random(2);
          loop {
            let last = left.load(Atomic::Acquire) == 0;
            let forward: Vec<_> = map.iter().map(|ent| key_of!(ent)).collect();
            check(&forward);
            let mut backward: Vec<_> = map.iter().rev().map(|ent| key_of!(ent)).collect();
            backward.reverse();
            check(&backward);
            let mut it = map.iter();
            let split = random.below(2 * GROUPS);
            let mut both: Vec<_> = it.by_ref().take(split).map(|ent| key_of!(ent)).collect();
            let mut rest: Vec<_> = it.rev().map(|ent| key_of!(ent)).collect();
            rest.reverse();
            both.append(&mut rest);
            check(&both);
            if last {
              break;
            }
          }
        });
      }
    );
  }
}
