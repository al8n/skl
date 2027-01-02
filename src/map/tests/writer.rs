//! Writers, batches and lookups of several keys. Each does what the map's own calls do, one after the
//! other.

use core::{array, cell::Cell, cmp::Ordering};
use std::{
  collections::BTreeMap,
  panic::{catch_unwind, AssertUnwindSafe},
  rc::Rc,
  vec,
  vec::Vec,
};

use keyway::{Ascend, Comparator, Descend, Equivalentor, Invalid, Natural, Out, Stored};
use rarena_allocator::segment::AnySegment;

use crate::{
  list::{at, Moment, MAX_HEIGHT},
  splitmix64, Builder, By, Error, Freelist, With,
};

use super::{FirstByte, LeU64, Random, RejectingKey, RejectingVal, Ttl, ARENA_SIZE};

const STEPS: usize = if cfg!(miri) { 60 } else { 600 };
const ROUNDS: usize = if cfg!(miri) { 5 } else { 60 };

/// Forty keys. Many have the same beginning, one is empty, and one is longer than what is kept on the
/// stack.
fn keys() -> Vec<Vec<u8>> {
  let mut keys: Vec<Vec<u8>> = (0..38_u8)
    .map(|i| [&b"key"[..usize::from(i) % 4], &[b'a' + i % 3, i]].concat())
    .collect();
  keys.push(Vec::new());
  keys.push(vec![b'k'; 300]);
  keys
}

/// Bytes as they are. Some of them are refused, and nobody has to write them to find out.
struct Checked;

impl Stored for Checked {
  type View<'a> = &'a [u8];
  const ORDERED: bool = true;

  fn size(view: &&[u8]) -> usize {
    view.len()
  }

  fn encode(view: &&[u8], mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(view)
  }

  fn decode(bytes: &[u8]) -> Result<&[u8], Invalid> {
    if bytes.first() == Some(&b'?') {
      return Err(Invalid::new("refused"));
    }
    Ok(bytes)
  }

  fn as_bytes<'v>(view: &'v &[u8]) -> Option<&'v [u8]> {
    Some(view)
  }
}

/// Returns a value of up to 25 bytes.
fn value(i: u64) -> &'static [u8] {
  static BYTES: [u8; 281] = {
    let mut bytes = [0; 281];
    let mut i = 0;
    while i < bytes.len() {
      bytes[i] = (i * i) as u8;
      i += 1;
    }
    bytes
  };
  let start = (i % 256) as usize;
  &BYTES[start..start + (i >> 8) as usize % 26]
}

/// What a batch may not change before it is inserted: the bytes of the map, how much is left, and how
/// high the next entry will be.
macro_rules! state {
  ($map:expr) => {{
    // SAFETY: Each map that comes here was made in zeroed memory, and no other thread has it.
    #[allow(unsafe_code)]
    let bytes = unsafe { $map.arena().allocated_memory() }.to_vec();
    (bytes, $map.len(), $map.remaining(), $map.next_height())
  }};
}

/// Puts random batches into one map, and their items one after the other into a second one and into a
/// map of the standard library. All three have the same after each batch.
macro_rules! batches {
  ($map:ty, $order:expr, $seed:literal, $key:expr, $value:expr) => {{
    let mut rng = Random($seed);
    let batches = <$map>::with_comparator(ARENA_SIZE, $order).unwrap();
    let singles = <$map>::with_comparator(ARENA_SIZE, $order).unwrap();
    let mut model = BTreeMap::new();
    for _ in 0..ROUNDS {
      let items: Vec<_> = (0..rng.below(25))
        .map(|_| {
          let key = $key(rng.below(40));
          let some = rng.below(4) > 0;
          (key, some.then(|| $value(rng.next())))
        })
        .collect();
      batches.reserve(items.iter().copied()).unwrap().insert();
      batches.check().unwrap();
      for &(key, value) in &items {
        if let Some(value) = value {
          singles.insert(key, value).unwrap();
          model.insert(key, Some(value));
        } else {
          singles.remove(key);
          if let Some(value) = model.get_mut(&key) {
            *value = None;
          }
        }
      }
      let mut rows = rows!(=> batches);
      assert_eq!(rows, rows!(=> singles));
      rows.sort_unstable();
      let model: Vec<_> = model
        .iter()
        .map(|(&key, &value)| (key, value, ()))
        .collect();
      assert_eq!(rows, model);
      assert_eq!(batches.len(), model.len());
    }
  }};
}

/// The same with versions.
macro_rules! batches_with_versions {
  ($map:ty, $order:expr, $seed:literal, $key:expr, $value:expr) => {{
    let mut rng = Random($seed);
    let batches = <$map>::with_comparator(ARENA_SIZE, $order).unwrap();
    let singles = <$map>::with_comparator(ARENA_SIZE, $order).unwrap();
    let mut model = BTreeMap::new();
    for _ in 0..ROUNDS {
      let items: Vec<_> = (0..rng.below(25))
        .map(|_| {
          let key = $key(rng.below(40));
          let some = rng.below(4) > 0;
          let value = some.then(|| $value(rng.next()));
          (rng.below(4) as u64, key, value)
        })
        .collect();
      batches.reserve(items.iter().copied()).unwrap().insert();
      batches.check().unwrap();
      for &(version, key, value) in &items {
        if let Some(value) = value {
          singles.insert(version, key, value).unwrap();
        } else {
          singles.remove(version, key).unwrap();
        }
        model.insert((key, version), value);
      }
      let mut rows = rows!(versions => batches);
      assert_eq!(rows, rows!(versions => singles));
      rows.sort_unstable();
      let model: Vec<_> = model
        .iter()
        .map(|(&(key, version), &value)| (key, version, value, ()))
        .collect();
      assert_eq!(rows, model);
      assert_eq!(batches.len(), model.len());
    }
  }};
}

/// Panics when it is asked about one key, as soon as it is armed.
#[derive(Debug, Clone)]
struct Refuses(Rc<Cell<bool>>);

impl Equivalentor<&[u8]> for Refuses {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    self.compare(a, b).is_eq()
  }
}

impl Comparator<&[u8]> for Refuses {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    assert!(!self.0.get() || (a != b"bad" && b != b"bad"), "on purpose");
    a.cmp(b)
  }
}

/// Counts how often it is asked.
#[derive(Debug, Clone)]
struct Counts(Rc<Cell<usize>>);

impl Equivalentor<u64> for Counts {
  fn equivalent(&self, a: u64, b: u64) -> bool {
    self.compare(a, b).is_eq()
  }
}

impl Comparator<u64> for Counts {
  fn compare(&self, a: u64, b: u64) -> Ordering {
    self.0.set(self.0.get() + 1);
    a.cmp(&b)
  }
}

/// Gives the same items each time, until somebody sets another value for one of them.
#[derive(Clone)]
struct Changes<'a> {
  keys: core::ops::Range<u64>,
  fourth: &'a Cell<u64>,
}

impl Iterator for Changes<'_> {
  type Item = (u64, Option<u64>);

  fn next(&mut self) -> Option<Self::Item> {
    let key = self.keys.next()?;
    Some((key, Some(if key == 3 { self.fourth.get() } else { 1 })))
  }
}

macro_rules! unversioned {
  ($name:ident, $map:path) => {
    mod $name {
      use $map as Map;

      use super::*;

      #[test]
      fn writers_answer_what_the_map_answers() {
        let mut rng = Random(1);
        let keys = keys();
        let by_map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let by_writers = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let mut writer = by_writers.writer().with_chunk(600);
        let mut owned = by_writers.writer_owned();
        for step in 0..STEPS {
          let (key, value) = (keys[rng.below(keys.len())].as_slice(), value(rng.next()));
          let call = rng.below(5);
          macro_rules! answer {
            ($to:expr) => {
              match call {
                0 => $to.insert(key, value),
                1 => $to.insert_with(key, 30, |mut out| out.put(value)),
                2 => $to.get_or_insert(key, value),
                3 => $to.get_or_insert_with(key, 30, |mut out| out.put(value)),
                _ => Ok($to.remove(key)),
              }
              .unwrap()
              .map(|entry| (entry.key().to_vec(), entry.value().to_vec()))
            };
          }
          let wanted = answer!(by_map);
          let answer = match rng.below(4) {
            0 => answer!(by_writers),
            1 => answer!(owned),
            _ => answer!(writer),
          };
          assert_eq!(answer, wanted, "step {step}");
          by_writers.check().unwrap();
        }
        assert_eq!(rows!(=> by_writers), rows!(=> by_map));
      }

      #[test]
      fn writers_answer_what_the_map_answers_with_trailers() {
        let mut rng = Random(2);
        let by_map = Map::<u64, u64, Descend, Ttl>::with_comparator(ARENA_SIZE, Descend).unwrap();
        let by_writers =
          Map::<u64, u64, Descend, Ttl>::with_comparator(ARENA_SIZE, Descend).unwrap();
        let mut writer = by_writers.writer();
        let mut owned = by_writers.writer_owned().with_chunk(200);
        for step in 0..STEPS as u64 {
          let (key, ttl) = (rng.below(30) as u64, Ttl(rng.below(3) as u64));
          let call = rng.below(3);
          macro_rules! answer {
            ($to:expr) => {
              match call {
                0 => $to.insert_with_trailer(key, step, ttl),
                1 => $to.get_or_insert_with_trailer(key, step, ttl),
                _ => $to.remove_with_trailer(key, ttl),
              }
              .unwrap()
              .map(|entry| row!(entry))
            };
          }
          let wanted = answer!(by_map);
          let answer = if rng.below(2) == 0 {
            answer!(owned)
          } else {
            answer!(writer)
          };
          assert_eq!(answer, wanted, "step {step}");
          by_writers.check().unwrap();
        }
        assert_eq!(rows!(=> by_writers), rows!(=> by_map));
      }

      #[test]
      fn a_batch_is_its_items_one_after_the_other() {
        let keys = keys();
        let bytes = |i: usize| keys[i].as_slice();
        let word = |i: usize| ["", "a", "ab", "abc", "b", "ba", "zebra"][i % 7];
        let number = |i: usize| i as u64 * 257;
        let same = |n: u64| n;
        batches!(Map<[u8], [u8]>, Ascend, 1, bytes, value);
        batches!(Map<[u8], u64, Descend>, Descend, 2, bytes, same);
        batches!(Map<u64, [u8], Descend>, Descend, 3, number, value);
        batches!(Map<LeU64, u64, By<Natural>>, By(Natural), 4, number, same);
        batches!(Map<str, [u8], By<Natural>>, By(Natural), 5, word, value);
        batches!(
          Map<[u8], u64, With<Ascend, FirstByte>>,
          With(Ascend, FirstByte),
          6,
          bytes,
          same
        );
      }

      #[test]
      fn a_batch_with_trailers_is_its_items_one_after_the_other() {
        let mut rng = Random(7);
        let keys = keys();
        let batches = Map::<[u8], u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        let singles = Map::<[u8], u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        for _ in 0..ROUNDS {
          let items: Vec<_> = (0..rng.below(25))
            .map(|_| {
              let key = keys[rng.below(keys.len())].as_slice();
              let value = (rng.below(4) > 0).then(|| rng.next());
              (key, value, Ttl(rng.below(3) as u64))
            })
            .collect();
          let reserved = batches.reserve_with_trailer(items.iter().copied());
          reserved.unwrap().insert();
          batches.check().unwrap();
          for &(key, value, ttl) in &items {
            if let Some(value) = value {
              singles.insert_with_trailer(key, value, ttl).unwrap();
            } else {
              singles.remove_with_trailer(key, ttl).unwrap();
            }
          }
          assert_eq!(rows!(=> batches), rows!(=> singles));
        }
      }

      /// One item more each time, until they do not fit.
      #[test]
      fn a_batch_that_does_not_fit_leaves_nothing() {
        let map: Map<u64, [u8]> = Builder::new(8 << 10).with_zeroed(true).alloc().unwrap();
        for i in 0..20 {
          map.insert(i, value(i << 9)).unwrap();
        }
        let before = state!(map);
        let batch = |len: u64| (0..len).map(|i| (100 + i, Some(value(i << 10 | i))));
        let mut fits = 0;
        loop {
          match map.reserve(batch(fits + 1)) {
            // It was not inserted, so its memory goes back.
            Ok(reserved) => drop(reserved),
            Err(Error::Full { needs, left }) => {
              assert!(needs > left && left == map.remaining());
              assert_eq!(state!(map), before);
              break;
            }
            Err(error) => panic!("{error}"),
          }
          assert_eq!(state!(map), before);
          fits += 1;
        }
        assert!(fits > 50, "{fits}");
        map.reserve(batch(fits)).unwrap().insert();
        assert_eq!(map.len() as u64, 20 + fits);
        for (key, value) in batch(fits) {
          assert_eq!(map.get(key).map(|entry| entry.value()), value);
        }
        map.check().unwrap();
      }

      /// A key cannot be written or read, or a value cannot, at any place of a batch.
      #[test]
      fn a_batch_with_a_wrong_item_leaves_nothing() {
        macro_rules! check {
          ($key:ty, $value:ty, $some:expr, $wrong:expr) => {
            let map: Map<$key, $value> =
              Builder::new(8 << 10).with_zeroed(true).alloc().unwrap();
            map.insert(b"there", $some).unwrap();
            let before = state!(map);
            for wrong in $wrong {
              for place in 0..3 {
                let mut items = vec![(&b"a"[..], Some($some)), (b"there", None)];
                items.insert(place, wrong);
                let failed = map.reserve(items.iter().copied());
                assert!(matches!(failed, Err(Error::Invalid(_))));
                assert_eq!(state!(map), before);
              }
            }
            map.check().unwrap();
          };
        }
        let wrong = [
          (&b"!"[..], Some(1)),
          (b"?", Some(1)),
          (b"?", None),
          (b"b", Some(u64::MAX)),
          (b"b", Some(u64::MAX - 1)),
        ];
        check!(RejectingKey, RejectingVal, 1, wrong);
        // These have their bytes already, so they are not written before.
        let fine = &b"fine"[..];
        let wrong = [(&b"?"[..], Some(fine)), (b"?", None), (b"b", Some(b"?"))];
        check!(Checked, Checked, fine, wrong);
      }

      /// The entries of a batch have the heights that their memory was reserved for. So they need all
      /// of it, but for the bytes in front of the first one, and nothing from the map.
      #[test]
      fn a_batch_needs_what_it_has_reserved() {
        let map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        for round in 0..ROUNDS as u8 {
          // All of them are new, and no size has to be rounded up.
          let keys: Vec<[u8; 16]> = (0..round % 40).map(|i| [[round, i]; 8].concat().try_into().unwrap()).collect();
          let reserved = map.reserve(keys.iter().map(|key| (&key[..], Some(&key[..]))));
          let reserved = reserved.unwrap();
          let left = map.remaining();
          reserved.insert();
          assert!((left..left + 8).contains(&map.remaining()), "round {round}");
        }
        map.check().unwrap();
      }

      /// A batch needs its memory in one piece at the end of the arena. What was given back before is
      /// no such piece, even if it is large enough, and it stays as it is.
      #[test]
      fn a_batch_does_not_take_what_was_given_back() {
        for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
          let builder = Builder::new(16 << 10).with_zeroed(true).with_freelist(freelist);
          let map: Map<u64, [u8]> = builder.alloc().unwrap();
          let batch = |len: u64| (0..len).map(|i| (1_000 + i, Some(&[7_u8; 40][..])));
          let given_back = map.reserve(batch(60)).unwrap();
          let mut rows = 0;
          while map.remaining() > 2_200 {
            map.insert(rows, &[7; 8]).unwrap();
            rows += 1;
          }
          drop(given_back);

          // There is room, but before the batch has it, somebody else takes some.
          let other = map.clone();
          at(Moment::Room, move || {
            other.insert(500, &[7; 1_000]).unwrap();
          });
          let full = map.reserve(batch(20));
          assert!(matches!(full, Err(Error::Full { needs, left }) if needs > left));
          assert_eq!(map.len() as u64, rows + 1);

          let before = state!(map);
          let full = map.reserve(batch(20));
          assert!(matches!(full, Err(Error::Full { needs, left }) if needs > left));
          assert_eq!(state!(map), before);

          // Entries that come one by one do take it.
          let left = map.remaining();
          for i in 0..40 {
            map.insert(2_000 + i, &[7; 40]).unwrap();
          }
          assert!(left < 40 * 64, "{left}");
          map.check().unwrap();
        }
      }

      #[test]
      fn a_batch_gives_back_what_nobody_stands_behind() {
        let map = Map::<u64, u64>::new(ARENA_SIZE).unwrap();
        let batch = [(1, Some(1)), (2, None), (3, Some(3))];
        let free = map.remaining();
        let first = map.reserve(batch).unwrap();
        let taken = free - map.remaining();
        assert!(taken > 80, "{taken}");
        let second = map.reserve(batch).unwrap();
        drop(second);
        assert_eq!(map.remaining(), free - taken);
        drop(first);
        assert_eq!(map.remaining(), free);

        // Now somebody takes the memory behind it.
        let first = map.reserve(batch).unwrap();
        map.insert(9, 9).unwrap();
        let (free, lost) = (map.remaining(), map.arena().discarded());
        drop(first);
        assert_eq!(map.remaining(), free);
        assert_eq!((map.arena().discarded() - lost) as usize, taken);
        assert_eq!(rows!(=> map), [(9, Some(9), ())]);

        // A batch of nothing, and one that removes what is not there.
        let none: [(u64, Option<u64>); 0] = [];
        map.reserve(none).unwrap().insert();
        map.reserve([(2, None)]).unwrap().insert();
        assert_eq!(rows!(=> map), [(9, Some(9), ())]);
      }

      /// Another thread gives a key a new value while a batch takes the old one away. The removal
      /// comes later, so in the end there is none.
      #[test]
      fn a_batch_removes_what_came_in_between() {
        let map = Map::<u64, u64>::new(ARENA_SIZE).unwrap();
        map.insert(1, 10).unwrap();
        let reserved = map.reserve([(1, None), (2, Some(20))]).unwrap();
        let same = map.clone();
        at(Moment::Found, move || {
          same.insert(1, 11).unwrap();
        });
        reserved.insert();
        assert_eq!(rows!(=> map), [(1, None, ()), (2, Some(20), ())]);

        let map = Map::<u64, u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        map.insert_with_trailer(1, 10, Ttl(5)).unwrap();
        let reserved = map.reserve_with_trailer([(1, None, Ttl(7))]).unwrap();
        let same = map.clone();
        at(Moment::Found, move || {
          same.insert_with_trailer(1, 11, Ttl(6)).unwrap();
        });
        reserved.insert();
        assert_eq!(rows!(=> map), [(1, None, Ttl(7))]);
        map.check().unwrap();
      }

      #[test]
      fn an_order_that_panics_leaves_the_items_before() {
        let armed = Rc::new(Cell::new(false));
        let order = By(Refuses(armed.clone()));
        let map = Map::<[u8], u64, By<Refuses>>::with_comparator(ARENA_SIZE, order).unwrap();
        map.insert(b"b", 0).unwrap();
        let batch = [
          (&b"a"[..], Some(1)),
          (b"b", None),
          (b"bad", Some(3)),
          (b"c", Some(4)),
        ];
        let reserved = map.reserve(batch).unwrap();
        armed.set(true);
        assert!(catch_unwind(AssertUnwindSafe(|| reserved.insert())).is_err());
        armed.set(false);
        map.check().unwrap();
        assert_eq!(map.get(b"a").unwrap().value(), 1);
        assert!(map.get(b"b").is_none());
        assert!(map.get(b"c").is_none());
        // The map still works, and so does the batch if it comes again.
        map.reserve(batch).unwrap().insert();
        map.check().unwrap();
        assert_eq!(map.iter().count(), 3);
      }

      /// An iterator gives other items the second time. That is its fault, and the map stays whole.
      #[test]
      fn a_batch_that_changes_leaves_a_map() {
        let map = Map::<u64, RejectingVal>::new(ARENA_SIZE).unwrap();
        let fourth = Cell::new(1);
        let batch = Changes {
          keys: 0..6,
          fourth: &fourth,
        };
        let reserved = map.reserve(batch).unwrap();
        fourth.set(u64::MAX);
        assert!(catch_unwind(AssertUnwindSafe(|| reserved.insert())).is_err());
        map.check().unwrap();
        assert_eq!(map.len(), 3);
      }

      /// What a writer leaves over feeds all later entries. So the arena ends where it did, and there
      /// is no chunk either. The entries have different heights all the same, and a search takes as
      /// many steps as elsewhere.
      #[test]
      fn entries_in_old_bytes_are_as_high_as_others() {
        const ENTRIES: usize = if cfg!(miri) { 300 } else { 10_000 };
        let key = |i: usize| splitmix64(i as u64) >> 1;
        for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
          let asked = Rc::new(Cell::new(0));
          let builder = Builder::with_comparator(ENTRIES as u32 * 100, By(Counts(asked.clone())))
            .with_seed(7);
          let fresh: Map<u64, u64, By<Counts>> = builder.clone().alloc().unwrap();
          let map: Map<u64, u64, By<Counts>> = builder.with_freelist(freelist).alloc().unwrap();

          let chunk = map.remaining() as u32 - 1000;
          let mut writer = map.writer().with_chunk(chunk);
          writer.insert(u64::MAX, 0).unwrap();
          // These stand behind the chunk. In the end there is no room for the smallest one.
          let mut behind = u64::MAX - 1;
          while map.insert_at_height(1, behind, 0, ()).is_ok() {
            behind -= 1;
          }
          drop(writer);

          let end = map.arena().allocated();
          let mut writer = map.writer();
          let mut heights = [0; MAX_HEIGHT + 1];
          for i in 0..ENTRIES {
            heights[map.next_height()] += 1;
            if i % 2 == 0 {
              map.insert(key(i), i as u64).unwrap();
            } else {
              writer.insert(key(i), i as u64).unwrap();
            }
            fresh.insert(key(i), i as u64).unwrap();
          }
          assert_eq!(map.arena().allocated(), end);
          map.check().unwrap();

          for height in 1..if cfg!(miri) { 2 } else { 6 } {
            let higher: usize = heights[height + 1..].iter().sum();
            let wanted = ENTRIES >> height;
            assert!(higher.abs_diff(wanted) < wanted / 3, "{heights:?}");
          }
          let steps = |map: &Map<u64, u64, By<Counts>>| {
            asked.set(0);
            for i in 0..ENTRIES {
              assert_eq!(map.get(key(i)).unwrap().value(), i as u64);
            }
            asked.get()
          };
          let (old, new) = (steps(&map), steps(&fresh));
          assert!(old < new + new / 2, "{old} steps instead of {new}");
        }
      }

      /// Below 200 entries the tests look keys up one after the other, and from there on in turns.
      #[test]
      fn many_lookups_answer_what_each_of_them_answers() {
        let mut rng = Random(8);
        for entries in [0, 3, 190, if cfg!(miri) { 210 } else { 1_000 }] {
          let keys: Vec<Vec<u8>> = (0..entries + 3)
            .map(|i| {
              // Some are longer than what the lookups keep of a key.
              let len = if i % 9 == 4 { 70 } else { 3 + i % 5 };
              [&(i as u32).to_be_bytes()[1..], &vec![b'x'; len]].concat()
            })
            .collect();
          let bytes = Map::<[u8], u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
          let coarse = With(Ascend, FirstByte);
          let coarse =
            Map::<[u8], u64, With<Ascend, FirstByte>>::with_comparator(ARENA_SIZE, coarse).unwrap();
          let numbers =
            Map::<LeU64, u64, By<Natural>>::with_comparator(ARENA_SIZE, By(Natural)).unwrap();
          let written = Map::<RejectingKey, u64>::new(ARENA_SIZE).unwrap();
          for (i, key) in keys.iter().enumerate().take(entries) {
            let n = i as u64;
            bytes.insert_with_trailer(key, n, Ttl(n % 3)).unwrap();
            coarse.insert(key, n).unwrap();
            numbers.insert(n * 7, n).unwrap();
            written.insert(key, n).unwrap();
            if i % 11 == 5 {
              bytes.remove_with_trailer(key, Ttl(1)).unwrap();
              coarse.remove(key);
              numbers.remove(n * 7);
              written.remove(key);
            }
          }
          for _ in 0..if cfg!(miri) { 2 } else { 100 } {
            let picks: [usize; 11] = array::from_fn(|_| rng.below(keys.len()));
            macro_rules! check {
              ($from:expr, $key:expr) => {
                let many = $from.get_many(picks.map($key));
                for (entry, pick) in many.into_iter().zip(picks) {
                  let key = $key(pick);
                  let found = entry.map(|entry| row!(entry));
                  let wanted = $from.get(key).map(|entry| row!(entry));
                  assert_eq!(found, wanted, "{key:?} of {entries}");
                }
              };
            }
            let key = |i: usize| keys[i].as_slice();
            check!(bytes, key);
            check!(bytes.valid_at(1), key);
            check!(bytes.all(), key);
            check!(coarse, key);
            // Every thirteenth is not there.
            check!(numbers, |i: usize| i as u64 * 7 + (i as u64 % 13) / 12);
            check!(written, |i: usize| if i % 7 == 6 {
              &b"!cannot be written"[..]
            } else {
              key(i)
            });
          }
        }
      }
    }
  };
}

macro_rules! versioned {
  ($name:ident, $map:path) => {
    mod $name {
      use $map as Map;

      use super::*;

      #[test]
      fn writers_answer_what_the_map_answers() {
        let mut rng = Random(1);
        let keys = keys();
        let by_map = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let by_writers = Map::<[u8], [u8]>::new(ARENA_SIZE).unwrap();
        let mut writer = by_writers.writer().with_chunk(600);
        let mut owned = by_writers.writer_owned();
        for step in 0..STEPS {
          let (key, value) = (keys[rng.below(keys.len())].as_slice(), value(rng.next()));
          let version = rng.below(4) as u64;
          let call = rng.below(6);
          macro_rules! answer {
            ($to:expr) => {
              match call {
                0 => $to.insert(version, key, value),
                1 => $to.insert_with(version, key, 30, |mut out| out.put(value)),
                2 => $to.get_or_insert(version, key, value),
                3 => $to.get_or_insert_with(version, key, 30, |mut out| out.put(value)),
                4 => $to.remove(version, key),
                _ => $to.get_or_remove(version, key),
              }
              .unwrap()
              .map(|entry| {
                let (key, value) = (entry.key().to_vec(), entry.value().to_vec());
                (key, entry.version(), value)
              })
            };
          }
          let wanted = answer!(by_map);
          let answer = match rng.below(4) {
            0 => answer!(by_writers),
            1 => answer!(owned),
            _ => answer!(writer),
          };
          assert_eq!(answer, wanted, "step {step}");
          by_writers.check().unwrap();
        }
        assert_eq!(rows!(versions => by_writers), rows!(versions => by_map));
      }

      #[test]
      fn writers_answer_what_the_map_answers_with_trailers() {
        let mut rng = Random(2);
        let by_map = Map::<u64, u64, Descend, Ttl>::with_comparator(ARENA_SIZE, Descend).unwrap();
        let by_writers =
          Map::<u64, u64, Descend, Ttl>::with_comparator(ARENA_SIZE, Descend).unwrap();
        let mut writer = by_writers.writer();
        let mut owned = by_writers.writer_owned().with_chunk(200);
        for step in 0..STEPS as u64 {
          let (key, ttl) = (rng.below(20) as u64, Ttl(rng.below(3) as u64));
          let (version, call) = (rng.below(4) as u64, rng.below(3));
          macro_rules! answer {
            ($to:expr) => {
              match call {
                0 => $to.insert_with_trailer(version, key, step, ttl),
                1 => $to.get_or_insert_with_trailer(version, key, step, ttl),
                _ => $to.remove_with_trailer(version, key, ttl),
              }
              .unwrap()
              .map(|entry| row!(versions entry))
            };
          }
          let wanted = answer!(by_map);
          let answer = if rng.below(2) == 0 {
            answer!(owned)
          } else {
            answer!(writer)
          };
          assert_eq!(answer, wanted, "step {step}");
          by_writers.check().unwrap();
        }
        assert_eq!(rows!(versions => by_writers), rows!(versions => by_map));
      }

      #[test]
      fn a_batch_is_its_items_one_after_the_other() {
        let keys = keys();
        let bytes = |i: usize| keys[i].as_slice();
        let word = |i: usize| ["", "a", "ab", "abc", "b", "ba", "zebra"][i % 7];
        let number = |i: usize| i as u64 * 257;
        let same = |n: u64| n;
        batches_with_versions!(Map<[u8], [u8]>, Ascend, 1, bytes, value);
        batches_with_versions!(Map<[u8], u64, Descend>, Descend, 2, bytes, same);
        batches_with_versions!(Map<u64, [u8], Descend>, Descend, 3, number, value);
        batches_with_versions!(Map<LeU64, u64, By<Natural>>, By(Natural), 4, number, same);
        batches_with_versions!(Map<str, [u8], By<Natural>>, By(Natural), 5, word, value);
        batches_with_versions!(
          Map<[u8], u64, With<Ascend, FirstByte>>,
          With(Ascend, FirstByte),
          6,
          bytes,
          same
        );
      }

      #[test]
      fn a_batch_with_trailers_is_its_items_one_after_the_other() {
        let mut rng = Random(7);
        let keys = keys();
        let batches = Map::<[u8], u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        let singles = Map::<[u8], u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        for _ in 0..ROUNDS {
          let items: Vec<_> = (0..rng.below(25))
            .map(|_| {
              let key = keys[rng.below(keys.len())].as_slice();
              let value = (rng.below(4) > 0).then(|| rng.next());
              (rng.below(4) as u64, key, value, Ttl(rng.below(3) as u64))
            })
            .collect();
          let reserved = batches.reserve_with_trailer(items.iter().copied());
          reserved.unwrap().insert();
          batches.check().unwrap();
          for &(version, key, value, ttl) in &items {
            if let Some(value) = value {
              singles
                .insert_with_trailer(version, key, value, ttl)
                .unwrap();
            } else {
              singles.remove_with_trailer(version, key, ttl).unwrap();
            }
          }
          assert_eq!(rows!(versions => batches), rows!(versions => singles));
        }
      }

      #[test]
      fn a_batch_that_does_not_fit_leaves_nothing() {
        let map: Map<u64, [u8]> = Builder::new(8 << 10).with_zeroed(true).alloc().unwrap();
        for i in 0..20 {
          map.insert(1, i, value(i << 9)).unwrap();
        }
        let before = state!(map);
        let batch = |len: u64| (0..len).map(|i| (2, i, (i % 5 > 0).then(|| value(i << 10 | i))));
        let mut fits = 0;
        loop {
          match map.reserve(batch(fits + 1)) {
            Ok(reserved) => drop(reserved),
            Err(Error::Full { needs, left }) => {
              assert!(needs > left && left == map.remaining());
              assert_eq!(state!(map), before);
              break;
            }
            Err(error) => panic!("{error}"),
          }
          assert_eq!(state!(map), before);
          fits += 1;
        }
        assert!(fits > 50, "{fits}");
        map.reserve(batch(fits)).unwrap().insert();
        assert_eq!(map.len() as u64, 20 + fits);
        for (version, key, value) in batch(fits) {
          assert_eq!(map.at(version).get(key).map(|entry| entry.value()), value);
        }
        map.check().unwrap();
      }

      #[test]
      fn many_lookups_answer_what_each_of_them_answers() {
        let mut rng = Random(9);
        for entries in [0, 150, if cfg!(miri) { 210 } else { 1_000 }] {
          let map = Map::<u64, u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
          for i in 0..entries {
            let (version, key) = (1 + i % 3, i / 2);
            if i % 7 == 3 {
              map.remove_with_trailer(version, key, Ttl(2)).unwrap();
            } else {
              map
                .insert_with_trailer(version, key, i, Ttl(i % 4))
                .unwrap();
            }
          }
          for _ in 0..if cfg!(miri) { 3 } else { 200 } {
            let keys: [u64; 9] = array::from_fn(|_| rng.below(entries as usize / 2 + 3) as u64);
            macro_rules! check {
              ($view:expr) => {
                for (entry, key) in $view.get_many(keys).into_iter().zip(keys) {
                  let found = entry.map(|entry| row!(versions entry));
                  let wanted = $view.get(key).map(|entry| row!(versions entry));
                  assert_eq!(found, wanted, "{key} of {entries}");
                }
              };
            }
            let view = map.at(rng.below(5) as u64);
            check!(view);
            check!(view.valid_at(2));
            check!(view.all());
          }
        }
      }
    }
  };
}

unversioned!(sync_unversioned, crate::SkipMap);
unversioned!(unsync_unversioned, crate::unsync::SkipMap);
versioned!(sync_versioned, crate::versioned::SkipMap);
versioned!(unsync_versioned, crate::unsync::versioned::SkipMap);

/// Writers and batches of the concurrent maps can go to another thread, and the writers with a handle
/// of their own can outlive the borrow.
#[test]
fn writers_and_batches_go_to_other_threads() {
  fn can_go<T: Send>(_: &T) {}
  fn can_stay<T: Send + 'static>(_: &T) {}

  let map = crate::SkipMap::<str, u64>::new(4096).unwrap();
  can_go(&map.writer());
  can_stay(&map.writer_owned());
  can_go(&map.reserve([("a", Some(1))]).unwrap());
  let map = crate::versioned::SkipMap::<str, u64>::new(4096).unwrap();
  can_go(&map.writer());
  can_stay(&map.writer_owned());
  can_go(&map.reserve([(1, "a", Some(1))]).unwrap());
}
