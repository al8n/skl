//! Writers: memory of their own, and the place of their last insert.

use core::{
  cell::{Cell, RefCell},
  cmp::Ordering,
};
use std::{
  panic::{catch_unwind, AssertUnwindSafe},
  rc::Rc,
  vec::Vec,
};

use rarena_allocator::segment::AnySegment;

use crate::{
  error::Error,
  list::{
    Ascend, Borrowed, Descend, Existing, List, Local, Memory, Order, Owned, Put, PutError, Shared,
    Source, Trailer, Way, MAX_HEIGHT,
  },
  splitmix64,
};

use super::{
  arena, at, forget, list,
  model::{left, Model, Operation, Random},
  search::{some_strange_keys, FirstByte, Plain},
  write::Fuse,
  Moment,
};

/// A way in which every entry has this height.
pub(crate) struct AtHeight<W>(pub(crate) W, pub(crate) usize);

impl<'a, O: 'a, M: Memory + 'a, const VERSIONS: bool, T: Trailer + 'a, W> Way<'a, O, M, VERSIONS, T>
  for AtHeight<W>
where
  W: Way<'a, O, M, VERSIONS, T>,
{
  fn list(&self) -> &'a List<O, M, VERSIONS, T> {
    self.0.list()
  }

  fn height(&self) -> usize {
    self.1
  }

  fn put<K: Source, V: Source>(
    &mut self,
    height: usize,
    version: u64,
    key: K,
    payload: (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'a, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    self.0.put(height, version, key, payload, existing)
  }
}

/// Goes through many keys: up for a while, down, around one place, and anywhere.
struct Course {
  /// In the order of their bytes. Many of them differ only at the end.
  keys: Vec<Vec<u8>>,
  at: usize,
  /// How many steps it goes in the same manner.
  turn: usize,
}

impl Course {
  fn new(steps: usize) -> Self {
    let ends = if cfg!(miri) { 90 } else { 15 };
    let mut keys = some_strange_keys();
    for mut key in some_strange_keys() {
      key.push(0);
      for end in (0..=255_u8).step_by(ends) {
        *key.last_mut().unwrap() = end;
        keys.push(key.clone());
      }
    }
    keys.sort();
    keys.dedup();
    Self {
      keys,
      at: 0,
      turn: steps / 12 + 1,
    }
  }

  fn operation(&mut self, random: &Random, step: usize, versions: bool) -> Operation {
    let all = self.keys.len();
    self.at = match step / self.turn % 4 {
      0 => self.at + random.below(3),
      1 => self.at + all - random.below(3),
      2 => self.at + all + 4 - random.below(9),
      _ => random.below(all),
    } % all;
    let mut operation = Operation::random(random, &self.keys[self.at..=self.at], versions);
    if random.one_in(60) {
      operation.height = MAX_HEIGHT;
    }
    operation
  }
}

/// Two writers and the list itself take turns. So the place that a writer remembers is often out of
/// date, and the list has become higher meanwhile.
fn in_turns<O: Order + Clone, M: Memory, const VERSIONS: bool>(order: O, seed: u64) {
  let steps = if cfg!(miri) { 96 } else { 3_000 };
  let list: List<O, M, VERSIONS> = list(4 << 20, order);
  let mut borrowed = Borrowed::new(&list).with_chunks(4096);
  let mut owned = Owned::new(list.clone()).with_chunks(100);
  let mut model = Model::default();
  let random = Random::new(seed);
  let mut course = Course::new(steps);
  for step in 0..steps {
    let operation = course.operation(&random, step, VERSIONS);
    let answer = match random.below(8) {
      0 => operation.run(&list, &mut list.arena()),
      1 | 2 => operation.run_through(owned.way()),
      _ => operation.run_through(borrowed.way()),
    };
    assert_eq!(answer, model.run(&operation), "step {step}: {operation:?}");
    if step % 20 == 0 {
      model.check(&list);
    }
  }
  model.check(&list);
}

#[test]
fn writers_do_what_the_list_does() {
  in_turns::<_, Shared, false>(Ascend, 1);
  in_turns::<_, Shared, true>(Ascend, 2);
  in_turns::<_, Local, true>(Descend, 3);
  in_turns::<_, Local, false>(Descend, 4);
  in_turns::<_, Shared, true>(Plain, 5);
  in_turns::<_, Local, false>(FirstByte, 6);
}

/// Another writer comes in the middle of an insert, near the same place. So what a writer remembers
/// can be wrong already when it is written down.
fn interrupted<O, M, const VERSIONS: bool>(order: O, seed: u64) -> usize
where
  O: Order + Clone + 'static,
  M: Memory + 'static,
{
  let rounds = if cfg!(miri) { 4 } else { 60 };
  let steps = 24;
  let random = Random::new(seed);
  let mut met = 0;
  for _ in 0..rounds {
    let list: List<O, M, VERSIONS> = list(1 << 18, order.clone());
    let mut writer = Borrowed::new(&list).with_chunks(2000);
    let other = Rc::new(RefCell::new(Owned::new(list.clone()).with_chunks(1000)));
    let mut model = Model::default();
    let mut course = Course::new(steps);
    course.at = random.below(course.keys.len());
    for step in 0..steps {
      let operation = course.operation(&random, step, VERSIONS);
      let place = course.at;
      let inner = course.operation(&random, step, VERSIONS);
      // Whoever wants to fool the writer stands next to its last entry.
      course.at = place;

      let moments = [
        Moment::Placed,
        Moment::Linked,
        Moment::Below(1),
        Moment::Below(2),
      ];
      let moment = moments[random.below(moments.len())];
      let answers = Rc::new(Cell::new(None));
      let (then, writes, answered) = (inner.clone(), other.clone(), answers.clone());
      at(moment, move || {
        answered.set(Some(then.run_through(writes.borrow_mut().way())));
      });
      let answer = operation.run_through(writer.way());
      // It has not come to that moment if there was such an entry, or if it is not that high.
      forget();

      // What came before the entry was linked was before it, and what came later was behind it.
      let meanwhile = answers.take();
      met += usize::from(meanwhile.is_some());
      let mut done = Vec::from([(&operation, answer)]);
      if let Some(answer) = meanwhile {
        let first = moment == Moment::Placed;
        done.insert(usize::from(!first), (&inner, answer));
      }
      for (operation, answer) in done {
        assert_eq!(answer, model.run(operation), "{operation:?}");
      }
      model.check(&list);
    }
  }
  met
}

#[test]
fn a_writer_can_be_interrupted_anywhere() {
  let mut met = 0;
  met += interrupted::<_, Shared, false>(Ascend, 1);
  met += interrupted::<_, Shared, true>(Ascend, 2);
  met += interrupted::<_, Local, true>(Descend, 3);
  met += interrupted::<_, Local, false>(Plain, 4);
  met += interrupted::<_, Shared, true>(FirstByte, 5);
  assert!(met > 100, "{met}");
}

/// Puts a key and a value in through a writer, where there is nothing yet.
fn new<'a, O: Order + 'a, M: Memory + 'a, const VERSIONS: bool>(
  mut way: impl Way<'a, O, M, VERSIONS, ()>,
  height: usize,
  key: &[u8],
  value: &[u8],
) {
  let put = way.put(height, 0, key, ((), Some(value)), Existing::Replace);
  assert!(matches!(put, Ok(Put::New(_))));
}

/// An order panics at every comparison that a writer makes, near its last entry, while others get in
/// its way. It forgets that place and goes on.
#[test]
fn an_order_that_panics_leaves_a_writer() {
  let fuse = Fuse(Rc::new(Cell::new(usize::MAX)));
  let mut panics = 0;
  for comparisons in 0.. {
    fuse.0.set(usize::MAX);
    let list: List<_, Local, false> = list(1 << 14, fuse.clone());
    let mut writer = Borrowed::new(&list).with_chunks(1024);
    for i in 0..10_u8 {
      new(writer.way(), 1 + i as usize % 4, &[10 * i], &[i]);
    }
    let (same, burning) = (list.clone(), fuse.clone());
    at(Moment::Placed, move || {
      let left = burning.0.replace(usize::MAX);
      new(&same, 4, &[93], b"between");
      new(&same, 4, &[97], b"between");
      burning.0.set(left);
    });

    fuse.0.set(comparisons);
    let insert = || new(writer.way(), 4, &[95], b"new");
    let done = catch_unwind(AssertUnwindSafe(insert)).is_ok();
    forget();
    fuse.0.set(usize::MAX);
    list.check().unwrap();

    // The entry can be there, and the writer still works.
    for (key, height) in [(95, MAX_HEIGHT), (96, 3), (5, 2), (94, 1)] {
      let mut way = writer.way();
      let put = way.put(
        height,
        0,
        &[key][..],
        ((), Some(&b"more"[..])),
        Existing::Replace,
      );
      assert!(put.is_ok());
      list.check().unwrap();
    }
    if done {
      assert_eq!(list.len(), 16);
      break;
    }
    panics += 1;
  }
  assert!(panics > 3, "{panics}");
}

/// Orders bytes, and counts how often it was asked.
#[derive(Debug, Clone, Default)]
struct Counted(Rc<Cell<usize>>);

byte_order!(Counted);

impl keyway::Comparator<&[u8]> for Counted {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.0.set(self.0.get() + 1);
    a.cmp(b)
  }
}

/// Returns how many comparisons an insert of these keys takes, through a writer and through the list
/// itself. The heights are the same.
fn comparisons(keys: impl Iterator<Item = u64> + Clone) -> (f64, f64) {
  let all = keys.clone().count();
  let [by_writer, by_list] = [true, false].map(|writes| {
    let order = Counted::default();
    let list: List<_, Local, false> = list((all * 96 + 4096) as u32, order.clone());
    let mut writer = Borrowed::new(&list);
    for key in keys.clone() {
      let height = (splitmix64(key ^ 5).trailing_zeros() as usize + 1).min(MAX_HEIGHT);
      let key = key.to_be_bytes();
      if writes {
        new(writer.way(), height, &key, &key);
      } else {
        new(&list, height, &key, &key);
      }
    }
    let taken = order.0.get();
    list.check().unwrap();
    taken as f64 / all as f64
  });
  (by_writer, by_list)
}

/// This order does not show in the links, so each node that a search comes to is a comparison.
#[test]
fn a_writer_hardly_searches_when_keys_come_in_order() {
  let entries = if cfg!(miri) { 300 } else { 20_000 };
  let (writer, list) = comparisons(0..entries);
  assert!(
    writer < 1.5 && list > 5.0 * writer,
    "up: {writer} instead of {list}"
  );
  let (writer, list) = comparisons((0..entries).rev());
  assert!(list > 1.5 * writer, "down: {writer} instead of {list}");
  if !cfg!(miri) {
    let (writer, list) = comparisons((0..entries).map(splitmix64));
    assert!(writer < 1.03 * list, "anywhere: {writer} instead of {list}");
  }
}

/// Keys in no order make a finger rest. It has to notice when they come in order again.
#[test]
fn a_writer_notices_that_keys_come_in_order_again() {
  let order = Counted::default();
  let list: List<_, Local, false> = list(1 << 20, order.clone());
  let mut writer = Borrowed::new(&list);
  let mut insert = |key: u64| {
    let height = (splitmix64(key ^ 5).trailing_zeros() as usize + 1).min(MAX_HEIGHT);
    new(writer.way(), height, &key.to_be_bytes(), b"value");
  };
  let entries = if cfg!(miri) { 300 } else { 1_000 };
  (0..entries).for_each(|i| insert(splitmix64(i) >> 1));
  order.0.set(0);
  (0..entries).for_each(|i| insert((1 << 63) + i));
  let taken = order.0.get() as f64 / entries as f64;
  assert!(taken < 3.0, "{taken} comparisons for each entry");
}

/// A writer has known the list when it was small, and then others have made it large. Its next entry
/// stands behind the last one, and that behind all others. But it is high, and on the levels that the
/// writer does not know, the way from the head would be as long as the list.
#[test]
fn a_writer_that_knows_a_lower_list_searches_from_the_head() {
  let entries = if cfg!(miri) { 400 } else { 4_000_u64 };
  let order = Counted::default();
  let list: List<_, Local, false> = list(1 << 20, order.clone());
  let mut writer = Borrowed::new(&list);
  let key = |i: u64| i.to_be_bytes();
  // Enough for the finger to see that they come in order.
  for (i, height) in (0..).zip([4, 1, 1, 1]) {
    new(writer.way(), height, &key(entries + i), b"first");
  }
  for i in 0..entries {
    let height = (splitmix64(i).trailing_zeros() as usize + 1).min(MAX_HEIGHT);
    new(&list, height, &key(i), b"other");
  }
  order.0.set(0);
  new(writer.way(), 5, &key(entries + 4), b"second");
  let taken = order.0.get();
  assert!(taken < 100, "{taken} comparisons");
  list.check().unwrap();
}

#[test]
fn a_writer_takes_chunks_and_gives_the_rest_back() {
  let list: List<_, Shared, false> = list(1 << 14, Ascend);
  let free = left(&list);
  let mut writer = Borrowed::new(&list).with_chunks(1000);
  assert_eq!(left(&list), free);
  new(writer.way(), 1, b"a", b"one");
  assert_eq!(left(&list), free - 1000);

  // One that is larger than a chunk comes from the arena, and the chunk is still there.
  new(writer.way(), 1, b"b", &[7; 2000]);
  let after = left(&list);
  assert!((free - 3032..free - 3000).contains(&after), "{after}");
  new(writer.way(), 1, b"c", b"three");
  assert_eq!(left(&list), after);

  // Now others have memory behind the chunk, so its rest cannot go back.
  drop(writer);
  assert_eq!(left(&list), after);
  let mut writer = Owned::new(list.clone()).with_chunks(1000);
  new(writer.way(), 1, b"d", b"four");
  assert_eq!(left(&list), after - 1000);
  drop(writer);
  assert!(left(&list) > after - 50);

  // Without a chunk nothing is left over.
  let after = left(&list);
  let mut writer = Borrowed::new(&list).with_chunks(0);
  new(writer.way(), 1, b"e", b"five");
  let size = after - left(&list);
  assert!(size < 50);
  drop(writer);
  assert_eq!(left(&list), after - size);
  assert_eq!(list.len(), 5);
  list.check().unwrap();
}

/// A writer and the list fill an arena to its last bytes. Whoever finds no memory changes nothing.
#[test]
fn a_full_arena_keeps_what_writers_have_inserted() {
  let list: List<_, Shared, false> = list(6_000, Ascend);
  let mut writer = Borrowed::new(&list).with_chunks(700);
  let mut model = Model::default();
  let random = Random::new(4);
  let keys: Vec<Vec<u8>> = (0..250_u8).map(|i| [i; 9].to_vec()).collect();
  let mut full = [0; 2];
  while full[0] < 20 || full[1] < 20 {
    let operation = Operation::random(&random, &keys, false);
    let (key, value) = (operation.key.as_slice(), operation.value.as_deref());
    let (height, existing) = (operation.height, operation.existing);
    let through = random.below(2);
    let put = if through == 0 {
      list.put(height, 0, key, ((), value), existing)
    } else {
      writer.way().put(height, 0, key, ((), value), existing)
    };
    if put.is_ok() {
      model.run(&operation);
    } else {
      full[through] += 1;
    }
    model.check(&list);
  }
  assert!(left(&list) < 100);
}

/// Returns the most bytes that an operation can take out of a room, as [`Borrowed::with_room`] says.
fn room(operation: &Operation, model: &Model) -> u64 {
  let given = |bytes: usize, later| if later { bytes + 3 } else { bytes };
  let key = given(operation.key.len(), operation.later.0);
  let value = operation.value.as_ref();
  let value = value.map_or(0, |value| given(value.len(), operation.later.1));
  let place = (operation.key.clone(), operation.version);
  let size = if operation.later.0 || !model.0.contains_key(&place) {
    List::<Ascend, Local, true>::entry_size(operation.height, key, value).unwrap()
  } else {
    value as u32
  };
  u64::from(size).next_multiple_of(8)
}

/// Entries and values fill a room of their sizes, and never need a byte more. A byte less, and there
/// is no room.
#[test]
fn a_room_is_as_large_as_it_has_to_be() {
  let rounds = if cfg!(miri) { 4 } else { 300 };
  let random = Random::new(8);
  let keys: Vec<Vec<u8>> = (0..20_u8).map(|i| (0..=i).collect::<Vec<u8>>()).collect();
  let (mut fits, mut full) = (0, 0);
  for round in 0..rounds {
    let list: List<_, Local, true> = list(1 << 13, Ascend);
    let mut model = Model::default();
    for _ in 0..random.below(5) {
      let operation = Operation::random(&random, &keys, true);
      operation.run(&list, &mut list.arena());
      model.run(&operation);
    }
    let operations: Vec<Operation> = (0..random.below(20))
      .map(|_| Operation::random(&random, &keys, true))
      .collect();
    let mut later = model.clone();
    let mut needs = 0;
    for operation in &operations {
      needs += room(operation, &later);
      later.run(operation);
    }

    // The arena ends about where the room does.
    let spare = if needs == 0 { 2 } else { random.below(12) };
    let taken = left(&list) + 2 - (needs as usize + spare);
    let mut bytes = list.arena().alloc_uninit(taken as u32).unwrap();
    bytes.fill_zero(taken).unwrap();
    bytes.commit();
    let free = left(&list);
    let aligned = list.arena().allocated().next_multiple_of(8) as u64;
    let writer = Borrowed::with_room(&list, needs);
    let Ok(mut writer) = writer else {
      assert!(aligned + needs > list.arena().capacity() as u64);
      let Err(Error::Full { needs, left: had }) = writer.map(|_| ()) else {
        panic!("another error");
      };
      assert!(needs > had && had == free);
      assert_eq!(left(&list), free);
      model.check(&list);
      full += 1;
      continue;
    };
    assert!(needs == 0 || aligned + needs <= list.arena().capacity() as u64);
    let free = left(&list);
    for operation in &operations {
      let answer = operation.run_through(writer.way());
      assert_eq!(answer, model.run(operation), "round {round}: {operation:?}");
    }
    assert_eq!(left(&list), free, "round {round}");
    model.check(&list);
    fits += 1;
  }
  assert!(cfg!(miri) || (fits > 50 && full > 20), "{fits}, {full}");
}

/// The size of a room has no end, and the sum of a batch stops at the largest number.
#[test]
fn a_room_that_no_arena_has() {
  let list: List<_, Local, false> = list(1 << 12, Ascend);
  let free = left(&list);
  for size in [free as u64 + 1, u64::from(u32::MAX), 1 << 32, u64::MAX] {
    let full = Borrowed::with_room(&list, size).map(|_| ());
    assert!(matches!(full, Err(Error::Full { left, .. }) if left == free));
  }
  assert_eq!(left(&list), free);
}

/// The heights of a list are the same for the same seed and the same calls.
#[test]
fn heights_follow_from_the_seed_and_the_calls() {
  let heights = |seed| -> Vec<usize> {
    let list: List<_, Local, false> = List::new_in(arena::<Local>(1 << 14), Ascend, seed).unwrap();
    let mut writer = Borrowed::new(&list).with_chunks(512);
    let mut heights = Vec::new();
    for i in 0..60_u8 {
      let height = writer.way().height();
      // Nobody has taken anything, so it is still the same.
      assert_eq!(writer.way().height(), height);
      new(writer.way(), height, &[i], &[i]);
      heights.push(height);
    }
    heights.extend((0..60).map(|i| list.heights().at(i)));
    heights
  };
  assert_eq!(heights(1), heights(1));
  assert_ne!(heights(1), heights(2));
}

/// Every height is half as often as the one below it, to within a hundredth, wherever an entry gets
/// its memory. The bytes that an arena has given away stand still while a writer fills its chunk and
/// while a batch is measured, so they alone would give thousands of entries the same height.
#[cfg(not(miri))]
#[test]
fn a_million_heights_halve() {
  const ENTRIES: usize = 100_000;
  const LISTS: usize = 5;
  let check = |counts: [usize; MAX_HEIGHT + 1], from: &str| {
    let all = ENTRIES * LISTS;
    assert_eq!(counts.iter().sum::<usize>(), all);
    assert_eq!(counts[0], 0);
    for (height, count) in counts.iter().enumerate().take(4).skip(1) {
      let wanted = all >> height;
      let most = wanted / 100 * height;
      assert!(count.abs_diff(wanted) <= most, "{from}: {counts:?}");
    }
  };

  for bytes in [0, 300, 65_536] {
    let mut counts = [0; MAX_HEIGHT + 1];
    for seed in 1..=LISTS as u64 {
      let arena = arena::<Local>(16 << 20);
      let list: List<_, Local, false> = List::new_in(arena, Ascend, splitmix64(seed)).unwrap();
      let mut writer = Borrowed::new(&list).with_chunks(bytes);
      for i in 0..ENTRIES as u64 {
        let height = writer.way().height();
        counts[height] += 1;
        new(writer.way(), height, &i.to_be_bytes(), &i.to_le_bytes());
      }
    }
    check(counts, &std::format!("chunks of {bytes}"));
  }

  let mut counts = [0; MAX_HEIGHT + 1];
  for seed in 1..=LISTS as u64 {
    let arena = arena::<Local>(16 << 20);
    let list: List<_, Local, false> = List::new_in(arena, Ascend, splitmix64(seed)).unwrap();
    for _ in 0..ENTRIES / 100 {
      let heights = list.heights();
      for index in 0..100 {
        counts[heights.at(index)] += 1;
      }
      // The next batch begins behind this one.
      let mut bytes = list.arena().alloc_uninit(6_000).unwrap();
      bytes.fill_zero(6_000).unwrap();
      bytes.commit();
    }
  }
  check(counts, "batches");
}

/// A key that is written by a function, and is then found to be there, gives its memory back to the
/// chunk.
#[test]
fn a_writer_does_not_lose_what_it_did_not_need() {
  let list: List<_, Shared, false> = list(1 << 13, Ascend);
  let mut writer = Borrowed::new(&list).with_chunks(1024);
  new(writer.way(), 2, b"there", b"value");
  let height = writer.way().height();
  for _ in 0..3 {
    let key = super::model::Given::Later(b"there");
    assert!(key.size() > 5);
    let mut way = writer.way();
    let put = way.put(4, 0, key, ((), Some(&b"other"[..])), Existing::Keep);
    assert!(matches!(put, Ok(Put::Kept(entry, _)) if entry.value() == Some(&b"value"[..])));
    // The height follows from the place in the chunk, and that is the same.
    assert_eq!(writer.way().height(), height);
  }
  let scratch = writer.scratch::<<Shared as Memory>::Arena>(900).unwrap();
  drop(scratch);
  assert_eq!(writer.way().height(), height);
}
