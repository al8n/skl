//! Walks in both directions, between edges of every kind.

use core::{cell::Cell, cmp::Ordering, iter, ops::Bound};
use std::{
  boxed::Box,
  panic::{catch_unwind, resume_unwind, AssertUnwindSafe},
  vec::Vec,
};

use keyway::Equivalentor;

use crate::{
  list::{
    order::{Grouped, Policy},
    Ascend, Code, Descend, Edge, Entry, Existing, Key, List, Local, Memory, Order, Probe, Shared,
    Trailer, Walk,
  },
  splitmix64,
};

use super::{
  arena, at,
  build::{build, height, sort, Row},
  list,
  model::Random,
  search::{some_strange_keys, FirstByte, Lies, Plain},
  trailer::Until,
  Moment,
};

fn row<O, M: Memory, const VERSIONS: bool>(entry: Entry<'_, O, M, VERSIONS>) -> Row {
  Row {
    key: entry.key().to_vec(),
    version: entry.version(),
    value: entry.value().map(<[u8]>::to_vec),
  }
}

fn probe<'k, O>(bound: Bound<&'k [u8]>, order: &'k O) -> Bound<Key<'k, O>> {
  bound.map(|key| Key::new(key, order))
}

/// What a walk has to find in rows that are in order.
fn expected<O: Order>(
  order: &O,
  rows: &[Row],
  version: u64,
  (start, end): (Bound<&[u8]>, Bound<&[u8]>),
  all: bool,
) -> Vec<Row> {
  let behind_start = |key: &[u8]| match start {
    Bound::Included(start) => order.compare(key, start).is_ge(),
    Bound::Excluded(start) => order.compare(key, start).is_gt(),
    Bound::Unbounded => true,
  };
  let before_end = |key: &[u8]| match end {
    Bound::Included(end) => order.compare(key, end).is_le(),
    Bound::Excluded(end) => order.compare(key, end).is_lt(),
    Bound::Unbounded => true,
  };
  let mut last: Option<&[u8]> = None;
  let mut found = Vec::new();
  for row in rows {
    if row.version > version || !behind_start(&row.key) || !before_end(&row.key) {
      continue;
    }
    let newest = last != Some(row.key.as_slice());
    last = Some(&row.key);
    if all || newest && row.value.is_some() {
      found.push(row.clone());
    }
  }
  found
}

fn check_walk<O: Order, M: Memory, const VERSIONS: bool, const ALL: bool>(
  list: &List<O, M, VERSIONS>,
  rows: &[Row],
  version: u64,
  range: (Bound<&[u8]>, Bound<&[u8]>),
  seek: &[u8],
  random: &Random,
) {
  let order = list.order();
  let (start, end) = (
    Edge::start(probe(range.0, order)),
    Edge::end(probe(range.1, order)),
  );
  let (start, end) = (start.as_ref(), end.as_ref());
  let wanted = expected(order, rows, version, range, ALL);
  let new = Walk::<_, _, VERSIONS, ALL>::new(list, version);

  let ended = |mut walk: Walk<'_, _, _, VERSIONS, ALL>| {
    for _ in 0..2 {
      assert!(walk.next(start, end).is_none());
      assert!(walk.next_back(start, end).is_none());
    }
  };
  let forwards = |mut walk: Walk<'_, _, _, VERSIONS, ALL>| {
    let mut found = Vec::new();
    while let Some(entry) = walk.next(start, end) {
      found.push(row(entry));
      assert_eq!(walk.front().map(|entry| entry.key()), Some(entry.key()));
    }
    ended(walk);
    found
  };
  let backwards = |mut walk: Walk<'_, _, _, VERSIONS, ALL>| {
    let mut found = Vec::new();
    while let Some(entry) = walk.next_back(start, end) {
      found.push(row(entry));
      assert_eq!(walk.back().map(|entry| entry.key()), Some(entry.key()));
    }
    ended(walk);
    found.reverse();
    found
  };
  assert_eq!(forwards(new), wanted);
  assert_eq!(backwards(new), wanted);

  // From both ends, in any order.
  let mut walk = new;
  let (mut found, mut from_back) = (Vec::new(), Vec::new());
  loop {
    let (entry, to) = if random.one_in(2) {
      (walk.next(start, end), &mut found)
    } else {
      (walk.next_back(start, end), &mut from_back)
    };
    let Some(entry) = entry else {
      break;
    };
    to.push(row(entry));
  }
  ended(walk);
  found.extend(from_back.into_iter().rev());
  assert_eq!(found, wanted);

  // A walk that is somewhere begins again with a seek.
  for bound in [Bound::Included(seek), Bound::Excluded(seek)] {
    let mut walk = new;
    walk.next(start, end);
    walk.next_back(start, end);
    let before = |row: &Row| {
      let side = order.compare(&row.key, seek);
      side.is_lt() || side.is_eq() && matches!(bound, Bound::Excluded(_))
    };
    let index = wanted.iter().filter(|row| before(row)).count();
    let edge = Edge::start(probe(bound, order));
    let entry = walk.seek_forward(edge.as_ref(), start, end);
    assert_eq!(entry.map(row).as_ref(), wanted.get(index));
    match entry {
      Some(_) => {
        assert_eq!(forwards(walk), wanted[index + 1..]);
        assert_eq!(backwards(walk), wanted[index + 1..]);
      }
      None => ended(walk),
    }

    let before = |row: &Row| {
      let side = order.compare(&row.key, seek);
      side.is_lt() || side.is_eq() && matches!(bound, Bound::Included(_))
    };
    let count = wanted.iter().filter(|row| before(row)).count();
    let edge = Edge::end(probe(bound, order));
    let entry = walk.seek_backward(edge.as_ref(), start, end);
    assert_eq!(entry.map(row).as_ref(), wanted[..count].last());
    match entry {
      Some(_) => {
        assert_eq!(forwards(walk), wanted[count..]);
        assert_eq!(backwards(walk), wanted[count..]);
      }
      None => ended(walk),
    }
  }
  let mut walk = new;
  let nothing: Option<&Edge<Key<'_, O>>> = None;
  assert_eq!(
    walk.seek_forward(nothing, start, end).map(row).as_ref(),
    wanted.first()
  );
  assert_eq!(
    walk.seek_backward(nothing, start, end).map(row).as_ref(),
    wanted.last()
  );
}

fn walks<O: Order, M: Memory, const VERSIONS: bool>(order: O, seed: u64) {
  let keys = some_strange_keys();
  let mut rows = Vec::new();
  for (i, key) in keys.iter().enumerate() {
    // Not every key is there.
    let versions: &[u64] = match (VERSIONS, i % 4) {
      (_, 0) => &[],
      (false, _) => &[0],
      (true, 1) => &[2],
      (true, 2) => &[1, 4, 6],
      (true, _) => &[3, 5],
    };
    for &version in versions {
      let mut row = Row::new(key, version);
      if (i + version as usize) % 5 == 0 {
        row.value = None;
      }
      rows.push(row);
    }
  }
  sort(&order, &mut rows);
  let (list, _) = build::<O, M, VERSIONS>(order, &rows);
  list.check().unwrap();

  let random = Random::new(seed);
  let key = || keys[random.below(keys.len())].as_slice();
  let bound = || match random.below(5) {
    0 => Bound::Unbounded,
    1 | 2 => Bound::Included(key()),
    _ => Bound::Excluded(key()),
  };
  for _ in 0..if cfg!(miri) { 10 } else { 400 } {
    let range = (bound(), bound());
    let version = if VERSIONS { random.below(8) as u64 } else { 0 };
    check_walk::<_, _, VERSIONS, false>(&list, &rows, version, range, key(), &random);
    check_walk::<_, _, VERSIONS, true>(&list, &rows, version, range, key(), &random);
  }
}

#[test]
fn a_walk_finds_what_a_range_has() {
  walks::<_, Shared, false>(Ascend, 1);
  walks::<_, Shared, true>(Ascend, 2);
  walks::<_, Local, false>(Descend, 3);
  walks::<_, Local, true>(Descend, 4);
  walks::<_, Shared, true>(Plain, 5);
  walks::<_, Shared, true>(FirstByte, 6);
}

#[test]
fn an_entry_leads_to_its_neighbours() {
  let mut rows = Vec::new();
  for key in [&b"a"[..], b"b", b"c", b"d"] {
    for version in [1, 2, 3] {
      rows.push(Row::new(key, version));
    }
  }
  sort(&Ascend, &mut rows);
  let (list, _) = build::<_, Shared, true>(Ascend, &rows);
  let edge: Option<&Edge<Key<'_, Ascend>>> = None;
  let entry = list.get(&Key::new(b"b", &Ascend), 2).unwrap();
  let is = |entry: Option<Entry<'_, _, _, true>>, key: &[u8], version| {
    entry.is_some_and(|entry| (entry.key(), entry.version()) == (key, version))
  };
  let mut walk = Walk::<_, _, true, false>::behind(entry, 2, (), edge);
  assert!(is(walk.next(edge, edge), b"c", 2));
  let mut walk = Walk::<_, _, true, false>::before(entry, 2, (), edge);
  assert!(is(walk.next_back(edge, edge), b"a", 2));
  let mut walk = Walk::<_, _, true, true>::behind(entry, 2, (), edge);
  assert!(is(walk.next(edge, edge), b"b", 1));
  let mut walk = Walk::<_, _, true, true>::before(entry, 2, (), edge);
  assert!(is(walk.next_back(edge, edge), b"a", 1));
}

// Keys sharing 0, 3, 4 and 7 octets across column boundaries.
const KEYS: &[&[u8]] = &[
  b"000",
  b"aaa",
  b"aaab",
  b"aaab000",
  b"aaab000a",
  b"aaab000b",
  b"aaab111",
  b"aaac000",
  b"zzz",
];

fn check_from_entry<O: Order, M: Memory, const VERSIONS: bool, const ALL: bool>(order: O) {
  let mut rows = Vec::new();
  for (i, &key) in KEYS.iter().enumerate() {
    let versions: &[u64] = if VERSIONS { &[1, 3] } else { &[0] };
    for &version in versions {
      let mut row = Row::new(key, version);
      if (i + version as usize) % 5 == 0 {
        row.value = None;
      }
      rows.push(row);
    }
  }
  sort(&order, &mut rows);
  let (list, _) = build::<O, M, VERSIONS>(order, &rows);
  let version = if VERSIONS { 3 } else { 0 };
  let none: Option<&Edge<Key<'_, O>>> = None;

  let mut all_entries = Vec::new();
  let mut full = Walk::<_, _, VERSIONS, ALL>::new(&list, version);
  while let Some(entry) = full.next(none, none) {
    all_entries.push(entry);
  }
  let all_wanted = expected(
    list.order(),
    &rows,
    version,
    (Bound::Unbounded, Bound::Unbounded),
    ALL,
  );
  assert_eq!(all_entries.len(), all_wanted.len());

  for (pos, &entry) in all_entries.iter().enumerate() {
    let entry_row = row(entry);
    assert_eq!(entry_row, all_wanted[pos]);

    // Unbounded forwards and backwards from `entry`.
    let mut walk = Walk::<_, _, VERSIONS, ALL>::behind(entry, version, (), none);
    let mut got = Vec::new();
    while let Some(next) = walk.next(none, none) {
      got.push(row(next));
    }
    assert!(walk.next(none, none).is_none());
    assert_eq!(got, all_wanted[pos + 1..]);

    let mut walk = Walk::<_, _, VERSIONS, ALL>::before(entry, version, (), none);
    let mut got = Vec::new();
    while let Some(prev) = walk.next_back(none, none) {
      got.push(row(prev));
    }
    assert!(walk.next_back(none, none).is_none());
    got.reverse();
    assert_eq!(got, all_wanted[..pos]);

    for &edge_key in KEYS {
      let side = list.order().compare(entry.key(), edge_key);
      for bound in [Bound::Included(edge_key), Bound::Excluded(edge_key)] {
        let incl = matches!(bound, Bound::Included(_));
        if side.is_lt() || (incl && side.is_eq()) {
          let end = Edge::end(probe(bound, list.order()));
          let mut walk = Walk::<_, _, VERSIONS, ALL>::behind(entry, version, (), end.as_ref());
          let mut got = Vec::new();
          while let Some(next) = walk.next(none, end.as_ref()) {
            got.push(row(next));
          }
          assert!(walk.next(none, end.as_ref()).is_none());
          let wanted = expected(list.order(), &rows, version, (Bound::Unbounded, bound), ALL);
          let idx = wanted.iter().position(|r| r == &entry_row).unwrap();
          assert_eq!(got, wanted[idx + 1..]);
        }
        if side.is_gt() || (incl && side.is_eq()) {
          let start = Edge::start(probe(bound, list.order()));
          let mut walk = Walk::<_, _, VERSIONS, ALL>::before(entry, version, (), start.as_ref());
          let mut got = Vec::new();
          while let Some(prev) = walk.next_back(start.as_ref(), none) {
            got.push(row(prev));
          }
          assert!(walk.next_back(start.as_ref(), none).is_none());
          got.reverse();
          let wanted = expected(list.order(), &rows, version, (bound, Bound::Unbounded), ALL);
          let idx = wanted.iter().position(|r| r == &entry_row).unwrap();
          assert_eq!(got, wanted[..idx]);
        }
      }
    }
  }
}

#[test]
fn a_walk_from_an_entry_respects_its_far_edge_and_time() {
  check_from_entry::<_, Shared, false, false>(Ascend);
  check_from_entry::<_, Shared, false, true>(Ascend);
  check_from_entry::<_, Shared, true, false>(Ascend);
  check_from_entry::<_, Shared, true, true>(Ascend);
  check_from_entry::<_, Local, false, false>(Descend);
  check_from_entry::<_, Local, false, true>(Descend);
  check_from_entry::<_, Local, true, false>(Descend);
  check_from_entry::<_, Local, true, true>(Descend);
  check_from_entry::<_, Shared, true, false>(Plain);
  check_from_entry::<_, Shared, true, true>(Plain);
  check_from_entry::<_, Local, true, false>(FirstByte);
  check_from_entry::<_, Local, true, true>(FirstByte);

  // A walk started from an entry keeps its explicit observation time `now` (as in `valid_at`).
  let list: List<Ascend, Shared, false, Until> =
    List::new_in(arena::<Shared>(4096), Ascend, 0).unwrap();
  for (key, until) in [
    (&b"aaab000a"[..], 10_u64),
    (&b"aaab000b"[..], 5),
    (&b"aaab000c"[..], 10),
    (&b"aaab000d"[..], 10),
  ] {
    // SAFETY: This is the arena of the list.
    unsafe {
      list.insert_with_trailer(
        &mut list.arena(),
        1,
        0,
        key,
        (Until(until), Some(key)),
        Existing::Replace,
      )
    }
    .unwrap();
  }
  let none: Option<&Edge<Key<'_, Ascend>>> = None;
  let end = Edge::end(probe(Bound::Included(&b"aaab000c"[..]), &Ascend));
  let start = Edge::start(probe(Bound::Included(&b"aaab000a"[..]), &Ascend));
  let entry_a = list.get(&Key::new(b"aaab000a", &Ascend), 0).unwrap();
  let entry_c = list.get(&Key::new(b"aaab000c", &Ascend), 0).unwrap();

  // `Until::now()` is 4, so at `now = 6` entry `aaab000b` (until = 5) must be skipped.
  let mut fwd = Walk::<_, _, false, false, Until>::behind(entry_a, 0, 6, end.as_ref());
  let fwd_keys: Vec<&[u8]> = core::iter::from_fn(|| fwd.next(none, end.as_ref()))
    .map(|e| e.key())
    .collect();
  assert_eq!(fwd_keys, [b"aaab000c"]);

  let mut bwd = Walk::<_, _, false, false, Until>::before(entry_c, 0, 6, start.as_ref());
  let bwd_keys: Vec<&[u8]> = core::iter::from_fn(|| bwd.next_back(start.as_ref(), none))
    .map(|e| e.key())
    .collect();
  assert_eq!(bwd_keys, [b"aaab000a"]);
}

/// Counts how often it is compared.
struct Counted<'a, O>(Key<'a, O>, &'a Cell<usize>);

impl<O: Order> Probe for Counted<'_, O> {
  fn same(&self, key: &[u8]) -> bool {
    self.0.same(key)
  }

  fn code(&self) -> Code {
    self.0.code()
  }

  fn compare(&self, key: &[u8]) -> Ordering {
    self.1.set(self.1.get() + 1);
    self.0.compare(key)
  }
}

/// A walk compares a key only near the edges: neither the length of the range nor that of the map
/// matters, in both directions.
#[test]
fn a_walk_compares_only_at_its_ends() {
  let entries: usize = if cfg!(miri) { 200 } else { 6_000 };
  for common in [false, true] {
    for backward in [false, true] {
      let keys = (0..entries as u64).map(|i| {
        let group = if common { i / 1_000 + 1 } else { i + 1 };
        let parts = [splitmix64(group), splitmix64(group), splitmix64(!i)];
        parts.iter().flat_map(|part| part.to_be_bytes()).collect()
      });
      let mut rows: Vec<Row> = keys.map(|key: Vec<u8>| Row::new(&key, 0)).collect();
      sort(&Ascend, &mut rows);
      let (list, _) = build::<_, Shared, false>(Ascend, &rows);

      let (from, to) = (entries / 10, entries - entries / 10);
      let count = Cell::new(0);
      let probe = |i: usize| Bound::Included(Counted(Key::new(&rows[i].key, &Ascend), &count));
      let (start, end) = (Edge::start(probe(from)), Edge::end(probe(to)));
      let (start, end) = (start.as_ref(), end.as_ref());
      let mut walk = Walk::<_, _, false, false>::new(&list, 0);
      let mut found = 0;
      while if backward {
        walk.next_back(start, end)
      } else {
        walk.next(start, end)
      }
      .is_some()
      {
        found += 1;
      }
      assert_eq!(found, to - from + 1);
      let count = count.get();
      let limit = if common { 1_050 } else { 16 };
      assert!(
        count <= limit,
        "{count} comparisons, backward: {backward}, common: {common}"
      );
    }
  }
}

/// An entry that is linked, and to which the way back does not lead yet.
#[test]
fn a_walk_back_finds_an_entry_that_is_not_finished() {
  for (before, behind) in [(0, 2), (2, 0), (3, 3), (0, 0)] {
    let list: List<_, Shared, false> = list(1 << 13, Ascend);
    let put = |list: &List<Ascend, Shared, false>, key: &[u8], height| {
      let mut arena = list.arena();
      // SAFETY: This is the arena of the list.
      let put = unsafe { list.insert(&mut arena, height, 0, key, Some(key), Existing::Keep) };
      assert!(put.is_ok());
    };
    for i in 0..before {
      put(&list, &[10 + i], 1);
    }
    for i in 0..behind {
      put(&list, &[30 + i], 2);
    }
    let same = list.clone();
    at(Moment::Linked, move || {
      let edge: Option<&Edge<Key<'_, Ascend>>> = None;
      let mut walk = Walk::<_, _, false, false>::new(&same, 0);
      let mut keys = Vec::new();
      while let Some(entry) = walk.next_back(edge, edge) {
        keys.push(entry.key()[0]);
      }
      let mut wanted: Vec<u8> = (10..10 + before)
        .chain([20])
        .chain(30..30 + behind)
        .collect();
      wanted.reverse();
      assert_eq!(keys, wanted);

      // From the front as far as this entry, and then from the back.
      walk.reset();
      while walk.next(edge, edge).unwrap().key() != [20] {}
      let mut rest = 0;
      while walk.next_back(edge, edge).is_some() {
        rest += 1;
      }
      assert_eq!(rest, behind);
    });
    put(&list, &[20], 1);
    list.check().unwrap();
  }
}

/// A newer version comes before the entry of its key that a walk has had from the back.
#[test]
fn no_key_comes_twice() {
  for from_back in [1, 2] {
    let list: List<_, Shared, true> = list(1 << 13, Ascend);
    let put = |key: &[u8], version| {
      // SAFETY: This is the arena of the list.
      let put = unsafe {
        list.insert(
          &mut list.arena(),
          1,
          version,
          key,
          Some(key),
          Existing::Keep,
        )
      };
      assert!(put.is_ok());
    };
    for key in [b"a", b"b", b"c"] {
      put(key, 3);
    }
    let edge: Option<&Edge<Key<'_, Ascend>>> = None;
    let mut walk = Walk::<_, _, true, false>::new(&list, 9);
    let mut back = Vec::new();
    for _ in 0..from_back {
      back.push(walk.next_back(edge, edge).unwrap().key());
    }
    for key in [b"a", b"b", b"c"] {
      put(key, 5);
    }
    let mut keys = Vec::new();
    while let Some(entry) = walk.next(edge, edge) {
      keys.push(entry.key());
    }
    keys.extend(back.into_iter().rev());
    assert_eq!(keys, [b"a", b"b", b"c"]);

    // The same from the other side.
    let mut walk = Walk::<_, _, true, false>::new(&list, 9);
    let mut keys = Vec::new();
    for _ in 0..from_back {
      keys.push(walk.next(edge, edge).unwrap().key());
    }
    for key in [b"a", b"b", b"c"] {
      put(key, 7);
    }
    let mut back = Vec::new();
    while let Some(entry) = walk.next_back(edge, edge) {
      back.push(entry.key());
    }
    keys.extend(back.into_iter().rev());
    assert_eq!(keys, [b"a", b"b", b"c"]);
  }
}

#[test]
fn no_order_leads_a_walk_out_of_the_list() {
  let rows: Vec<Row> = (0..40_u64)
    .map(|i| Row::new(&splitmix64(i).to_le_bytes()[..i as usize % 8], i))
    .collect();
  let (list, _) = build::<_, Local, true>(Lies::default(), &rows);
  let random = Random::new(3);
  for _ in 0..if cfg!(miri) { 20 } else { 2_000 } {
    let probe = || Key::new(&rows[random.below(rows.len())].key, list.order());
    let (start, end) = (
      Edge::start(Bound::Included(probe())),
      Edge::end(Bound::Excluded(probe())),
    );
    let (start, end) = (start.as_ref(), end.as_ref());
    let mut walk = Walk::<_, _, true, false>::new(&list, 30);
    walk.seek_forward(end, start, end);
    walk.seek_backward(start, start, end);
    // It need not end between two edges that move, but each step does.
    for _ in 0..50 {
      if random.one_in(2) {
        walk.next(start, end);
      } else {
        walk.next_back(start, end);
      }
    }
  }
}

std::thread_local! {
  /// How many more questions get an answer. The next one panics.
  static ANSWERS: Cell<usize> = const { Cell::new(usize::MAX) };
}

fn answer() {
  match ANSWERS.get() {
    // A panic that prints nothing, for there are many of them.
    0 => resume_unwind(Box::new("on purpose")),
    left => ANSWERS.set(left - 1),
  }
}

/// An equivalence and a trailer that panic when it is time.
#[derive(Clone, Copy)]
struct Burning;

impl Equivalentor<&[u8]> for Burning {
  fn equivalent(&self, key: &[u8], query: &[u8]) -> bool {
    answer();
    key.iter().take(4).eq(query.iter().take(4))
  }
}

impl Trailer for Burning {
  const SIZE: usize = 0;
  type Now = ();

  fn now() {}

  fn is_valid(&self, (): ()) -> bool {
    answer();
    true
  }

  fn encode(&self, _: &mut [u8]) {}

  fn decode(_: &[u8]) -> Self {
    Self
  }
}

fn burning<O: Policy, const V: bool, T: Trailer>(order: O, trailer: T) -> List<O, Local, V, T> {
  let list: List<O, Local, V, T> = List::new_in(arena::<Local>(1 << 13), order, 0).unwrap();
  for (i, &key) in KEYS.iter().enumerate() {
    for version in 0..=u64::from(V) {
      let payload = (trailer, Some(key));
      let put = list.put(height(i), version, key, payload, Existing::Keep);
      assert!(put.is_ok());
    }
  }
  list
}

fn some_bounds() -> impl Iterator<Item = Bound<&'static [u8]>> {
  let keys = KEYS.iter().step_by(if cfg!(miri) { 3 } else { 1 });
  let bounds = keys.flat_map(|&key| [Bound::Included(key), Bound::Excluded(key)]);
  bounds.chain([Bound::Unbounded])
}

/// Takes a step again and again, and each time one question later panics, until none does. Returns
/// the key that the step has found.
///
/// A walk whose step has panicked is where it was: used again, it gives every entry that it owed.
/// `on` goes on from there.
fn interrupt<'a, O: Policy, const V: bool, T: Trailer>(
  walk: &mut Walk<'a, O, Local, V, false, T>,
  step: impl Fn(&mut Walk<'a, O, Local, V, false, T>) -> Option<Vec<u8>>,
  on: impl Fn(&mut Walk<'a, O, Local, V, false, T>) -> Option<Vec<u8>>,
) -> Option<Vec<u8>> {
  let rest = |mut walk: Walk<'a, O, Local, V, false, T>| -> Vec<Vec<u8>> {
    iter::from_fn(|| on(&mut walk)).collect()
  };
  let owed = rest(*walk);
  let mut answers = 0;
  loop {
    let mut same = *walk;
    ANSWERS.set(answers);
    let found = catch_unwind(AssertUnwindSafe(|| step(&mut same)));
    ANSWERS.set(usize::MAX);
    if let Ok(found) = found {
      *walk = same;
      return found;
    }
    assert_eq!(rest(same), owed, "after {answers} answers");
    answers += 1;
  }
}

/// What a walk knows about an edge belongs to the entry that came last. If it knew it for the next
/// one before all questions are answered, it would end too early after a panic.
fn steps_can_panic<O: Policy, const V: bool, T: Trailer>(order: O, trailer: T, backward: bool) {
  let list = burning::<O, V, T>(order, trailer);
  for start in some_bounds() {
    for end in some_bounds() {
      let start = Edge::start(probe(start, list.order()));
      let end = Edge::end(probe(end, list.order()));
      let step = |walk: &mut Walk<'_, O, Local, V, false, T>| {
        let found = if backward {
          walk.next_back(start.as_ref(), end.as_ref())
        } else {
          walk.next(start.as_ref(), end.as_ref())
        };
        found.map(|entry| entry.key().to_vec())
      };
      let mut walk = Walk::new(&list, 0);
      while interrupt(&mut walk, step, step).is_some() {}
    }
  }
}

#[test]
fn an_order_can_panic_on_the_way_forward() {
  steps_can_panic::<_, false, _>(Grouped(Ascend, Burning), (), false);
  steps_can_panic::<_, true, _>(Grouped(Descend, Burning), (), false);
}

#[test]
fn an_order_can_panic_on_the_way_back() {
  steps_can_panic::<_, false, _>(Grouped(Ascend, Burning), (), true);
  steps_can_panic::<_, true, _>(Grouped(Descend, Burning), (), true);
}

#[test]
fn a_trailer_can_panic_on_the_way_forward() {
  steps_can_panic::<_, false, _>(Ascend, Burning, false);
  steps_can_panic::<_, true, _>(Descend, Burning, false);
}

#[test]
fn a_trailer_can_panic_on_the_way_back() {
  steps_can_panic::<_, false, _>(Ascend, Burning, true);
  steps_can_panic::<_, true, _>(Descend, Burning, true);
}

/// A seek leaves the place where the walk is when it has found another one, and not before.
#[test]
fn a_seek_can_panic() {
  let list = burning::<_, true, _>(Grouped(Ascend, Burning), Burning);
  let none: Option<&Edge<Key<'_, Ascend>>> = None;
  for bound in some_bounds() {
    for backward in [false, true] {
      let mut walk = Walk::<_, _, true, false, Burning>::new(&list, 0);
      walk.next(none, none);
      walk.next_back(none, none);
      interrupt(
        &mut walk,
        |walk| {
          let found = if backward {
            let edge = Edge::end(probe(bound, list.order()));
            walk.seek_backward(edge.as_ref(), none, none)
          } else {
            let edge = Edge::start(probe(bound, list.order()));
            walk.seek_forward(edge.as_ref(), none, none)
          };
          found.map(|entry| entry.key().to_vec())
        },
        |walk| walk.next(none, none).map(|entry| entry.key().to_vec()),
      );
    }
  }
}
