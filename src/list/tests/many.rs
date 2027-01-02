//! Several lookups at a time: each answer is the one that a single lookup gives.

use core::array;
use std::{collections::BTreeSet, vec::Vec};

use crate::{
  list::{
    many::CAN_FETCH, Ascend, Descend, Entry, Existing, Key, List, Local, Memory, Order, Shared,
  },
  splitmix64,
};

use super::{
  build::{build, sort, Row},
  list,
  model::Random,
  search::{some_strange_keys, FirstByte, Lies, Plain},
};

fn parts<O, M: Memory, const VERSIONS: bool>(
  entry: Entry<'_, O, M, VERSIONS>,
) -> (Vec<u8>, u64, Option<Vec<u8>>) {
  let value = entry.value().map(<[u8]>::to_vec);
  (entry.key().to_vec(), entry.version(), value)
}

/// Looks for `N` of these keys, and for nothing in some places.
fn check_many<O: Order, M: Memory, const VERSIONS: bool, const N: usize>(
  list: &List<O, M, VERSIONS>,
  keys: &[Vec<u8>],
  random: &Random,
) {
  let keys: [Option<&[u8]>; N] = array::from_fn(|_| {
    let key = &keys[random.below(keys.len())];
    (!random.one_in(9)).then_some(key.as_slice())
  });
  let version = random.below(6) as u64;
  let probes = keys.map(|key| key.map(|key| Key::new(key, list.order())));
  let found = list.get_many(&probes, version);
  for (key, entry) in keys.into_iter().zip(found) {
    let alone = key.and_then(|key| list.get(&Key::new(key, list.order()), version));
    assert_eq!(entry.map(parts), alone.map(parts), "{key:x?} at {version}");
  }
}

fn in_a_list_of<O: Order, M: Memory, const VERSIONS: bool>(order: O, entries: usize) {
  let rounds = if cfg!(miri) { 2 } else { 100 };
  let random = Random::new(entries as u64);
  let mut keys = some_strange_keys();
  let more = (0..entries as u64).map(|i| {
    // Some of them begin with the same bytes, some are the end of others.
    let bytes = splitmix64(i / 3).to_be_bytes();
    bytes[i as usize % 3..].to_vec()
  });
  keys.extend(more);
  let mut there = BTreeSet::new();
  let mut rows: Vec<Row> = Vec::new();
  while rows.len() < entries {
    let key = &keys[random.below(keys.len())];
    let version = if VERSIONS { random.below(5) as u64 } else { 0 };
    if there.insert((key, version)) {
      let mut row = Row::new(key, version);
      if random.one_in(4) {
        row.value = None;
      }
      rows.push(row);
    }
  }
  sort(&order, &mut rows);
  let (list, _) = build::<O, M, VERSIONS>(order, &rows);
  for _ in 0..rounds {
    check_many::<_, _, VERSIONS, 0>(&list, &keys, &random);
    check_many::<_, _, VERSIONS, 1>(&list, &keys, &random);
    check_many::<_, _, VERSIONS, 7>(&list, &keys, &random);
    check_many::<_, _, VERSIONS, 8>(&list, &keys, &random);
    check_many::<_, _, VERSIONS, 9>(&list, &keys, &random);
    check_many::<_, _, VERSIONS, 30>(&list, &keys, &random);
  }
}

#[test]
fn many_lookups_find_what_each_of_them_finds() {
  let large = if cfg!(miri) { 60 } else { 2_000 };
  for entries in [0, 1, 9, large] {
    in_a_list_of::<_, Shared, false>(Ascend, entries);
    in_a_list_of::<_, Shared, true>(Ascend, entries);
    in_a_list_of::<_, Local, true>(Descend, entries);
    in_a_list_of::<_, Local, false>(Plain, entries);
    in_a_list_of::<_, Shared, true>(Plain, entries);
    in_a_list_of::<_, Shared, true>(FirstByte, entries);
  }
}

/// An order that makes no sense leads nowhere else, and each search comes to an end.
#[test]
fn many_lookups_stay_in_the_list() {
  let rows: Vec<Row> = (0..60_u64)
    .map(|i| Row::new(&splitmix64(i).to_le_bytes()[..i as usize % 8], i))
    .collect();
  let (list, _) = build::<_, Local, true>(Lies::default(), &rows);
  let random = Random::new(1);
  for _ in 0..if cfg!(miri) { 20 } else { 2_000 } {
    let probes: [_; 9] = array::from_fn(|_| {
      let row = &rows[random.below(rows.len())];
      Some(Key::new(&row.key, list.order()))
    });
    for entry in list.get_many(&probes, 30).into_iter().flatten() {
      assert!(rows.iter().any(|row| row.key == entry.key()));
    }
  }
}

/// The turns are for a list with many entries, and so many cannot be low. They are for nothing where
/// a search has to wait for its memory in any case.
#[test]
fn a_list_is_large_from_some_size_on() {
  let list: List<_, Local, false> = list(1 << 16, Ascend);
  for i in 0..400_u64 {
    assert_eq!(list.is_large(), CAN_FETCH && i >= 200, "{i} entries");
    let key = i.to_be_bytes();
    let put = list.put(
      list.height(),
      0,
      &key[..],
      ((), Some(&key[..])),
      Existing::Keep,
    );
    assert!(put.is_ok());
  }
}
