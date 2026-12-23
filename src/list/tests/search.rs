//! Searches, in lists that were built by hand.

use core::{
  cell::{Cell, RefCell},
  cmp::Ordering,
};
use std::{collections::BTreeSet, vec::Vec};

use crate::{
  list::{
    node::{compare, Link, Node},
    order::code,
    search::Place,
    Ascend, Code, Descend, Entry, Key, List, Local, Memory, Order, Probe, Shared, Stand,
  },
  splitmix64,
};

use super::{
  build::{build, height, sort, Row},
  codes::strange_keys,
};

/// The order of the bytes, of which the links know nothing.
#[derive(Debug, Clone, Copy)]
pub(super) struct Plain;

impl Order for Plain {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }
}

/// The order of the bytes, of which the links know the first one.
#[derive(Debug, Clone, Copy)]
pub(super) struct FirstByte;

impl Order for FirstByte {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }

  fn summary(&self, key: &[u8]) -> u32 {
    key.first().map_or(0, |&byte| u32::from(byte))
  }
}

/// No order at all.
#[derive(Debug, Default)]
pub(super) struct Lies(Cell<u64>);

impl Lies {
  fn next(&self) -> u64 {
    self.0.set(self.0.get() + 1);
    splitmix64(self.0.get())
  }
}

impl Order for Lies {
  fn compare(&self, _: &[u8], _: &[u8]) -> Ordering {
    [Ordering::Less, Ordering::Equal, Ordering::Greater][self.next() as usize % 3]
  }

  fn summary(&self, _: &[u8]) -> u32 {
    // Often the same one, and often that of the end.
    u32::MAX << (self.next() % 2) >> (self.next() % 2)
  }
}

pub(super) fn some_strange_keys() -> Vec<Vec<u8>> {
  let step = if cfg!(miri) { 4 } else { 1 };
  strange_keys().into_iter().step_by(step).collect()
}

fn check_entry<O, M: Memory, const VERSIONS: bool>(entry: Entry<'_, O, M, VERSIONS>, row: &Row) {
  assert_eq!(entry.key(), row.key);
  assert_eq!(entry.value(), row.value.as_deref());
  assert_eq!(entry.version(), if VERSIONS { row.version } else { 0 });
}

/// Holds every answer of a search for one key against the rows.
fn check_search<O: Order, M: Memory, const VERSIONS: bool>(
  list: &List<O, M, VERSIONS>,
  rows: &[Row],
  nodes: &[Node],
  key: &[u8],
  version: u64,
) {
  let order = list.order();
  let probe = Key::new(key, order);
  let side = |row: &Row, stand| {
    order.compare(&row.key, key).then_with(|| match stand {
      Stand::Before => Ordering::Greater,
      Stand::Behind => Ordering::Less,
      Stand::At(version) => version.cmp(&row.version),
    })
  };

  let newest = rows
    .iter()
    .find(|row| row.key == key && row.version <= version);
  let found = list.get(&probe, version);
  assert_eq!(found.is_some(), newest.is_some(), "{key:x?} at {version}");
  if let (Some(entry), Some(row)) = (found, newest) {
    check_entry(entry, row);
  }

  // The place on every level.
  let head = (list.head(), None);
  let tail = (list.tail(), None);
  let node = |i: usize| (nodes[i], Some(rows[i].key.as_slice()));
  let wanted = |index: usize, level: usize| {
    let on_level = |i: &usize| height(*i) > level;
    let prev = (0..index).rev().find(on_level).map_or(head, node);
    let next = (index..rows.len()).find(on_level).map_or(tail, node);
    (prev, next)
  };
  let shared = |a: Option<&[u8]>, b: &[u8]| a.map_or(0, |a| compare(a, b, 0).1);
  for stand in [Stand::Before, Stand::At(version), Stand::Behind] {
    let index = rows.iter().filter(|row| side(row, stand).is_lt()).count();
    let exact = rows.get(index).is_some_and(|row| side(row, stand).is_eq());
    let mut places: Vec<(usize, Place)> = Vec::new();
    let end = list.search(&probe, stand, |level, place| places.push((level, *place)));

    let tallest = (0..rows.len()).map(height).max().unwrap_or(1);
    let levels: Vec<usize> = places.iter().map(|&(level, _)| level).collect();
    let all: Vec<usize> = (0..tallest).rev().collect();
    match end {
      Ok(place) => {
        assert!(!exact);
        assert_eq!(levels, all);
        assert_eq!(places.last().unwrap().1.prev, place.prev);
      }
      Err(met) => {
        assert!(exact);
        assert_eq!(met, nodes[index]);
        assert_eq!(levels, all[..levels.len()]);
      }
    }
    for (level, place) in places {
      let ((prev, prev_key), (next, next_key)) = wanted(index, level);
      assert_eq!((place.prev, place.next.to()), (prev, next), "level {level}");
      assert_eq!(place.code, code(order, key, shared(prev_key, key)));
      // SAFETY: The node is on this level.
      assert_eq!(place.old, unsafe { list.next(prev, level) });
      let next_code = next_key.map_or(Code::END, |next| code(order, next, shared(Some(key), next)));
      assert_eq!(place.next, Link::new(next, next_code));
      assert_eq!(place.hit, next_key == Some(key));
    }
  }
}

fn unique<O: Order, M: Memory>(order: O) {
  let keys = some_strange_keys();
  for skip in [0, 1] {
    let mut rows: Vec<Row> = keys
      .iter()
      .skip(skip)
      .step_by(2)
      .map(|key| Row::new(key, 0))
      .collect();
    sort(&order, &mut rows);
    let (list, nodes) = build::<&O, M, false>(&order, &rows);
    for key in &keys {
      check_search(&list, &rows, &nodes, key, 0);
    }
  }
}

fn versions<O: Order, M: Memory>(order: O) {
  let keys = some_strange_keys();
  let mut rows = Vec::new();
  let versions: [&[u64]; 4] = [&[], &[3], &[1, 4, 7], &[2, 3, 9]];
  for (i, key) in keys.iter().enumerate() {
    for &version in versions[i % 4] {
      let mut row = Row::new(key, version);
      if (i + version as usize) % 3 == 0 {
        row.value = None;
      }
      rows.push(row);
    }
  }
  sort(&order, &mut rows);
  let (list, nodes) = build::<&O, M, true>(&order, &rows);
  for key in &keys {
    for version in [0, 3, 4, 8, u64::MAX] {
      check_search(&list, &rows, &nodes, key, version);
    }
  }
}

impl<O: Order> Order for &O {
  const BYTES: Option<crate::list::Direction> = O::BYTES;

  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    O::compare(self, a, b)
  }

  fn summary(&self, key: &[u8]) -> u32 {
    O::summary(self, key)
  }
}

#[test]
fn every_key_is_found_and_no_other() {
  unique::<_, Shared>(Ascend);
  unique::<_, Local>(Ascend);
  unique::<_, Shared>(Descend);
  unique::<_, Shared>(Plain);
  unique::<_, Shared>(FirstByte);
}

#[test]
fn a_search_sees_the_newest_version() {
  versions::<_, Shared>(Ascend);
  versions::<_, Local>(Descend);
  versions::<_, Shared>(Plain);
  versions::<_, Shared>(FirstByte);
}

#[test]
fn nothing_is_found_in_an_empty_list() {
  let (list, nodes) = build::<_, Shared, true>(Ascend, &[]);
  for key in [&b""[..], b"\0", b"a", b"\xff\xff\xff\xff"] {
    check_search(&list, &[], &nodes, key, 7);
  }
}

/// Writes down the keys that it is compared with.
struct Asked<'a, O> {
  probe: Key<'a, O>,
  key: &'a [u8],
  asked: RefCell<Vec<Vec<u8>>>,
}

impl<O: Order> Probe for Asked<'_, O> {
  fn code(&self, shared: u32) -> Code {
    self.probe.code(shared)
  }

  fn compare(&self, key: &[u8], known: u32) -> (Ordering, u32) {
    if O::BYTES.is_some() {
      let (_, shared) = compare(key, self.key, 0);
      assert!(known <= shared, "{key:x?} and {:x?}", self.key);
    }
    self.asked.borrow_mut().push(key.to_vec());
    self.probe.compare(key, known)
  }
}

/// Looks for every key, and for one next to each. Returns how many comparisons that takes, for each
/// search.
fn comparisons<O: Order + Copy>(order: O, keys: &BTreeSet<Vec<u8>>) -> f64 {
  let mut rows: Vec<Row> = keys.iter().map(|key| Row::new(key, 0)).collect();
  sort(&order, &mut rows);
  let (list, _) = build::<O, Shared, false>(order, &rows);
  let mut all = 0;
  for (i, row) in rows.iter().enumerate() {
    let mut key = row.key.clone();
    if i % 2 == 0 {
      *key.last_mut().unwrap() ^= 1;
    }
    let probe = Asked {
      probe: Key::new(&key, &order),
      key: &key,
      asked: RefCell::new(Vec::new()),
    };
    assert_eq!(list.get(&probe, 0).is_some(), keys.contains(&key));
    let mut asked = probe.asked.into_inner();
    all += asked.len();
    asked.sort();
    let before = asked.len();
    asked.dedup();
    assert_eq!(asked.len(), before, "an entry was compared twice");
  }
  all as f64 / rows.len() as f64
}

#[test]
fn a_search_seldom_compares() {
  let entries = if cfg!(miri) { 200 } else { 8_000 };
  let random = |i: u64| [splitmix64(i + 1), splitmix64(!i)];
  let bytes = |parts: &[u64]| -> Vec<u8> { parts.iter().flat_map(|x| x.to_be_bytes()).collect() };

  let keys: BTreeSet<Vec<u8>> = (0..entries).map(|i| bytes(&random(i))).collect();
  let taken = comparisons(Ascend, &keys);
  assert!(taken < 1.1, "{taken} comparisons for random keys");
  let taken = comparisons(Descend, &keys);
  assert!(
    taken < 1.1,
    "{taken} comparisons for random keys, turned round"
  );

  // A thousand keys have the first 24 bytes in common.
  let keys: BTreeSet<Vec<u8>> = (0..entries)
    .map(|i| {
      let group = splitmix64(i / 1_000 + 1);
      bytes(&[group, !group, group, splitmix64(i + 1)])
    })
    .collect();
  let taken = comparisons(Ascend, &keys);
  assert!(
    taken < 4.0,
    "{taken} comparisons for keys with a common start"
  );

  // Without codes every new node is compared, but none twice: `comparisons` looks after that.
  let taken = comparisons(Plain, &keys);
  assert!(taken > 5.0, "{taken} comparisons without codes");
}

#[test]
fn no_order_leads_out_of_the_list() {
  let rows: Vec<Row> = (0..60_u64)
    .map(|i| Row::new(&splitmix64(i).to_le_bytes()[..i as usize % 8], i))
    .collect();
  let (list, nodes) = build::<_, Local, true>(Lies::default(), &rows);
  for round in 0..if cfg!(miri) { 50 } else { 5_000 } {
    let key = &rows[round % rows.len()].key;
    let probe = Key::new(key, list.order());
    for stand in [Stand::Before, Stand::At(30), Stand::Behind] {
      match list.search(&probe, stand, |level, place| {
        assert_eq!(place.old.to(), place.next.to());
        // SAFETY: The search came to this node on this level.
        assert_eq!(place.old, unsafe { list.next(place.prev, level) });
      }) {
        Ok(place) => assert!(place.next.to() == list.tail() || nodes.contains(&place.next.to())),
        Err(node) => assert!(nodes.contains(&node)),
      }
    }
    if let Some(entry) = list.get(&probe, 30) {
      assert!(rows.iter().any(|row| row.key == entry.key()));
    }
  }
}
