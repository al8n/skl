//! That `check` finds what is wrong, in lists that were built by hand and damaged by hand.

use core::{cell::Cell, cmp::Ordering, sync::atomic::Ordering::Relaxed};
use std::vec::Vec;

use rarena_allocator::segment::AnySegment;

use crate::{
  list::{
    check::Damage,
    memory::{Word, BLOCK},
    node::{Code, Link, Node, Shape, Value, LINK, SHAPE},
    Ascend, Descend, List, Local, Memory, Order, Shared, MAX_HEIGHT,
  },
  splitmix64,
};

use super::{
  build::{build, height, sort, Row},
  search::{some_strange_keys, FirstByte, Plain},
};

fn is_whole<O: Order, M: Memory, const VERSIONS: bool>(order: O) {
  let mut rows = Vec::new();
  for (i, key) in some_strange_keys().iter().enumerate() {
    rows.push(Row::new(key, i as u64 % 7));
    if VERSIONS {
      rows.push(Row::new(key, i as u64 % 7 + 3));
    }
  }
  sort(&order, &mut rows);
  let (list, _) = build::<O, M, VERSIONS>(order, &rows);
  assert_eq!(list.check(), Ok(()));
}

#[test]
fn a_whole_list_has_no_damage() {
  is_whole::<_, Shared, false>(Ascend);
  is_whole::<_, Shared, true>(Ascend);
  is_whole::<_, Local, true>(Descend);
  is_whole::<_, Shared, true>(Plain);
  is_whole::<_, Local, false>(FirstByte);
  let (empty, _) = build::<_, Shared, true>(Ascend, &[]);
  assert_eq!(empty.check(), Ok(()));
}

type Damaged<'a> = (&'a List<Ascend, Local, true>, &'a [Node]);

/// Builds a list of 40 entries, damages it, and says what `check` finds.
fn damage(how: impl FnOnce(Damaged<'_>)) -> Damage {
  let mut rows: Vec<Row> = (0..40_u64)
    .map(|i| Row::new(&splitmix64(i + 1).to_be_bytes(), 10 + i))
    .collect();
  sort(&Ascend, &mut rows);
  let (list, nodes) = build(Ascend, &rows);
  assert_eq!(list.check(), Ok(()));
  how((&list, &nodes));
  list.check().unwrap_err()
}

/// Two entries in a row, of which the first has this height.
fn pair(level: usize) -> usize {
  (1..38).find(|&i| height(i) == level + 1).unwrap()
}

#[test]
fn every_damage_is_found() {
  // SAFETY of all blocks here: The nodes are entries of the list, they have the levels that are
  // named, and `check` is the only one who reads the damaged list.

  // A link that leads out of the arena, before its first byte, between two nodes, or to an entry
  // that is not so high.
  for to in [u32::MAX, u32::MAX - 7, 1 << 24, 0] {
    let found = damage(|(list, nodes)| unsafe {
      let link = list.link(nodes[3], 0);
      link.store(Link::new(Node(to), Code(1 << 24)).0, Relaxed);
    });
    assert_eq!(found, Damage::Node { level: 0, node: to });
  }
  let (low, high) = (pair(0), pair(1));
  let found = damage(|(list, nodes)| unsafe {
    let link = Link(list.link(nodes[high], 1).load(Relaxed));
    let wrong = Link::new(nodes[low], link.code());
    list.link(nodes[high], 1).store(wrong.0, Relaxed);
  });
  assert!(matches!(found, Damage::Node { level: 1, .. }), "{found:?}");

  // An entry that leads back to one before it, and one that leads past another.
  let found = damage(|(list, nodes)| unsafe {
    let link = Link(list.link(nodes[9], 0).load(Relaxed));
    list
      .link(nodes[9], 0)
      .store(Link::new(nodes[4], link.code()).0, Relaxed);
  });
  assert!(matches!(found, Damage::Order { level: 0, .. }), "{found:?}");
  let found = damage(|(list, nodes)| unsafe {
    let over = list.link(nodes[low], 0).load(Relaxed);
    list.link(nodes[low - 1], 0).store(over, Relaxed);
  });
  assert!(
    matches!(found, Damage::Code { .. } | Damage::Back { .. }),
    "{found:?}"
  );

  // A wrong code on both levels, and one in the link to the tail.
  for (node, level) in [(5, 0), (high, 1), (39, 0)] {
    let found = damage(|(list, nodes)| unsafe {
      let link = list.link(nodes[node], level);
      link.store(link.load(Relaxed) + (1 << 32), Relaxed);
    });
    assert!(
      matches!(found, Damage::Code { level: l, .. } if l as usize == level),
      "{found:?}"
    );
  }

  // An entry that is on the upper level and not on the lowest.
  let found = damage(|(list, nodes)| unsafe {
    // Out of the lowest level, with everything else as if it had never been there.
    let (prev, next) = (nodes[high - 1], nodes[high + 1]);
    list
      .link(prev, 0)
      .store(relink(list, prev, next).0, Relaxed);
    list.back(next).store(prev.0, Relaxed);
  });
  assert!(matches!(found, Damage::Below { level: 1, .. }), "{found:?}");

  // The way back, of an entry and of the tail.
  for node in [7, 39] {
    let found = damage(|(list, nodes)| unsafe {
      let behind = nodes.get(node + 1).copied().unwrap_or(list.tail());
      list.back(behind).store(nodes[node - 1].0, Relaxed);
    });
    assert!(matches!(found, Damage::Back { .. }), "{found:?}");
  }

  // A value that ends behind the arena, one in the first block, and a key without an end.
  for first in [false, true] {
    let found = damage(|(list, nodes)| unsafe {
      let end = list.arena.capacity() as u32;
      let wrong = Value::new(if first { list.start } else { end - 4 }, 5);
      list.value(nodes[8]).store(wrong.0, Relaxed);
    });
    assert!(matches!(found, Damage::Bytes { .. }), "{found:?}");
  }
  let found = damage(|(list, nodes)| unsafe {
    let shape = Shape::new(1 << 26, height(8));
    let at = nodes[8].0 as usize + SHAPE;
    list.base.as_ptr().add(at).cast::<u32>().write(shape.0);
  });
  assert!(matches!(found, Damage::Bytes { .. }), "{found:?}");

  // The header.
  let found = damage(|(list, _)| list.header().oldest.store(12, Relaxed));
  assert!(matches!(found, Damage::Version { .. }), "{found:?}");
  let found = damage(|(list, _)| list.header().counts.newest.store(12, Relaxed));
  assert!(matches!(found, Damage::Version { .. }), "{found:?}");
  for wrong in [0, 1, MAX_HEIGHT as u32, MAX_HEIGHT as u32 + 1] {
    let found = damage(|(list, _)| {
      list.header().height.store(wrong, Relaxed);
      // One that is too small is sound, so this alone does not find it.
      let sound = list.inspect(|_| true, |_| true);
      assert_eq!(sound.is_ok(), wrong == 1, "{sound:?}");
    });
    assert!(matches!(found, Damage::Header { .. }), "{found:?}");
  }
  let found = damage(|(list, _)| list.header().counts.len.add(1, Relaxed));
  assert!(matches!(found, Damage::Header { len: 40, .. }), "{found:?}");
  let found = damage(|(list, _)| {
    list.header().counts.len.store(39, Relaxed);
    // One that is too small only lags behind, and this says so.
    let behind = list.inspect(|_| true, |_| true);
    assert!(
      matches!(behind, Ok(Some(Damage::Header { len: 40, .. }))),
      "{behind:?}"
    );
  });
  assert!(matches!(found, Damage::Header { len: 40, .. }), "{found:?}");
}

/// The first block has links and numbers that can look like an entry. A link may lead to the tail
/// there, and to nothing else.
#[test]
fn nothing_in_the_first_block_is_an_entry() {
  let rows = [Row::new(b"a", 1), Row::new(b"b", 1)];
  let (list, nodes) = build::<_, Shared, true>(Ascend, &rows);
  let places = (0..list.start + BLOCK as u32).step_by(LINK);
  for to in places.filter(|&to| to != list.tail().0) {
    // SAFETY: Every entry has this level, and only `check` reads the link.
    let link = unsafe { list.link(nodes[0], 0) };
    link.store(Link::new(Node(to), Code(1)).0, Relaxed);
    assert_eq!(list.check(), Err(Damage::Node { level: 0, node: to }));
  }
}

/// An order that takes every key for smaller than every other. It has nothing against links that lead
/// round and round, and it stops this test if somebody follows them.
#[derive(Debug, Default)]
struct Smaller(Cell<usize>);

byte_order!(Smaller);

impl keyway::Comparator<&[u8]> for Smaller {
  fn compare(&self, _: &[u8], _: &[u8]) -> Ordering {
    self.0.set(self.0.get() + 1);
    assert!(self.0.get() < 1000, "this comes to no end");
    Ordering::Less
  }
}

/// An order of the user's own can say anything about keys that nobody has inserted. So `check` needs
/// something else to come to an end: the ways back on the lowest level, and on the others the level
/// below.
#[test]
fn a_ring_is_found_without_the_order() {
  let rows: Vec<Row> = (0..40_u8).map(|i| Row::new(&[i], 1)).collect();
  for level in [0, 1] {
    let (list, nodes) = build::<_, Local, false>(Smaller::default(), &rows);
    let on_level: Vec<Node> = (0..rows.len())
      .filter(|&i| height(i) > level)
      .map(|i| nodes[i])
      .collect();
    assert_eq!(list.check(), Ok(()));
    // An entry that leads to itself, and one that leads to another before it.
    for to in [on_level[5], on_level[2]] {
      // SAFETY: Both entries are on this level, and only `check` reads the link.
      let link = unsafe { list.link(on_level[5], level) };
      let right = link.load(Relaxed);
      link.store(Link::new(to, Link(right).code()).0, Relaxed);
      let found = list.check().unwrap_err();
      link.store(right, Relaxed);
      let node = to.0;
      let expected = match level {
        0 => Damage::Back { node },
        _ => Damage::Below { level: 1, node },
      };
      assert_eq!(found, expected);
    }
  }
}

/// The link that leads from one entry to another.
///
/// # Safety
/// Both are entries of the list, and the first stands before the second.
unsafe fn relink(list: &List<Ascend, Local, true>, from: Node, to: Node) -> Link {
  let (from, key) = (list.key(from), list.key(to));
  let (_, shared) = crate::list::node::compare(from, key, 0);
  Link::new(to, crate::list::order::code(&Ascend, key, shared))
}
