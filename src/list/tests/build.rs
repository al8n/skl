//! Builds a list by hand, as plainly as possible: so that searches and walks are tested in a list
//! that no insert has made.

use core::sync::atomic::Ordering::Relaxed;
use std::vec::Vec;

use rarena_allocator::segment::AnySegment;

use crate::{
  list::{
    memory::Word,
    node::{compare, key_at, Code, Link, Node, Shape, Value, LINK, SHAPE, VERSION},
    order::code,
    List, Memory, Order, MAX_HEIGHT,
  },
  splitmix64,
};

use super::list;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Row {
  pub(super) key: Vec<u8>,
  pub(super) version: u64,
  /// `None` for a removed entry.
  pub(super) value: Option<Vec<u8>>,
}

impl Row {
  pub(super) fn new(key: &[u8], version: u64) -> Self {
    // Something that no other row has, and nothing for some.
    let mut value = key.to_vec();
    value.extend_from_slice(&version.to_le_bytes());
    if version % 5 == 4 {
      value.clear();
    }
    Self {
      key: key.to_vec(),
      version,
      value: Some(value),
    }
  }
}

/// Heights as a list has them: each half as often as the one below.
pub(super) fn height(i: usize) -> usize {
  (splitmix64(i as u64 + 77).trailing_zeros() as usize + 1).min(MAX_HEIGHT)
}

/// Puts rows into the order that a list has them in.
pub(super) fn sort<O: Order>(order: &O, rows: &mut [Row]) {
  rows.sort_by(|a, b| {
    let side = order.compare(&a.key, &b.key);
    side.then(b.version.cmp(&a.version))
  });
}

/// Makes a list of rows that are in order. Returns its nodes too.
pub(super) fn build<O: Order, M: Memory, const VERSIONS: bool>(
  order: O,
  rows: &[Row],
) -> (List<O, M, VERSIONS>, Vec<Node>) {
  let bytes: usize = rows
    .iter()
    .map(|row| row.key.len() + row.value.as_ref().map_or(0, Vec::len) + 64)
    .sum();
  let list: List<O, M, VERSIONS> = list(2 * bytes as u32 + 4096, order);
  let mut last: [Option<(Node, &[u8])>; MAX_HEIGHT] = [None; MAX_HEIGHT];
  let mut nodes = Vec::new();

  for (i, row) in rows.iter().enumerate() {
    let height = height(i);
    let value = row.value.as_deref().unwrap_or(&[]);
    let links = LINK * (height - 1);
    let size = links + key_at(VERSIONS) + row.key.len() + value.len();
    let mut bytes = list.arena().alloc_uninit_aligned(size as u32, 8).unwrap();
    bytes.fill_zero(size).unwrap();
    let node = Node(bytes.offset() + links as u32);
    bytes.commit();

    let at = node.0 as usize;
    let key_start = at + key_at(VERSIONS);
    let value_start = key_start + row.key.len();
    // SAFETY: The node has these bytes, and nobody else has the list.
    unsafe {
      let base = list.base.as_ptr();
      let shape = Shape::new(row.key.len(), height);
      base.add(at + SHAPE).cast::<u32>().write(shape.0);
      if VERSIONS {
        base.add(at + VERSION).cast::<u64>().write(row.version);
      }
      let (key, len) = (row.key.as_ptr(), row.key.len());
      base.add(key_start).copy_from_nonoverlapping(key, len);
      let (bytes, len) = (value.as_ptr(), value.len());
      base.add(value_start).copy_from_nonoverlapping(bytes, len);
      let word = match row.value {
        Some(_) => Value::new(value_start as u32, value.len() as u32),
        None => Value::REMOVED,
      };
      list.value(node).store(word.0, Relaxed);

      let before = last[0].map_or(list.head(), |(node, _)| node);
      list.back(node).store(before.0, Relaxed);
      list.back(list.tail()).store(node.0, Relaxed);
      for (level, last) in last.iter_mut().enumerate().take(height) {
        let (before, shared) = match *last {
          Some((node, key)) => (node, compare(key, &row.key, 0).1),
          None => (list.head(), 0),
        };
        let link = Link::new(node, code(&list.order, &row.key, shared));
        list.link(before, level).store(link.0, Relaxed);
        let end = Link::new(list.tail(), Code::END);
        list.link(node, level).store(end.0, Relaxed);
        *last = Some((node, row.key.as_slice()));
      }
    }

    let header = list.header();
    header.height.raise(height as u32, Relaxed);
    header.oldest.lower(row.version, Relaxed);
    header.counts.newest.raise(row.version, Relaxed);
    header.counts.len.add(1, Relaxed);
    nodes.push(node);
  }
  (list, nodes)
}
