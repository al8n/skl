//! What a list has to be: a map of the standard library that does the same operations.

use core::{cell::Cell, sync::atomic::Ordering::Acquire};
use std::{collections::BTreeMap, vec::Vec};

use rarena_allocator::segment::AnySegment;

use crate::{
  list::{memory::Word, node::Node, Existing, Fill, List, Memory, Order, Put, Source, Space, Way},
  splitmix64,
};

use super::build::{sort, Row};

/// Numbers that look random and are the same every time.
pub(super) struct Random(Cell<u64>);

impl Random {
  pub(super) fn new(seed: u64) -> Self {
    Self(Cell::new(splitmix64(seed + 1)))
  }

  /// Returns a number less than `end`.
  pub(super) fn below(&self, end: usize) -> usize {
    self.0.set(self.0.get().wrapping_add(0x9e37_79b9_7f4a_7c15));
    (splitmix64(self.0.get()) >> 32) as usize % end
  }

  pub(super) fn one_in(&self, n: usize) -> bool {
    self.below(n) == 0
  }
}

/// Bytes for an insert, there already or written later.
#[derive(Clone, Copy)]
pub(super) enum Given<'a> {
  Now(&'a [u8]),
  Later(&'a [u8]),
}

impl Source for Given<'_> {
  type Error = &'static str;

  fn size(&self) -> usize {
    match self {
      Self::Now(bytes) => bytes.len(),
      // More than it needs.
      Self::Later(bytes) => bytes.len() + 3,
    }
  }

  fn bytes(&self) -> Option<&[u8]> {
    match self {
      Self::Now(bytes) => Some(bytes),
      Self::Later(_) => None,
    }
  }

  unsafe fn write(self, to: *mut u8) -> Result<usize, &'static str> {
    let size = self.size();
    match self {
      Self::Now(bytes) => bytes.write(to).map_err(|never| match never {}),
      Self::Later(bytes) => {
        let fill = |to: &mut [u8]| {
          assert!(to.iter().all(|&byte| byte == 0));
          to[..bytes.len()].copy_from_slice(bytes);
          Ok(bytes.len())
        };
        Fill { size, fill }.write(to)
      }
    }
  }
}

/// One insert, or a removal.
#[derive(Debug, Clone)]
pub(super) struct Operation {
  pub(super) key: Vec<u8>,
  pub(super) version: u64,
  pub(super) value: Option<Vec<u8>>,
  pub(super) existing: Existing,
  pub(super) height: usize,
  /// Whether the key and the value are written into the arena by a function.
  pub(super) later: (bool, bool),
}

/// What it answers: the value that the entry had, or has if nothing was changed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Answer {
  New,
  Replaced(Option<Vec<u8>>),
  Kept(Option<Vec<u8>>),
}

impl Operation {
  /// Makes an operation on one of these keys.
  pub(super) fn random(random: &Random, keys: &[Vec<u8>], versions: bool) -> Self {
    let len = random.below(12);
    let value = (0..len).map(|_| random.below(256) as u8).collect();
    let mut height = 1;
    while height < 6 && random.one_in(2) {
      height += 1;
    }
    Self {
      key: keys[random.below(keys.len())].clone(),
      version: if versions {
        1 + random.below(3) as u64
      } else {
        0
      },
      value: (!random.one_in(4)).then_some(value),
      existing: if random.one_in(2) {
        Existing::Keep
      } else {
        Existing::Replace
      },
      height,
      later: (random.one_in(2), random.one_in(2)),
    }
  }

  pub(super) fn run<O: Order, M: Memory, const VERSIONS: bool>(
    &self,
    list: &List<O, M, VERSIONS>,
    space: &mut impl Space<M::Arena>,
  ) -> Answer {
    let (key, value) = self.given();
    // SAFETY: The callers take the arena of the list or a part of it.
    let put = unsafe { list.insert(space, self.height, self.version, key, value, self.existing) };
    self.answer(&put.unwrap())
  }

  /// Does the same through a writer.
  pub(super) fn run_through<'a, O: Order + 'a, M: Memory + 'a, const VERSIONS: bool>(
    &self,
    mut way: impl Way<'a, O, M, VERSIONS, ()>,
  ) -> Answer {
    let (key, value) = self.given();
    let put = way.put(self.height, self.version, key, ((), value), self.existing);
    self.answer(&put.unwrap())
  }

  fn given(&self) -> (Given<'_>, Option<Given<'_>>) {
    let given = |bytes, later| {
      if later {
        Given::Later(bytes)
      } else {
        Given::Now(bytes)
      }
    };
    let value = self.value.as_deref();
    (
      given(self.key.as_slice(), self.later.0),
      value.map(|value| given(value, self.later.1)),
    )
  }

  fn answer<O: Order, M: Memory, const VERSIONS: bool>(
    &self,
    put: &Put<'_, O, M, VERSIONS>,
  ) -> Answer {
    let (Put::New(entry) | Put::Replaced(entry) | Put::Kept(entry, _)) = put;
    assert_eq!(entry.key(), self.key);
    assert_eq!(entry.version(), self.version);
    let value = entry.value().map(<[u8]>::to_vec);
    match put {
      Put::New(_) => {
        assert_eq!(value, self.value);
        Answer::New
      }
      Put::Replaced(_) => Answer::Replaced(value),
      Put::Kept(..) => Answer::Kept(value),
    }
  }
}

/// The entries by key and version.
#[derive(Debug, Default, Clone)]
pub(super) struct Model(pub(super) BTreeMap<(Vec<u8>, u64), Option<Vec<u8>>>);

impl Model {
  pub(super) fn run(&mut self, operation: &Operation) -> Answer {
    let place = (operation.key.clone(), operation.version);
    let Some(entry) = self.0.get_mut(&place) else {
      self.0.insert(place, operation.value.clone());
      return Answer::New;
    };
    let old = entry.clone();
    let keep = match operation.existing {
      Existing::Keep => old.is_some() || operation.value.is_none(),
      Existing::Replace => old.is_none() && operation.value.is_none(),
    };
    if keep {
      return Answer::Kept(old);
    }
    entry.clone_from(&operation.value);
    Answer::Replaced(old)
  }

  /// The entries in the order of a list.
  pub(super) fn rows<O: Order>(&self, order: &O) -> Vec<Row> {
    let mut rows: Vec<Row> = self
      .0
      .iter()
      .map(|((key, version), value)| Row {
        key: key.clone(),
        version: *version,
        value: value.clone(),
      })
      .collect();
    sort(order, &mut rows);
    rows
  }

  /// Holds the list against the model, forwards and backwards.
  pub(super) fn check<O: Order, M: Memory, const VERSIONS: bool>(
    &self,
    list: &List<O, M, VERSIONS>,
  ) {
    list.check().unwrap();
    let rows = self.rows(list.order());
    assert_eq!(list.len(), rows.len());
    assert_eq!(both_ways(list), rows);

    let versions = || self.0.keys().map(|(_, version)| *version);
    if VERSIONS {
      assert_eq!(list.oldest(), versions().min().unwrap_or(u64::MAX));
      assert_eq!(list.newest(), versions().max().unwrap_or(0));
    }
  }
}

/// Reads the whole list, forwards and backwards.
pub(super) fn both_ways<O: Order, M: Memory, const VERSIONS: bool>(
  list: &List<O, M, VERSIONS>,
) -> Vec<Row> {
  // SAFETY: Each node is one that the list leads to, and the way ends at the other end.
  let forwards = collect(list, list.head(), list.tail(), |node| unsafe {
    list.next(node, 0).to()
  });
  // SAFETY: As above.
  let mut backwards = collect(list, list.tail(), list.head(), |node| unsafe {
    Node(list.back(node).load(Acquire))
  });
  backwards.reverse();
  assert_eq!(forwards, backwards);
  forwards
}

fn collect<O: Order, M: Memory, const VERSIONS: bool>(
  list: &List<O, M, VERSIONS>,
  from: Node,
  to: Node,
  step: impl Fn(Node) -> Node,
) -> Vec<Row> {
  let mut rows = Vec::new();
  let mut node = step(from);
  while node != to {
    // SAFETY: The callers step from entry to entry until they come to the other end.
    let entry = unsafe { list.entry(node) };
    rows.push(Row {
      key: entry.key().to_vec(),
      version: entry.version(),
      value: entry.value().map(<[u8]>::to_vec),
    });
    node = step(node);
  }
  rows
}

/// The free bytes of an arena.
pub(super) fn left<O, M: Memory, const VERSIONS: bool>(list: &List<O, M, VERSIONS>) -> usize {
  list.arena().remaining()
}
