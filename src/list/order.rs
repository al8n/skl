//! How a list orders its keys, and what that means for a search.

use core::cmp;

pub(crate) use keyway::{Ascend, Descend, Order};
use keyway::{Comparator, Equivalentor};

use super::node::{compare, Code, Direction};

/// What a link can decide for this comparator.
///
/// Only an `Order` guarantees that equivalence means identical bytes. Other comparators can group
/// adjacent keys even when their order, and hence the codes in their links, distinguish them.
pub(crate) trait Policy: for<'a> Comparator<&'a [u8]> {
  const DIRECTION: Option<Direction> = None;
  const COARSER: bool = true;

  #[inline]
  fn hint(&self, _key: &[u8]) -> u32 {
    0
  }

  /// What a file calls this order. `None` if it has no name, and then only its user knows it.
  fn named(&self) -> Option<&str> {
    None
  }
}

impl<O: Order> Policy for O {
  const DIRECTION: Option<Direction> = O::BYTES;
  const COARSER: bool = false;

  fn named(&self) -> Option<&str> {
    Some(self.name())
  }

  #[inline]
  fn hint(&self, key: &[u8]) -> u32 {
    (self.summary(key) >> 32) as u32
  }
}

/// Keeps the codes of an order, with a separate equivalence for readers.
#[derive(Clone, Copy)]
pub(crate) struct Grouped<O, E>(pub(crate) O, pub(crate) E);

impl<'a, O, E: Equivalentor<&'a [u8]>> Equivalentor<&'a [u8]> for Grouped<O, E> {
  #[inline]
  fn equivalent(&self, key: &'a [u8], query: &'a [u8]) -> bool {
    self.1.equivalent(key, query)
  }
}

impl<'a, O: Order, E: Equivalentor<&'a [u8]>> Comparator<&'a [u8]> for Grouped<O, E> {
  #[inline]
  fn compare(&self, key: &'a [u8], query: &'a [u8]) -> cmp::Ordering {
    self.0.compare(key, query)
  }
}

impl<O: Order, E: for<'a> Equivalentor<&'a [u8]>> Policy for Grouped<O, E> {
  const DIRECTION: Option<Direction> = O::BYTES;

  fn named(&self) -> Option<&str> {
    self.0.named()
  }

  #[inline]
  fn hint(&self, key: &[u8]) -> u32 {
    self.0.hint(key)
  }
}

/// What a search looks for. It stands for a key that the list has or could have.
///
/// One that contradicts the order of the list is not found, or something else is.
pub(crate) trait Probe {
  /// Whether `code` says where the probe stands. If not, every step asks `compare`.
  const CODED: bool = true;

  /// The code of the key relative to one that stands before it and has `shared` columns in common
  /// with it.
  fn code(&self, shared: u32) -> Code;

  /// Returns on which side of the probe a key of the list stands, and how many columns both have in
  /// common. At least `known` are known to be the same.
  fn compare(&self, key: &[u8], known: u32) -> (cmp::Ordering, u32);

  /// Whether a key behind the probe is equivalent to it, when equivalence is coarser.
  fn same(&self, key: &[u8]) -> bool;
}

/// A probe that has the bytes of its key.
#[derive(Debug)]
pub(crate) struct Key<'a, O> {
  bytes: &'a [u8],
  order: &'a O,
}

impl<'a, O> Key<'a, O> {
  #[inline(always)]
  pub(crate) const fn new(bytes: &'a [u8], order: &'a O) -> Self {
    Self { bytes, order }
  }
}

impl<O: Policy> Probe for Key<'_, O> {
  #[inline(always)]
  fn code(&self, shared: u32) -> Code {
    code(self.order, self.bytes, shared)
  }

  #[inline(always)]
  fn compare(&self, key: &[u8], known: u32) -> (cmp::Ordering, u32) {
    match O::DIRECTION {
      Some(Direction::Up) => compare(key, self.bytes, known),
      Some(Direction::Down) => {
        let (side, shared) = compare(key, self.bytes, known);
        (side.reverse(), shared)
      }
      None => (self.order.compare(key, self.bytes), 0),
    }
  }

  #[inline(always)]
  fn same(&self, key: &[u8]) -> bool {
    self.order.equivalent(key, self.bytes)
  }
}

/// The code of a key relative to one that stands before it and has `shared` columns in common with
/// it.
#[inline(always)]
pub(super) fn code<O: Policy>(order: &O, key: &[u8], shared: u32) -> Code {
  match O::DIRECTION {
    Some(direction) => Code::new(key, shared, direction),
    None => Code::from_summary(order.hint(key)),
  }
}
