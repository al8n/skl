//! How a list orders its keys, and what that means for a search.

use core::cmp;

pub(crate) use keyway::{Ascend, Descend, Order};
use keyway::{Comparator, Equivalentor};

use super::node::{compare_bytes, Code, Direction};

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
}

impl<O: Order> Policy for O {
  const DIRECTION: Option<Direction> = O::BYTES;
  const COARSER: bool = false;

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

  /// The code of the key.
  fn code(&self) -> Code;

  /// Returns on which side of the probe a key of the list stands.
  fn compare(&self, key: &[u8]) -> cmp::Ordering;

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
  fn code(&self) -> Code {
    code(self.order, self.bytes)
  }

  #[inline(always)]
  fn compare(&self, key: &[u8]) -> cmp::Ordering {
    match O::DIRECTION {
      Some(Direction::Up) => compare_bytes(key, self.bytes),
      Some(Direction::Down) => compare_bytes(key, self.bytes).reverse(),
      None => self.order.compare(key, self.bytes),
    }
  }

  #[inline(always)]
  fn same(&self, key: &[u8]) -> bool {
    self.order.equivalent(key, self.bytes)
  }
}

/// The code of a key under `order`.
#[inline(always)]
pub(super) fn code<O: Policy>(order: &O, key: &[u8]) -> Code {
  Code::from_summary(order.hint(key))
}
