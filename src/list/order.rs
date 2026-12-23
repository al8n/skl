//! How a list orders its keys, and what that means for a search.

use core::cmp;

use super::node::{compare, Code, Direction};

/// How a list orders its keys.
///
/// An order that contradicts itself puts entries into the wrong places. It never leads out of the
/// list.
pub trait Order {
  /// The direction, if the order is that of the bytes. Then the links of a list know enough about
  /// the next key that a search seldom has to go there and look.
  const BYTES: Option<Direction> = None;

  /// Compares two keys. Must agree with [`BYTES`](Self::BYTES), if that is not `None`.
  fn compare(&self, a: &[u8], b: &[u8]) -> cmp::Ordering;

  /// A number that never contradicts the order: if that of `a` is smaller than that of `b`, then `a`
  /// stands before `b`. The links have it if [`BYTES`](Self::BYTES) is `None`.
  #[inline]
  fn summary(&self, key: &[u8]) -> u32 {
    let _ = key;
    0
  }
}

/// The order of the bytes: the smallest key first.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Ascend;

impl Order for Ascend {
  const BYTES: Option<Direction> = Some(Direction::Up);

  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> cmp::Ordering {
    a.cmp(b)
  }
}

/// The order of the bytes, turned round: the largest key first.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Descend;

impl Order for Descend {
  const BYTES: Option<Direction> = Some(Direction::Down);

  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> cmp::Ordering {
    b.cmp(a)
  }
}

/// What a search looks for. It stands for a key that the list has or could have.
///
/// One that contradicts the order of the list is not found, or something else is.
pub(crate) trait Probe {
  /// The code of the key relative to one that stands before it and has `shared` columns in common
  /// with it.
  fn code(&self, shared: u32) -> Code;

  /// Returns on which side of the probe a key of the list stands, and how many columns both have in
  /// common. At least `known` are known to be the same.
  fn compare(&self, key: &[u8], known: u32) -> (cmp::Ordering, u32);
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

impl<O: Order> Probe for Key<'_, O> {
  #[inline(always)]
  fn code(&self, shared: u32) -> Code {
    code(self.order, self.bytes, shared)
  }

  #[inline(always)]
  fn compare(&self, key: &[u8], known: u32) -> (cmp::Ordering, u32) {
    match O::BYTES {
      Some(Direction::Up) => compare(key, self.bytes, known),
      Some(Direction::Down) => {
        let (side, shared) = compare(key, self.bytes, known);
        (side.reverse(), shared)
      }
      None => (self.order.compare(key, self.bytes), 0),
    }
  }
}

/// The code of a key relative to one that stands before it and has `shared` columns in common with
/// it.
#[inline(always)]
pub(super) fn code<O: Order>(order: &O, key: &[u8], shared: u32) -> Code {
  match O::BYTES {
    Some(direction) => Code::new(key, shared, direction),
    None => Code::from_summary(order.summary(key)),
  }
}
