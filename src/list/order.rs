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

/// A key that is looked for, or that is on its way into the list.
#[derive(Debug)]
pub(super) struct Probe<'a, O> {
  pub(super) key: &'a [u8],
  pub(super) order: &'a O,
}

impl<O> Clone for Probe<'_, O> {
  #[inline(always)]
  fn clone(&self) -> Self {
    *self
  }
}

impl<O> Copy for Probe<'_, O> {}

impl<O: Order> Probe<'_, O> {
  /// The code of the key relative to one that has `shared` columns in common with it.
  #[inline(always)]
  pub(super) fn code(&self, shared: u32) -> Code {
    code(self.order, self.key, shared)
  }

  /// Compares a key of the list with this one. Returns on which side of this one it stands, and how
  /// many columns both have in common. At least `known` are.
  #[inline(always)]
  pub(super) fn compare(&self, other: &[u8], known: u32) -> (cmp::Ordering, u32) {
    match O::BYTES {
      Some(Direction::Up) => compare(other, self.key, known),
      Some(Direction::Down) => {
        let (side, shared) = compare(other, self.key, known);
        (side.reverse(), shared)
      }
      None => (self.order.compare(other, self.key), 0),
    }
  }
}

/// The code of a key relative to one that has `shared` columns in common with it.
///
/// If the order is not that of the bytes, it is the summary of the key, turned round as the columns
/// are. That one is the same wherever the key stands, so the rules of [`Code`] hold for it as well.
#[inline(always)]
pub(super) fn code<O: Order>(order: &O, key: &[u8], shared: u32) -> Code {
  match O::BYTES {
    Some(direction) => Code::new(key, shared, direction),
    None => Code(!order.summary(key)),
  }
}
