//! Which of two keys stands first.

use core::cmp::Ordering;

/// Which way the keys go, where their order is that of their bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Direction {
  /// The smallest key stands first.
  Up,
  /// The largest key stands first.
  Down,
}

/// Which of two keys stands first.
///
/// A key is bytes here, whatever type its user gives it.
///
/// # The contract
///
/// [`compare`](Self::compare) is a total order, and **two keys are equal only if they have the same
/// bytes.** A filter, a hash and a prefix ask about bytes, and they have to agree with the order.
/// If `AB` and `ab` are to be one key, bring them into one form before they are written.
///
/// An order that breaks its contract puts entries where nobody finds them. It never leads out of
/// the memory of a store. [`check::order`](crate::check::order) looks for such mistakes.
pub trait Order {
  /// The direction, if the order is that of the bytes. Then a store can compare parts of keys by
  /// itself, which is much faster than to ask.
  const BYTES: Option<Direction> = None;

  /// What a file calls this order, in 1 to 255 bytes. A file that names another order is refused.
  ///
  /// Another name is due as soon as two keys change places.
  fn name(&self) -> &str;

  /// Compares two keys. Agrees with [`BYTES`](Self::BYTES), if that is not `None`.
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering;

  /// A number that never contradicts the order: if `a` stands before `b`, then the number of `a` is
  /// not the larger one. The more often two keys have different numbers, the fewer are compared.
  ///
  /// Without a better answer it is the first eight bytes for an order of the bytes, and 0 for any
  /// other, which decides nothing.
  #[inline]
  fn summary(&self, key: &[u8]) -> u64 {
    match Self::BYTES {
      Some(Direction::Up) => head(key),
      Some(Direction::Down) => !head(key),
      None => 0,
    }
  }

  /// A short key that parts `a` from `b`, where `a` stands before `b`: it stands behind `a`, and not
  /// behind `b`. The index of a table has one for each block.
  ///
  /// Without a better answer it is `b`, whole, unless the order is that of the bytes.
  #[inline]
  fn separator<'k>(&self, a: &'k [u8], b: &'k [u8]) -> &'k [u8] {
    let parted = a.iter().zip(b).take_while(|(a, b)| a == b).count() + 1;
    match Self::BYTES {
      // `b` as far as the first byte that `a` does not have.
      Some(Direction::Up) => b.get(..parted).unwrap_or(b),
      // The same of `a`: it stands behind `a` if it is shorter, because the longer key stands first.
      Some(Direction::Down) => a.get(..parted).filter(|s| s.len() < a.len()).unwrap_or(b),
      None => b,
    }
  }
}

impl<O: Order> Order for &O {
  const BYTES: Option<Direction> = O::BYTES;

  #[inline]
  fn name(&self) -> &str {
    O::name(self)
  }

  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    O::compare(self, a, b)
  }

  #[inline]
  fn summary(&self, key: &[u8]) -> u64 {
    O::summary(self, key)
  }

  #[inline]
  fn separator<'k>(&self, a: &'k [u8], b: &'k [u8]) -> &'k [u8] {
    O::separator(self, a, b)
  }
}

/// The order of the bytes: the smallest key first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ascend;

impl Order for Ascend {
  const BYTES: Option<Direction> = Some(Direction::Up);

  #[inline]
  fn name(&self) -> &str {
    "bytes"
  }

  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }
}

/// The order of the bytes, turned round: the largest key first.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Descend;

impl Order for Descend {
  const BYTES: Option<Direction> = Some(Direction::Down);

  #[inline]
  fn name(&self) -> &str {
    "bytes, the largest first"
  }

  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    b.cmp(a)
  }
}

/// The first eight bytes of a key as a number, with zeros behind its end.
#[inline]
fn head(key: &[u8]) -> u64 {
  if let Some(eight) = key.first_chunk() {
    return u64::from_be_bytes(*eight);
  }
  let mut eight = [0; 8];
  for (to, from) in eight.iter_mut().zip(key) {
    *to = *from;
  }
  u64::from_be_bytes(eight)
}
