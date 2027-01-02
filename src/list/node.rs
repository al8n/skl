//! What stands where in a node, and what a link knows about the key that it leads to.
//!
//! ```text
//! [link h-1] ... [link 1] [link 0] [value] [shape] [back] ([version]) [key bytes] [value bytes]
//!                         ^ the offset that names the node, a multiple of 8
//! ```
//!
//! The links stand in front, the lowest one last. So the key is at the same distance in every node,
//! and a search that comes to a node on level `l` reads the links from `l` down to 0 side by side.

use core::cmp;

pub(crate) use keyway::Direction;

/// The height of the tallest node. A height has five bits in a node.
pub(crate) const MAX_HEIGHT: usize = 31;
/// The length of the longest key. A length has 27 bits in a node.
pub(crate) const MAX_KEY: usize = (1 << KEY_BITS) - 1;
const KEY_BITS: u32 = 27;

/// The size of a link, and what a node is aligned to.
pub(super) const LINK: usize = 8;

// From the offset of a node to its parts.
pub(super) const VALUE: usize = 8;
pub(super) const SHAPE: usize = 16;
pub(super) const BACK: usize = 20;
pub(super) const VERSION: usize = 24;

/// From the offset of a node to its key.
#[inline(always)]
pub(super) const fn key_at(versions: bool) -> usize {
  if versions {
    VERSION + 8
  } else {
    VERSION
  }
}

/// A node, by its offset in the arena. Nobody has one but from a link or from writing the node.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Node(pub(super) u32);

/// A link: the next node and the [`Code`] of its key. Both are one word, so that no thread sees
/// one without the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Link(pub(super) u64);

impl Link {
  #[inline(always)]
  pub(super) const fn new(to: Node, code: Code) -> Self {
    Self((code.0 as u64) << 32 | to.0 as u64)
  }

  #[inline(always)]
  pub(super) const fn to(self) -> Node {
    Node(self.0 as u32)
  }

  #[inline(always)]
  pub(super) const fn code(self) -> Code {
    Code((self.0 >> 32) as u32)
  }
}

/// The length of a node's key and its height.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Shape(pub(super) u32);

impl Shape {
  #[inline(always)]
  pub(super) const fn new(key_len: usize, height: usize) -> Self {
    debug_assert!(key_len <= MAX_KEY && height <= MAX_HEIGHT);
    Self((height as u32) << KEY_BITS | key_len as u32)
  }

  #[inline(always)]
  pub(super) const fn key_len(self) -> usize {
    (self.0 & MAX_KEY as u32) as usize
  }

  #[inline(always)]
  pub(super) const fn height(self) -> usize {
    (self.0 >> KEY_BITS) as usize
  }
}

/// Where the bytes of a value lie, or that there is none any more.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Value(pub(super) u64);

impl Value {
  /// A removal without a trailer.
  pub(super) const REMOVED: Self = Self((u32::MAX as u64) << 32);

  /// A removal keeps the offset of its trailer.
  #[inline(always)]
  pub(super) const fn removed(offset: u32) -> Self {
    Self(Self::REMOVED.0 | offset as u64)
  }

  /// `len` is less than `u32::MAX`.
  #[inline(always)]
  pub(super) const fn new(offset: u32, len: u32) -> Self {
    Self((len as u64) << 32 | offset as u64)
  }

  #[inline(always)]
  pub(crate) const fn is_removed(self) -> bool {
    self.0 >> 32 == u32::MAX as u64
  }

  #[inline(always)]
  pub(super) const fn offset(self) -> u32 {
    self.0 as u32
  }

  /// The length of a live value including its trailer, or zero for a removal.
  #[inline(always)]
  pub(super) const fn len(self) -> usize {
    if self.is_removed() {
      return 0;
    }
    (self.0 >> 32) as usize
  }

  /// How many bytes the arena keeps for this word.
  #[inline(always)]
  pub(super) const fn span(self, trailer: usize) -> usize {
    if self.is_removed() {
      trailer
    } else {
      self.len()
    }
  }
}

/// A 32-bit summary of a key carried in every link that leads to it.
///
/// The summary is inverted (`!summary`) so that an earlier key has a larger code and `Code::END`
/// (`0`) is smaller than or equal to every code. With `a` before `b` and `k` any probe:
///
/// 1. If the code of `b` is larger than that of `k`, then `b` stands before `k`.
/// 2. If the code of `b` is smaller than that of `k`, then `b` stands behind `k`.
/// 3. Equal codes do not decide, so the search compares the keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Code(pub(super) u32);

impl Code {
  /// The code of the end of a list. No other is smaller.
  pub(crate) const END: Self = Self(0);

  /// Turns an order's 32-bit key summary into a link code so that an earlier key has the larger
  /// number.
  #[inline(always)]
  pub(crate) const fn from_summary(summary: u32) -> Self {
    Self(!summary)
  }
}

/// Compares two keys word by word without calling `memcmp` inside search loops.
#[inline]
pub(super) fn compare_bytes(a: &[u8], b: &[u8]) -> cmp::Ordering {
  let (ax, ar) = a.as_chunks::<8>();
  let (bx, br) = b.as_chunks::<8>();
  for (x, y) in ax.iter().zip(bx) {
    let x = u64::from_be_bytes(*x);
    let y = u64::from_be_bytes(*y);
    if x != y {
      return x.cmp(&y);
    }
  }
  let (ar, br) = if ax.len() == bx.len() {
    (ar, br)
  } else {
    let common = ax.len().min(bx.len()) * 8;
    (&a[common..], &b[common..])
  };
  for (&x, &y) in ar.iter().zip(br) {
    if x != y {
      return x.cmp(&y);
    }
  }
  a.len().cmp(&b.len())
}
