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

/// How a key differs from a key that stands before it.
///
/// Keys are cut into columns of three bytes, with zeros behind their ends. The code of `b` relative
/// to `a` is the number of columns that both have in common from the start, and what `b` has in the
/// next one, turned round so that an earlier key has the larger number. With `a` before `b` and
/// `a` before `k`:
///
/// 1. If the code of `b` is larger than that of `k`, then `b` stands before `k`. The one that has
///    more columns in common with `a` is nearer to it. If both have as many, the next column
///    decides.
/// 2. If so, the code of `k` relative to `b` is its code relative to `a`: `b` and `k` part in the
///    same column as `a` and `k`.
/// 3. And with `b` and `k` exchanged, for the same reason.
///
/// So a search goes on from node to node with the code that it has (2), and an insert takes over
/// the link that it finds (3). **Equal codes say nothing.** Then the keys have to be compared, and
/// the code of the later one relative to the earlier one is a new one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Code(pub(super) u32);

/// How many columns a code can count. Keys that have more in common look the same to it.
pub(super) const MOST: u32 = 255;
const TOP: u32 = 0x00ff_ffff;

impl Code {
  /// The code of the end of a list. No other is smaller.
  pub(crate) const END: Self = Self(0);
  /// The code between keys that differ in no column that counts. They can still differ: one can
  /// have more zeros at its end, or more columns than a code can count.
  pub(super) const SAME: Self = Self(MOST << 24);

  /// The code of `key` relative to one that has `shared` columns in common with it.
  #[inline(always)]
  pub(super) fn new(key: &[u8], shared: u32, direction: Direction) -> Self {
    if shared >= MOST {
      return Self::SAME;
    }
    let column = column(key, shared as usize);
    Self(
      shared << 24
        | match direction {
          Direction::Up => TOP - column,
          Direction::Down => column,
        },
    )
  }

  /// The code of a key whose order is not that of its bytes: a number that is larger for a later
  /// key, turned round as a column is. It is the same wherever the key stands, so the rules above
  /// hold for it too.
  #[inline(always)]
  pub(crate) const fn from_summary(summary: u32) -> Self {
    Self(!summary)
  }

  /// How many columns the two keys have in common that this is the code of.
  #[inline(always)]
  pub(super) const fn shared(self) -> u32 {
    self.0 >> 24
  }

  /// How many columns two keys have in common that have this code relative to the same key.
  #[inline(always)]
  pub(super) const fn columns(self) -> u32 {
    if self.shared() < MOST {
      self.shared() + 1
    } else {
      MOST
    }
  }
}

/// Three bytes of a key as a number, with zeros behind its end.
#[inline(always)]
fn column(key: &[u8], i: usize) -> u32 {
  let start = 3 * i;
  if let Some(four) = key.get(start..start + 4) {
    return u32::from_be_bytes([four[0], four[1], four[2], four[3]]) >> 8;
  }
  let byte = |i: usize| key.get(i).copied().unwrap_or(0);
  u32::from_be_bytes([0, byte(start), byte(start + 1), byte(start + 2)])
}

/// Compares the bytes of two keys and counts the columns that they have in common, as far as a code
/// can. The first `known` columns are known to be the same.
#[inline]
pub(super) fn compare(a: &[u8], b: &[u8], known: u32) -> (cmp::Ordering, u32) {
  let common = a.len().min(b.len());
  let mut i = common.min(3 * known as usize);
  let parted = |at: usize| ((at / 3) as u32).min(MOST);

  while let (Some(x), Some(y)) = (a.get(i..i + 8), b.get(i..i + 8)) {
    let x = u64::from_be_bytes([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]]);
    let y = u64::from_be_bytes([y[0], y[1], y[2], y[3], y[4], y[5], y[6], y[7]]);
    if x != y {
      let byte = (x ^ y).leading_zeros() as usize / 8;
      return (x.cmp(&y), parted(i + byte));
    }
    i += 8;
  }
  while i < common {
    if a[i] != b[i] {
      return (a[i].cmp(&b[i]), parted(i));
    }
    i += 1;
  }

  // One key has nothing more. To a code it goes on with zeros.
  let rest = if a.len() > b.len() { a } else { b };
  let shared = rest[common..]
    .iter()
    .position(|&byte| byte != 0)
    .map_or(MOST, |zeros| parted(common + zeros));
  (a.len().cmp(&b.len()), shared)
}
