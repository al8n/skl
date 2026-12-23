//! A key with its version, and what stands there.

use core::{cmp::Ordering, fmt};

use crate::Order;

/// What an entry does to its key. The numbers are those that files have.
///
/// 4, 5 and 8 to 11 are taken for kinds that come later: an operand to merge, a removal that ends with
/// the value that it removes, and keys for ranges.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
#[non_exhaustive]
pub enum Kind {
  /// The key has no value from here on.
  Delete = 0,
  /// The key has a value, and the entry has its bytes.
  Set = 1,
  /// The key has a value, and the entry says where it stands. What that looks like, only the store
  /// knows.
  Pointer = 2,
  /// No key from this one on has a value from here on, up to an end that the entry names.
  DeleteRange = 3,
  /// The key has no value from here on, and the entry says how large the one was that it had. So a
  /// store knows how much of its files is dead.
  DeleteSized = 7,
}

impl Kind {
  /// Returns the kind with this number, `None` if this version of the crate knows none.
  #[inline]
  pub const fn from_u8(number: u8) -> Option<Self> {
    match number {
      0 => Some(Self::Delete),
      1 => Some(Self::Set),
      2 => Some(Self::Pointer),
      3 => Some(Self::DeleteRange),
      7 => Some(Self::DeleteSized),
      _ => None,
    }
  }

  /// Returns whether the key of the entry, and no other one, has no value from here on.
  #[inline]
  pub const fn is_delete(self) -> bool {
    matches!(self, Self::Delete | Self::DeleteSized)
  }
}

/// The number of a write and its [`Kind`] in one word: `seq << 8 | kind`.
///
/// A larger stamp is a newer one. Of the entries with the same key the newest stands first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Stamp(u64);

impl Stamp {
  /// The largest number that a write can have.
  pub const MAX_SEQ: u64 = (1 << 56) - 1;
  /// In front of every entry of a key.
  pub const NEWEST: Self = Self(u64::MAX);
  /// No entry of a key stands behind this one.
  pub const OLDEST: Self = Self(0);

  /// Returns `None` if `seq` is larger than [`MAX_SEQ`](Self::MAX_SEQ).
  #[inline]
  pub const fn new(seq: u64, kind: Kind) -> Option<Self> {
    if seq > Self::MAX_SEQ {
      return None;
    }
    Some(Self((seq << 8) | kind as u64))
  }

  /// The place in front of everything that a reader at `seq` sees of a key: the entries with this
  /// number and all older ones. It is for searches and has no kind.
  #[inline]
  pub const fn as_of(seq: u64) -> Self {
    if seq > Self::MAX_SEQ {
      return Self::NEWEST;
    }
    Self((seq << 8) | 0xff)
  }

  /// Takes the word that [`to_bits`](Self::to_bits) returned.
  #[inline]
  pub const fn from_bits(bits: u64) -> Self {
    Self(bits)
  }

  /// Returns the word.
  #[inline]
  pub const fn to_bits(self) -> u64 {
    self.0
  }

  /// Returns the number of the write.
  #[inline]
  pub const fn seq(self) -> u64 {
    self.0 >> 8
  }

  /// Returns the kind of the entry, `None` if this version of the crate knows none with its number.
  #[inline]
  pub const fn kind(self) -> Option<Kind> {
    Kind::from_u8(self.0 as u8)
  }
}

impl fmt::Debug for Stamp {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self.kind() {
      Some(kind) => write!(f, "{}/{kind:?}", self.seq()),
      None => write!(f, "{}/{:#04x}", self.seq(), self.0 as u8),
    }
  }
}

/// A key with its version: what a store orders its entries by.
///
/// The two are never one piece in memory. A format that stores them side by side joins them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Key<'a> {
  bytes: &'a [u8],
  stamp: Stamp,
}

impl<'a> Key<'a> {
  /// Joins a key and a stamp.
  #[inline]
  pub const fn new(bytes: &'a [u8], stamp: Stamp) -> Self {
    Self { bytes, stamp }
  }

  /// The place where a reader at `seq` begins to look for a key: the newest entry that it sees
  /// stands there, or directly behind.
  #[inline]
  pub const fn as_of(bytes: &'a [u8], seq: u64) -> Self {
    Self::new(bytes, Stamp::as_of(seq))
  }

  /// Returns the key of the user.
  #[inline]
  pub const fn bytes(&self) -> &'a [u8] {
    self.bytes
  }

  /// Returns the stamp.
  #[inline]
  pub const fn stamp(&self) -> Stamp {
    self.stamp
  }

  /// Compares two keys: by their bytes as `order` says, then the newer one first.
  #[inline]
  pub fn compare<O: Order>(&self, other: &Key<'_>, order: &O) -> Ordering {
    let side = order.compare(self.bytes, other.bytes);
    side.then_with(|| other.stamp.cmp(&self.stamp))
  }
}

/// What stands at a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Value<'a> {
  /// There is no value from here on.
  Delete,
  /// The value.
  Set(&'a [u8]),
  /// Where the value stands, as the store has written it.
  Pointer(&'a [u8]),
  /// Where the range ends that begins at this key, as the store has written it.
  DeleteRange(&'a [u8]),
  /// There is no value from here on, and this is the size of the one that was there, as the store has
  /// written it.
  DeleteSized(&'a [u8]),
}

impl<'a> Value<'a> {
  /// Reads what an entry of this kind has. A removal has nothing.
  #[inline]
  pub const fn new(kind: Kind, bytes: &'a [u8]) -> Self {
    match kind {
      Kind::Delete => Self::Delete,
      Kind::Set => Self::Set(bytes),
      Kind::Pointer => Self::Pointer(bytes),
      Kind::DeleteRange => Self::DeleteRange(bytes),
      Kind::DeleteSized => Self::DeleteSized(bytes),
    }
  }

  /// Returns the kind that the stamp has to have.
  #[inline]
  pub const fn kind(&self) -> Kind {
    match self {
      Self::Delete => Kind::Delete,
      Self::Set(_) => Kind::Set,
      Self::Pointer(_) => Kind::Pointer,
      Self::DeleteRange(_) => Kind::DeleteRange,
      Self::DeleteSized(_) => Kind::DeleteSized,
    }
  }

  /// Returns what is written behind the key.
  #[inline]
  pub const fn bytes(&self) -> &'a [u8] {
    match *self {
      Self::Delete => &[],
      Self::Set(bytes)
      | Self::Pointer(bytes)
      | Self::DeleteRange(bytes)
      | Self::DeleteSized(bytes) => bytes,
    }
  }
}

/// An entry of a store: the same for a memtable, a log and a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry<'a> {
  key: Key<'a>,
  bytes: &'a [u8],
}

impl<'a> Entry<'a> {
  /// Joins a key and the bytes behind it.
  #[inline]
  pub const fn new(key: Key<'a>, bytes: &'a [u8]) -> Self {
    Self { key, bytes }
  }

  /// Returns the key.
  #[inline]
  pub const fn key(&self) -> Key<'a> {
    self.key
  }

  /// Returns the bytes behind the key. What they are, [`value`](Self::value) says.
  #[inline]
  pub const fn bytes(&self) -> &'a [u8] {
    self.bytes
  }

  /// Returns what stands at the key, `None` if this version of the crate does not know its kind.
  /// Then a newer version has written the entry, or it is damaged.
  #[inline]
  pub const fn value(&self) -> Option<Value<'a>> {
    match self.key.stamp.kind() {
      Some(kind) => Some(Value::new(kind, self.bytes)),
      None => None,
    }
  }
}
