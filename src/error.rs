#![deny(unsafe_code)]

pub use rarena_allocator::segment::Error as ArenaError;

pub use crate::list::Damage;

/// In what a file differs from the map that it was opened as.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Mismatch {
  /// The file has no map that this version can read. It is from another version of this crate, or it
  /// has something else in it.
  Format,
  /// The map has another [magic version](crate::Options::with_magic_version). This is the one in the
  /// file.
  MagicVersion(u16),
  /// The entries have versions in only one of the two.
  Versions,
  /// The trailers have another size. This is the one in the file.
  Trailer(u32),
  /// The keys are in another order. This is its [name](crate::Order::name) in the file, or the first
  /// 80 bytes of it. An order in [`By`](crate::By) has none.
  Order(Option<std::boxed::Box<str>>),
}

impl core::fmt::Display for Mismatch {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self {
      Self::Format => write!(
        f,
        "the file has no map that this version of the crate can read"
      ),
      Self::MagicVersion(found) => write!(
        f,
        "the map in the file has the magic version {found}, and this one has another"
      ),
      Self::Versions => write!(
        f,
        "either the map in the file or this one has versions, and the other has none"
      ),
      Self::Trailer(size) => write!(
        f,
        "the entries in the file have trailers of {size} bytes, and those of this map do not"
      ),
      Self::Order(Some(name)) => {
        write!(f, "the keys in the file are in another order: {name:?}")
      }
      Self::Order(None) => write!(
        f,
        "the keys in the file are in another order, which has no name"
      ),
    }
  }
}

impl core::error::Error for Mismatch {}

/// Error type for skip map operations.
#[non_exhaustive]
#[derive(Debug)]
pub enum Error {
  /// The map has no room for the entry.
  ///
  /// A map does not grow: pass a larger capacity in bytes to `new` or `with_comparator`.
  Full {
    /// Bytes needed for the entry or value, with the few that it can have to skip so that it is
    /// aligned. This is always more than `left`.
    needs: usize,
    /// Bytes left in the map.
    left: usize,
  },

  /// A key or value could not be encoded or did not decode as its type.
  Invalid(keyway::Invalid),

  /// An underlying arena allocator error.
  Arena(ArenaError),

  /// Indicates that the value is too large to be stored in the `SkipMap`.
  ValueTooLarge {
    /// The size of the value.
    size: usize,
    /// The max size of the value.
    maximum_size: usize,
  },

  /// Indicates that the key is too large to be stored in the `SkipMap`.
  KeyTooLarge {
    /// The size of the key.
    size: usize,
    /// The max size of the key.
    maximum_size: usize,
  },

  /// Indicates that the entry is too large to be stored in the `SkipMap`.
  EntryTooLarge {
    /// The size of the entry.
    size: u64,
    /// The max size of the entry.
    maximum_size: u64,
  },

  /// Arena capacity is too small to initialize a map.
  ArenaTooSmall,

  /// The file has another kind of map.
  Mismatch(Mismatch),

  /// The map in the file is damaged.
  Damaged(Damage),

  /// I/O error.
  #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
  #[cfg_attr(docsrs, doc(cfg(all(feature = "memmap", not(target_family = "wasm")))))]
  IO(std::io::Error),
}

impl core::fmt::Display for Error {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    match self {
      Self::Full { needs, left } => write!(
        f,
        "The entry needs {needs} bytes, and {left} are left. A map does not grow: give `new` a larger capacity."
      ),
      Self::Invalid(e) => write!(f, "invalid key or value: {e}"),
      Self::Arena(e) => write!(f, "{e}"),
      Self::ValueTooLarge { size, maximum_size } => write!(
        f,
        "value size {size} larger than the maximum size {maximum_size}"
      ),
      Self::KeyTooLarge { size, maximum_size } => write!(
        f,
        "key size {size} larger than the maximum size {maximum_size}"
      ),
      Self::EntryTooLarge { size, maximum_size } => write!(
        f,
        "entry size {size} larger than the maximum size {maximum_size}",
      ),
      Self::ArenaTooSmall => write!(f, "ARENA capacity is too small"),
      Self::Mismatch(e) => write!(f, "{e}"),
      Self::Damaged(e) => write!(f, "{e}"),
      #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
      Self::IO(e) => write!(f, "{e}"),
    }
  }
}

impl core::error::Error for Error {}

impl From<keyway::Invalid> for Error {
  #[inline]
  fn from(e: keyway::Invalid) -> Self {
    Self::Invalid(e)
  }
}

impl From<Mismatch> for Error {
  #[inline]
  fn from(e: Mismatch) -> Self {
    Self::Mismatch(e)
  }
}

impl From<Damage> for Error {
  #[inline]
  fn from(e: Damage) -> Self {
    Self::Damaged(e)
  }
}

impl From<ArenaError> for Error {
  fn from(e: ArenaError) -> Self {
    Self::Arena(e)
  }
}

impl From<rarena_allocator::segment::LayoutError> for Error {
  #[inline]
  fn from(e: rarena_allocator::segment::LayoutError) -> Self {
    Self::Arena(ArenaError::Layout(e))
  }
}

impl Error {
  /// Turns what an arena says into what a map says. The arena was asked for bytes at a multiple of
  /// `align`.
  ///
  /// It does not say how many it would have had to skip before such a place. So this counts the most
  /// that it can be: nobody can make use of "needs 41, and 47 are left".
  #[cold]
  pub(crate) fn from_arena(error: ArenaError, align: usize) -> Self {
    match error {
      ArenaError::InsufficientSpace {
        requested,
        available,
      } => Self::full(requested as usize + (align - 1), available as usize),
      other => Self::Arena(other),
    }
  }

  /// There was no room for `needs` bytes.
  ///
  /// If `left` was looked up afterwards, another thread can have given bytes back in the meantime. They
  /// were not there when it mattered.
  pub(crate) fn full(needs: usize, left: usize) -> Self {
    Self::Full {
      needs,
      left: left.min(needs.saturating_sub(1)),
    }
  }

  /// Returns the error of every change to a map that was opened for reading only:
  /// `Error::Arena(ArenaError::ReadOnly)`.
  #[inline]
  pub const fn read_only() -> Self {
    Self::Arena(ArenaError::ReadOnly)
  }

  #[inline]
  pub(crate) const fn invalid_key_size(key_size: usize, max_size: usize) -> Self {
    Self::KeyTooLarge {
      size: key_size,
      maximum_size: max_size,
    }
  }

  #[inline]
  pub(crate) const fn invalid_value_size(value_size: usize, max_size: usize) -> Self {
    Self::ValueTooLarge {
      size: value_size,
      maximum_size: max_size,
    }
  }

  #[inline]
  pub(crate) const fn invalid_entry_size(entry_size: u64, max_size: u64) -> Self {
    Self::EntryTooLarge {
      size: entry_size,
      maximum_size: max_size,
    }
  }
}

#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
impl From<std::io::Error> for Error {
  fn from(e: std::io::Error) -> Self {
    Self::IO(e)
  }
}
