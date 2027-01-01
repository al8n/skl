#![deny(unsafe_code)]

pub use rarena_allocator::segment::Error as ArenaError;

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

  /// Returns a read-only error.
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
