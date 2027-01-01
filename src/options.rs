#![deny(unsafe_code)]

//! Configuration options for arena-backed skip maps.

use core::alloc::Layout;

use rarena_allocator::segment::{
  AnySegment, Error as ArenaError, LayoutError, SegmentOptions as ArenaOptions,
};

pub use rarena_allocator::segment::Freelist;

use crate::error::Error;

/// Minimum arena alignment required by the skip list header (128 bytes).
pub(crate) const MIN_ALIGNMENT: usize = 128;

/// Configuration options for constructing an arena-backed skip map.
///
/// There is no default capacity and `Options` does not implement `Default`: pass the arena size
/// in bytes to [`Options::new`]. Untouched pages are not eagerly zeroed unless requested with
/// [`with_zeroed`](Self::with_zeroed).
///
/// # Example
///
/// ```rust
/// use skl::{Builder, Freelist, Options, SkipMap};
///
/// let opts = Options::new(64 * 1024)
///   .with_maximum_alignment(4096)
///   .with_freelist(Freelist::Pessimistic)
///   .with_magic_version(1);
///
/// let map: SkipMap<str, u64> = Builder::from(opts).alloc()?;
/// map.insert("ada", 36)?;
/// assert_eq!(map.get("ada").map(|entry| entry.value()), Some(36));
/// # Ok::<(), skl::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Options {
  capacity: u32,
  maximum_alignment: usize,
  freelist: Freelist,
  lock_meta: bool,
  magic_version: u16,
  zeroed: bool,
  seed: Option<u64>,
}

impl Options {
  /// Creates a new set of options with room for `capacity` bytes.
  ///
  /// `capacity` counts bytes, not entries. An empty map uses 656 bytes; each entry adds about
  /// 32 to 36 bytes beside its key and value (8 more for versioned maps), plus
  /// [`Trailer::SIZE`](crate::Trailer::SIZE).
  ///
  /// Defaults:
  /// - `maximum_alignment`: `128`
  /// - `freelist`: [`Freelist::None`]
  /// - `lock_meta`: `false`
  /// - `magic_version`: `0`
  /// - `zeroed`: `false`
  /// - `seed`: `None`
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::{Freelist, Options};
  ///
  /// let opts = Options::new(64 * 1024);
  /// assert_eq!(opts.capacity(), 64 * 1024);
  /// assert_eq!(opts.maximum_alignment(), 128);
  /// assert_eq!(opts.freelist(), Freelist::None);
  /// assert!(!opts.lock_meta());
  /// assert_eq!(opts.magic_version(), 0);
  /// assert!(!opts.zeroed());
  /// assert_eq!(opts.seed(), None);
  /// ```
  #[inline]
  #[must_use]
  pub const fn new(capacity: u32) -> Self {
    Self {
      capacity,
      maximum_alignment: MIN_ALIGNMENT,
      freelist: Freelist::None,
      lock_meta: false,
      magic_version: 0,
      zeroed: false,
      seed: None,
    }
  }

  /// Sets the capacity of the underlying arena in bytes.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(4096).with_capacity(8192);
  /// assert_eq!(opts.capacity(), 8192);
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_capacity(mut self, capacity: u32) -> Self {
    self.capacity = capacity;
    self
  }

  /// Returns the configured arena capacity in bytes.
  #[inline]
  #[must_use]
  pub const fn capacity(&self) -> u32 {
    self.capacity
  }

  /// Sets the maximum alignment of the underlying arena in bytes.
  ///
  /// Must be a power of two and at least `128` (required by the cache-line-aligned skip list
  /// header), and must form a valid allocation layout with [`capacity`](Self::capacity). Invalid
  /// values fail cleanly when allocating the map.
  ///
  /// Default is `128`.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(64 * 1024).with_maximum_alignment(4096);
  /// assert_eq!(opts.maximum_alignment(), 4096);
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_maximum_alignment(mut self, alignment: usize) -> Self {
    self.maximum_alignment = alignment;
    self
  }

  /// Returns the configured maximum alignment of the underlying arena in bytes.
  #[inline]
  #[must_use]
  pub const fn maximum_alignment(&self) -> usize {
    self.maximum_alignment
  }

  /// Sets the [`Freelist`] policy of the underlying arena.
  ///
  /// The default is [`Freelist::None`], which is right for most memtables. A map never frees
  /// published entries because readers may still hold references to them; only uncommitted
  /// reservations (such as a losing concurrent insert) and what a writer has left over can be
  /// recycled. Without a free list, the arena still reclaims them immediately if nothing was
  /// allocated after them.
  ///
  /// Use [`Freelist::Optimistic`] or [`Freelist::Pessimistic`] when many concurrent reservations
  /// lose races behind newer allocations, or when writers come and go and each of them leaves the
  /// rest of its chunk. With a free list, the shared arena takes a short lock when memory is given
  /// back or reused.
  ///
  /// With and without a free list, an insert through the map that gives its reservation back,
  /// because another insert was faster or the writer of its value failed, takes a short lock of the
  /// shared arena if something was allocated after that reservation. So does a writer or a batch
  /// that gives back what it has not needed. Reads take no lock, and without a free list neither
  /// does any other insert.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::{Freelist, Options};
  ///
  /// let opts = Options::new(64 * 1024).with_freelist(Freelist::Pessimistic);
  /// assert_eq!(opts.freelist(), Freelist::Pessimistic);
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_freelist(mut self, freelist: Freelist) -> Self {
    self.freelist = freelist;
    self
  }

  /// Returns the configured [`Freelist`] policy.
  #[inline]
  #[must_use]
  pub const fn freelist(&self) -> Freelist {
    self.freelist
  }

  /// Sets whether the first page of a file stays in memory (`mlock`).
  ///
  /// The header of the map lies there, and every search and every insert reads it. Without this, a
  /// system that runs short of memory can take the page away from a map that nobody has asked for a
  /// while, and the next one who asks waits for the disk.
  ///
  /// Default is `false`. This has no effect on a map that has no file. On Windows, no file can be
  /// opened with it.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(64 * 1024).with_lock_meta(true);
  /// assert!(opts.lock_meta());
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_lock_meta(mut self, lock_meta: bool) -> Self {
    self.lock_meta = lock_meta;
    self
  }

  /// Returns whether the first page of a file stays in memory.
  #[inline]
  #[must_use]
  pub const fn lock_meta(&self) -> bool {
    self.lock_meta
  }

  /// Sets a number of your own for what is in the map, such as the version of your schema.
  ///
  /// The file of a map keeps it, and is opened with the same number only. Another one is refused with
  /// [`Mismatch::MagicVersion`](crate::error::Mismatch::MagicVersion), which has the number in the
  /// file. It has no effect on a map that has no file.
  ///
  /// Default is `0`.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(64 * 1024).with_magic_version(7);
  /// assert_eq!(opts.magic_version(), 7);
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_magic_version(mut self, magic_version: u16) -> Self {
    self.magic_version = magic_version;
    self
  }

  /// Returns your own number for what is in the map.
  #[inline]
  #[must_use]
  pub const fn magic_version(&self) -> u16 {
    self.magic_version
  }

  /// Sets whether the backing arena memory is zero-initialized on allocation.
  ///
  /// Default is `false`, so untouched pages are not faulted into resident memory until entries
  /// are written.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(64 * 1024).with_zeroed(true);
  /// assert!(opts.zeroed());
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_zeroed(mut self, zeroed: bool) -> Self {
    self.zeroed = zeroed;
    self
  }

  /// Returns whether the backing arena memory is eagerly zero-initialized.
  #[inline]
  #[must_use]
  pub const fn zeroed(&self) -> bool {
    self.zeroed
  }

  /// Sets the seed used to choose skip list node heights.
  ///
  /// With a fixed seed, identical single-threaded inserts produce the same heights and arena
  /// layout, which enables deterministic simulation and reproducible tests.
  ///
  /// When left unset (`None`), builds with `std` draw a fresh seed from a new
  /// `std::collections::hash_map::RandomState`. Builds without `std` fall back to a process-wide
  /// counter, so a `no_std` map should be given a seed with this method.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::Options;
  ///
  /// let opts = Options::new(64 * 1024).with_seed(42);
  /// assert_eq!(opts.seed(), Some(42));
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_seed(mut self, seed: u64) -> Self {
    self.seed = Some(seed);
    self
  }

  /// Returns the configured height seed, or `None` if a default seed will be generated.
  #[inline]
  #[must_use]
  pub const fn seed(&self) -> Option<u64> {
    self.seed
  }

  /// Resolves the configured seed or generates a default seed for a new list.
  #[inline]
  pub(crate) fn resolve_seed(&self) -> u64 {
    self.seed.unwrap_or_else(crate::default_seed)
  }

  /// Validates these options and builds the corresponding [`ArenaOptions`].
  pub(crate) fn to_arena_options(self) -> Result<ArenaOptions, Error> {
    // Guard against zero capacity before reaching `rarena`, which panics on a zero-byte arena.
    if self.capacity == 0 {
      return Err(Error::ArenaTooSmall);
    }

    // The skip list header requires 128-byte alignment, and the backing allocator requires a
    // power-of-two alignment forming a valid `Layout` with `capacity`.
    if !self.maximum_alignment.is_power_of_two() || self.maximum_alignment < MIN_ALIGNMENT {
      return Err(LayoutError::InvalidAlignment.into());
    }
    if Layout::from_size_align(self.capacity as usize, self.maximum_alignment).is_err() {
      return Err(LayoutError::InvalidAlignment.into());
    }

    Ok(self.forward().with_capacity(self.capacity))
  }

  /// Hands everything to the arena but the capacity.
  fn forward(self) -> ArenaOptions {
    let opts = ArenaOptions::new()
      .with_maximum_alignment(self.maximum_alignment)
      .with_freelist(self.freelist)
      .with_zeroed(self.zeroed);

    #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
    let opts = opts.with_lock_meta(self.lock_meta);

    opts
  }

  /// Maps the file at `path`. For writing, this makes it if it is not there, and makes it longer if
  /// it has less than the capacity. Otherwise the arena is as large as the file.
  ///
  /// # Safety
  /// As for [`Builder::map`](crate::Builder::map) and [`Builder::map_mut`](crate::Builder::map_mut).
  #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
  #[allow(unsafe_code, reason = "the caller vouches for the file")]
  pub(crate) unsafe fn map_arena<A: AnySegment>(
    self,
    path: &std::path::Path,
    writing: bool,
  ) -> Result<A, Error> {
    // A process that has ended can have left its list of free pieces in disorder. They are lost then,
    // and the map is not.
    let recovery = rarena_allocator::segment::RecoveryMode::DiscardCorruptFreelist;
    if !writing {
      let opts = self.forward().with_recovery_mode(recovery).with_read(true);
      return Ok(opts.map(path)?);
    }
    // The arena refuses a few bytes too, but not in the same words. So this comes first.
    if (self.capacity as usize) < crate::list::BLOCK {
      return Err(Error::ArenaTooSmall);
    }
    let len = std::fs::metadata(path).map_or(0, |file| file.len());
    let longer = (len < u64::from(self.capacity)).then_some(self.capacity);
    let opts = self
      .to_arena_options()?
      .with_recovery_mode(recovery)
      .maybe_capacity(longer)
      .with_create(true)
      .with_read(true)
      .with_write(true);
    Ok(opts.map_mut(path)?)
  }

  /// Allocates a heap arena matching these options.
  pub(crate) fn alloc_arena<A: AnySegment>(self) -> Result<A, Error> {
    let opts = self.to_arena_options()?;
    opts.alloc::<A>().map_err(|err| match err {
      ArenaError::InsufficientSpace { .. } => Error::ArenaTooSmall,
      other => Error::Arena(other),
    })
  }
}

#[cfg(test)]
mod tests {
  use super::{ArenaError, Error, Freelist, LayoutError, Options, MIN_ALIGNMENT};

  #[test]
  fn defaults_and_accessors() {
    let opts = Options::new(8192);
    assert_eq!(opts.capacity(), 8192);
    assert_eq!(opts.maximum_alignment(), MIN_ALIGNMENT);
    assert_eq!(opts.freelist(), Freelist::None);
    assert!(!opts.lock_meta());
    assert_eq!(opts.magic_version(), 0);
    assert!(!opts.zeroed());
    assert_eq!(opts.seed(), None);

    let custom = opts
      .with_capacity(16_384)
      .with_maximum_alignment(4096)
      .with_freelist(Freelist::Pessimistic)
      .with_lock_meta(true)
      .with_magic_version(99)
      .with_zeroed(true)
      .with_seed(12345);

    assert_eq!(custom.capacity(), 16_384);
    assert_eq!(custom.maximum_alignment(), 4096);
    assert_eq!(custom.freelist(), Freelist::Pessimistic);
    assert!(custom.lock_meta());
    assert_eq!(custom.magic_version(), 99);
    assert!(custom.zeroed());
    assert_eq!(custom.seed(), Some(12345));
    assert_ne!(opts, custom);
    let copy = custom;
    assert_eq!(custom, copy);
  }

  #[test]
  fn to_arena_options_forwards_fields() {
    let defaults = Options::new(4096).to_arena_options().unwrap();
    assert_eq!(defaults.freelist(), Freelist::None);
    assert!(!defaults.zeroed());
    #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
    assert!(!defaults.lock_meta());

    let custom = Options::new(4096)
      .with_maximum_alignment(256)
      .with_freelist(Freelist::Optimistic)
      .with_lock_meta(true)
      .with_zeroed(true)
      .to_arena_options()
      .unwrap();
    assert_eq!(custom.freelist(), Freelist::Optimistic);
    assert!(custom.zeroed());
    #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
    assert!(custom.lock_meta());
  }

  #[test]
  fn rejects_zero_capacity() {
    assert!(matches!(
      Options::new(0).to_arena_options(),
      Err(Error::ArenaTooSmall)
    ));
  }

  #[test]
  fn rejects_invalid_alignment() {
    for bad in [
      0,
      1,
      2,
      8,
      64,
      100,
      127,
      129,
      192,
      usize::MAX,
      1usize << (usize::BITS - 1),
    ] {
      let err = Options::new(4096)
        .with_maximum_alignment(bad)
        .to_arena_options()
        .unwrap_err();
      assert!(
        matches!(
          err,
          Error::Arena(ArenaError::Layout(LayoutError::InvalidAlignment))
        ),
        "expected InvalidAlignment for alignment {bad}, got {err}"
      );
    }
  }
}
