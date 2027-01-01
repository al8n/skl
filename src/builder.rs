#![deny(unsafe_code)]

//! Builder for constructing arena-backed skip maps with custom options and comparators.

use keyway::{Ascend, Stored};

use crate::{
  error::Error,
  list::Trailer,
  options::{Freelist, Options},
  typed::KeyOrder,
};

mod sealed {
  use crate::{error::Error, options::Options};

  pub trait Construct<C>: Sized {
    fn alloc(options: Options, comparator: C) -> Result<Self, Error>;
  }
}

/// A skip map type that can be allocated by a [`Builder`].
///
/// Implemented for [`SkipMap`](crate::SkipMap),
/// [`versioned::SkipMap`](crate::versioned::SkipMap),
/// [`unsync::SkipMap`](crate::unsync::SkipMap), and
/// [`unsync::versioned::SkipMap`](crate::unsync::versioned::SkipMap).
pub trait Build<C>: sealed::Construct<C> {}

impl<C, T: sealed::Construct<C>> Build<C> for T {}

impl<K, V, C, T> sealed::Construct<C> for crate::SkipMap<K, V, C, T>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: KeyOrder<K>,
  T: Trailer,
{
  #[inline]
  fn alloc(options: Options, comparator: C) -> Result<Self, Error> {
    Self::alloc_with_options(options, comparator)
  }
}

impl<K, V, C, T> sealed::Construct<C> for crate::unsync::SkipMap<K, V, C, T>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: KeyOrder<K>,
  T: Trailer,
{
  #[inline]
  fn alloc(options: Options, comparator: C) -> Result<Self, Error> {
    Self::alloc_with_options(options, comparator)
  }
}

impl<K, V, C, T> sealed::Construct<C> for crate::versioned::SkipMap<K, V, C, T>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: KeyOrder<K>,
  T: Trailer,
{
  #[inline]
  fn alloc(options: Options, comparator: C) -> Result<Self, Error> {
    Self::alloc_with_options(options, comparator)
  }
}

impl<K, V, C, T> sealed::Construct<C> for crate::unsync::versioned::SkipMap<K, V, C, T>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: KeyOrder<K>,
  T: Trailer,
{
  #[inline]
  fn alloc(options: Options, comparator: C) -> Result<Self, Error> {
    Self::alloc_with_options(options, comparator)
  }
}

/// A builder for constructing an arena-backed skip map with custom [`Options`] and comparator.
///
/// There is no default capacity and `Builder` does not implement `Default`: pass the capacity in
/// bytes to [`Builder::new`] or [`Builder::with_comparator`], or build from [`Options`] via
/// [`Builder::from_options`] or `From<Options>`.
///
/// # Example
///
/// ```rust
/// use skl::{Builder, Freelist, SkipMap};
///
/// let map: SkipMap<str, u64> = Builder::new(64 * 1024)
///   .with_reserved(8)
///   .with_freelist(Freelist::Pessimistic)
///   .alloc()?;
/// map.insert("ada", 36)?;
/// assert_eq!(map.get("ada").map(|entry| entry.value()), Some(36));
/// # Ok::<(), skl::Error>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Builder<C = Ascend> {
  options: Options,
  comparator: C,
}

impl From<Options> for Builder<Ascend> {
  #[inline]
  fn from(options: Options) -> Self {
    Self {
      options,
      comparator: Ascend,
    }
  }
}

impl<C> From<Builder<C>> for Options {
  #[inline]
  fn from(builder: Builder<C>) -> Self {
    builder.options
  }
}

impl Builder<Ascend> {
  /// Creates a new builder with room for `capacity` bytes and the default byte order
  /// ([`Ascend`]).
  ///
  /// `capacity` counts bytes, not entries.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::{Builder, SkipMap};
  ///
  /// let map = Builder::new(64 * 1024).alloc::<SkipMap<str, u64>>()?;
  /// map.insert("ada", 36)?;
  /// assert_eq!(map.get("ada").map(|entry| entry.value()), Some(36));
  /// # Ok::<(), skl::Error>(())
  /// ```
  #[inline]
  #[must_use]
  pub const fn new(capacity: u32) -> Self {
    Self {
      options: Options::new(capacity),
      comparator: Ascend,
    }
  }
}

impl<C> Builder<C> {
  /// Creates a new builder with room for `capacity` bytes and the given `comparator`.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::{keyway::Descend, Builder, SkipMap};
  ///
  /// let map = Builder::with_comparator(64 * 1024, Descend)
  ///   .alloc::<SkipMap<str, u64, Descend>>()?;
  /// map.insert("a", 1)?;
  /// map.insert("z", 2)?;
  /// assert_eq!(map.first().map(|entry| entry.key()), Some("z"));
  /// # Ok::<(), skl::Error>(())
  /// ```
  #[inline]
  #[must_use]
  pub const fn with_comparator(capacity: u32, comparator: C) -> Self {
    Self {
      options: Options::new(capacity),
      comparator,
    }
  }

  /// Creates a new builder from existing [`Options`] and `comparator`.
  ///
  /// # Example
  ///
  /// ```rust
  /// use skl::{keyway::Descend, Builder, Options, SkipMap};
  ///
  /// let opts = Options::new(64 * 1024).with_reserved(8);
  /// let map = Builder::from_options(opts, Descend).alloc::<SkipMap<str, u64, Descend>>()?;
  /// map.insert("a", 1)?;
  /// assert_eq!(map.get("a").map(|entry| entry.value()), Some(1));
  /// # Ok::<(), skl::Error>(())
  /// ```
  #[inline]
  #[must_use]
  pub const fn from_options(options: Options, comparator: C) -> Self {
    Self {
      options,
      comparator,
    }
  }

  /// Returns a reference to the configured [`Options`].
  #[inline]
  #[must_use]
  pub const fn options(&self) -> &Options {
    &self.options
  }

  /// Replaces the builder's [`Options`].
  #[inline]
  #[must_use]
  pub const fn with_options(mut self, options: Options) -> Self {
    self.options = options;
    self
  }

  /// Returns a reference to the configured comparator.
  #[inline]
  #[must_use]
  pub const fn comparator(&self) -> &C {
    &self.comparator
  }

  /// Sets the capacity of the underlying arena in bytes.
  #[inline]
  #[must_use]
  pub const fn with_capacity(mut self, capacity: u32) -> Self {
    self.options = self.options.with_capacity(capacity);
    self
  }

  /// Returns the configured arena capacity in bytes.
  #[inline]
  #[must_use]
  pub const fn capacity(&self) -> u32 {
    self.options.capacity()
  }

  /// Sets the maximum alignment of the underlying arena in bytes.
  ///
  /// See [`Options::with_maximum_alignment`].
  #[inline]
  #[must_use]
  pub const fn with_maximum_alignment(mut self, alignment: usize) -> Self {
    self.options = self.options.with_maximum_alignment(alignment);
    self
  }

  /// Returns the configured maximum alignment of the underlying arena in bytes.
  #[inline]
  #[must_use]
  pub const fn maximum_alignment(&self) -> usize {
    self.options.maximum_alignment()
  }

  /// Sets the number of reserved bytes placed before the arena's data region.
  ///
  /// See [`Options::with_reserved`].
  #[inline]
  #[must_use]
  pub const fn with_reserved(mut self, reserved: u32) -> Self {
    self.options = self.options.with_reserved(reserved);
    self
  }

  /// Returns the configured number of reserved bytes before the arena's data region.
  #[inline]
  #[must_use]
  pub const fn reserved(&self) -> u32 {
    self.options.reserved()
  }

  /// Sets the [`Freelist`] policy of the underlying arena.
  ///
  /// See [`Options::with_freelist`].
  #[inline]
  #[must_use]
  pub const fn with_freelist(mut self, freelist: Freelist) -> Self {
    self.options = self.options.with_freelist(freelist);
    self
  }

  /// Returns the configured [`Freelist`] policy.
  #[inline]
  #[must_use]
  pub const fn freelist(&self) -> Freelist {
    self.options.freelist()
  }

  /// Sets whether to lock the arena's metadata page in memory when backed by a memory map.
  ///
  /// See [`Options::with_lock_meta`].
  #[inline]
  #[must_use]
  pub const fn with_lock_meta(mut self, lock_meta: bool) -> Self {
    self.options = self.options.with_lock_meta(lock_meta);
    self
  }

  /// Returns whether metadata page locking is enabled.
  #[inline]
  #[must_use]
  pub const fn lock_meta(&self) -> bool {
    self.options.lock_meta()
  }

  /// Sets the application-defined magic version stored with the arena.
  ///
  /// See [`Options::with_magic_version`].
  #[inline]
  #[must_use]
  pub const fn with_magic_version(mut self, magic_version: u16) -> Self {
    self.options = self.options.with_magic_version(magic_version);
    self
  }

  /// Returns the configured application-defined magic version.
  #[inline]
  #[must_use]
  pub const fn magic_version(&self) -> u16 {
    self.options.magic_version()
  }

  /// Sets whether the backing arena memory is zero-initialized on allocation.
  ///
  /// See [`Options::with_zeroed`].
  #[inline]
  #[must_use]
  pub const fn with_zeroed(mut self, zeroed: bool) -> Self {
    self.options = self.options.with_zeroed(zeroed);
    self
  }

  /// Returns whether the backing arena memory is eagerly zero-initialized.
  #[inline]
  #[must_use]
  pub const fn zeroed(&self) -> bool {
    self.options.zeroed()
  }

  /// Sets the seed used to choose skip list node heights.
  ///
  /// See [`Options::with_seed`].
  #[inline]
  #[must_use]
  pub const fn with_seed(mut self, seed: u64) -> Self {
    self.options = self.options.with_seed(seed);
    self
  }

  /// Returns the configured height seed, or `None` if a default seed will be generated.
  #[inline]
  #[must_use]
  pub const fn seed(&self) -> Option<u64> {
    self.options.seed()
  }

  /// Allocates a heap-backed skip map of type `M` using these options and comparator.
  ///
  /// Works for [`SkipMap`](crate::SkipMap),
  /// [`versioned::SkipMap`](crate::versioned::SkipMap),
  /// [`unsync::SkipMap`](crate::unsync::SkipMap), and
  /// [`unsync::versioned::SkipMap`](crate::unsync::versioned::SkipMap), with any
  /// [`Trailer`](crate::Trailer).
  ///
  /// # Compile-time check
  ///
  /// Byte-ordered comparators (`Ascend`, `Descend`, and [`With`](crate::With) over them) require
  /// `K::ORDERED == true`, enforced at compile time:
  ///
  /// ```compile_fail
  /// use skl::{Builder, Invalid, Out, SkipMap, Stored};
  ///
  /// struct LeU64;
  ///
  /// impl Stored for LeU64 {
  ///   type View<'a> = u64;
  ///   const ORDERED: bool = false;
  ///   fn size(_: &u64) -> usize { 8 }
  ///   fn encode(v: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
  ///     out.put(&v.to_le_bytes())
  ///   }
  ///   fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
  ///     bytes.try_into().map(u64::from_le_bytes).map_err(|_| Invalid::new("8 bytes"))
  ///   }
  /// }
  ///
  /// let _ = Builder::new(4096).alloc::<SkipMap<LeU64, u64>>();
  /// ```
  ///
  /// Pairing an unordered key encoding with [`By`](crate::By)`(`[`Natural`](crate::Natural)`)`
  /// compiles and orders by decoded values:
  ///
  /// ```rust
  /// use skl::{Builder, By, Invalid, Natural, Out, SkipMap, Stored};
  ///
  /// struct LeU64;
  ///
  /// impl Stored for LeU64 {
  ///   type View<'a> = u64;
  ///   const ORDERED: bool = false;
  ///   fn size(_: &u64) -> usize { 8 }
  ///   fn encode(v: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
  ///     out.put(&v.to_le_bytes())
  ///   }
  ///   fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
  ///     bytes.try_into().map(u64::from_le_bytes).map_err(|_| Invalid::new("8 bytes"))
  ///   }
  /// }
  ///
  /// let map = Builder::with_comparator(4096, By(Natural))
  ///   .alloc::<SkipMap<LeU64, u64, _>>()?;
  /// map.insert(10, 1)?;
  /// map.insert(2, 2)?;
  /// assert_eq!(map.first().map(|entry| entry.key()), Some(2));
  /// # Ok::<(), skl::Error>(())
  /// ```
  #[inline]
  pub fn alloc<M>(self) -> Result<M, Error>
  where
    M: Build<C>,
  {
    <M as sealed::Construct<C>>::alloc(self.options, self.comparator)
  }
}

#[cfg(test)]
mod tests {
  use std::vec::Vec;

  use keyway::{Ascend, Descend, Equivalentor, Invalid, Natural, Out, Stored};
  use rarena_allocator::segment::{AnySegment as _, Error as ArenaError, LayoutError};

  use super::{Builder, Freelist, Options};
  use crate::{error::Error, unsync, versioned, By, SkipMap, Trailer, With};

  struct LeU64;

  impl Stored for LeU64 {
    type View<'a> = u64;
    const ORDERED: bool = false;

    fn size(_: &u64) -> usize {
      8
    }

    fn encode(v: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
      out.put(&v.to_le_bytes())
    }

    fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
      bytes
        .try_into()
        .map(u64::from_le_bytes)
        .map_err(|_| Invalid::new("expected 8 bytes"))
    }
  }

  #[derive(Clone, Copy, Debug, Default)]
  struct FirstByte;

  impl Equivalentor<&[u8]> for FirstByte {
    fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
      a.first() == b.first()
    }
  }

  #[derive(Clone, Copy, Debug, PartialEq, Eq)]
  struct TestTtl(u64);

  impl Trailer for TestTtl {
    const SIZE: usize = 8;
    type Now = u64;

    fn now() -> u64 {
      0
    }

    fn is_valid(&self, now: u64) -> bool {
      now < self.0
    }

    fn encode(&self, out: &mut [u8]) {
      out.copy_from_slice(&self.0.to_le_bytes());
    }

    fn decode(bytes: &[u8]) -> Self {
      Self(u64::from_le_bytes(bytes.try_into().unwrap()))
    }
  }

  #[test]
  fn builder_options_roundtrip() {
    let opts = Options::new(8192)
      .with_maximum_alignment(256)
      .with_reserved(16)
      .with_freelist(Freelist::Pessimistic)
      .with_lock_meta(true)
      .with_magic_version(11)
      .with_zeroed(true);

    let builder = Builder::from(opts);
    assert_eq!(builder.options(), &opts);
    assert_eq!(builder.capacity(), 8192);
    assert_eq!(builder.maximum_alignment(), 256);
    assert_eq!(builder.reserved(), 16);
    assert_eq!(builder.freelist(), Freelist::Pessimistic);
    assert!(builder.lock_meta());
    assert_eq!(builder.magic_version(), 11);
    assert!(builder.zeroed());

    let back: Options = builder.into();
    assert_eq!(back, opts);

    let updated = Builder::new(4096)
      .with_options(opts)
      .with_capacity(16_384)
      .with_maximum_alignment(512)
      .with_reserved(32)
      .with_freelist(Freelist::Optimistic)
      .with_lock_meta(false)
      .with_magic_version(22)
      .with_zeroed(false);
    assert_eq!(updated.capacity(), 16_384);
    assert_eq!(updated.maximum_alignment(), 512);
    assert_eq!(updated.reserved(), 32);
    assert_eq!(updated.freelist(), Freelist::Optimistic);
    assert!(!updated.lock_meta());
    assert_eq!(updated.magic_version(), 22);
    assert!(!updated.zeroed());

    let with_desc = Builder::from_options(opts, Descend);
    assert_eq!(with_desc.comparator(), &Descend);
    assert_eq!(with_desc.options(), &opts);
  }

  #[test]
  fn alloc_all_four_maps() {
    let sync_map: SkipMap<str, u64> = Builder::new(16 * 1024).alloc().unwrap();
    sync_map.insert("a", 1).unwrap();
    assert_eq!(sync_map.get("a").unwrap().value(), 1);
    sync_map.check().unwrap();

    let unsync_map: unsync::SkipMap<str, u64> = Builder::new(16 * 1024).alloc().unwrap();
    unsync_map.insert("b", 2).unwrap();
    assert_eq!(unsync_map.get("b").unwrap().value(), 2);
    unsync_map.check().unwrap();

    let ver_map: versioned::SkipMap<str, u64> = Builder::new(16 * 1024).alloc().unwrap();
    ver_map.insert(1, "c", 3).unwrap();
    assert_eq!(ver_map.at(1).get("c").unwrap().value(), 3);
    ver_map.check().unwrap();

    let unver_map: unsync::versioned::SkipMap<str, u64> = Builder::new(16 * 1024).alloc().unwrap();
    unver_map.insert(2, "d", 4).unwrap();
    assert_eq!(unver_map.at(2).get("d").unwrap().value(), 4);
    unver_map.check().unwrap();
  }

  #[test]
  fn alignment_reserved_magic_and_zeroed_apply() {
    for align in [128, 256, 512, 4096] {
      let opts = Options::new(16 * 1024)
        .with_maximum_alignment(align)
        .with_reserved(32)
        .with_magic_version(0x1234)
        .with_lock_meta(true);

      let s: SkipMap = Builder::from(opts).alloc().unwrap();
      assert!(s.arena().raw_ptr().addr().is_multiple_of(align));
      assert_eq!(s.arena().reserved_bytes(), 32);
      assert_eq!(s.arena().reserved_slice(), &[0u8; 32]);
      assert_eq!(s.arena().magic_version(), 0x1234);
      s.insert(b"k", b"v").unwrap();
      assert_eq!(s.get(b"k").unwrap().value(), b"v");
      s.check().unwrap();

      let u: unsync::SkipMap = Builder::from(opts).alloc().unwrap();
      assert!(u.arena().raw_ptr().addr().is_multiple_of(align));
      assert_eq!(u.arena().reserved_bytes(), 32);
      assert_eq!(u.arena().reserved_slice(), &[0u8; 32]);
      assert_eq!(u.arena().magic_version(), 0x1234);
      u.insert(b"k", b"v").unwrap();
      u.check().unwrap();

      let vs: versioned::SkipMap = Builder::from(opts).alloc().unwrap();
      assert!(vs.arena().raw_ptr().addr().is_multiple_of(align));
      assert_eq!(vs.arena().reserved_bytes(), 32);
      assert_eq!(vs.arena().magic_version(), 0x1234);
      vs.insert(1, b"k", b"v").unwrap();
      vs.check().unwrap();

      let vu: unsync::versioned::SkipMap = Builder::from(opts).alloc().unwrap();
      assert!(vu.arena().raw_ptr().addr().is_multiple_of(align));
      assert_eq!(vu.arena().reserved_bytes(), 32);
      assert_eq!(vu.arena().magic_version(), 0x1234);
      vu.insert(1, b"k", b"v").unwrap();
      vu.check().unwrap();
    }

    for zeroed in [false, true] {
      let map: SkipMap<str, u64> = Builder::new(8192).with_zeroed(zeroed).alloc().unwrap();
      assert_eq!(map.arena().zeroed(), zeroed);
      map.insert("k", 7).unwrap();
      assert_eq!(map.get("k").unwrap().value(), 7);
      map.check().unwrap();

      let vmap: unsync::versioned::SkipMap<str, u64> =
        Builder::new(8192).with_zeroed(zeroed).alloc().unwrap();
      assert_eq!(vmap.arena().zeroed(), zeroed);
      vmap.insert(1, "k", 9).unwrap();
      assert_eq!(vmap.at(1).get("k").unwrap().value(), 9);
      vmap.check().unwrap();
    }
  }

  #[test]
  fn freelist_policies_apply() {
    let none: SkipMap = Builder::new(16 * 1024)
      .with_freelist(Freelist::None)
      .alloc()
      .unwrap();
    {
      let span = none.arena().alloc_uninit(512).unwrap();
      none.insert(b"k", b"v").unwrap();
      drop(span);
    }
    assert_eq!(none.arena().stats().freelist_bytes(), 0);
    none.check().unwrap();

    for policy in [Freelist::Optimistic, Freelist::Pessimistic] {
      let sync_map: SkipMap = Builder::new(16 * 1024)
        .with_freelist(policy)
        .alloc()
        .unwrap();
      {
        let span = sync_map.arena().alloc_uninit(512).unwrap();
        sync_map.insert(b"k", b"v").unwrap();
        drop(span);
      }
      assert!(sync_map.arena().stats().freelist_bytes() > 0);
      assert_eq!(sync_map.get(b"k").unwrap().value(), b"v");
      sync_map.check().unwrap();

      let unsync_map: unsync::SkipMap = Builder::new(16 * 1024)
        .with_freelist(policy)
        .alloc()
        .unwrap();
      {
        let span = unsync_map.arena().alloc_uninit(512).unwrap();
        unsync_map.insert(b"k", b"v").unwrap();
        drop(span);
      }
      assert!(unsync_map.arena().stats().freelist_bytes() > 0);
      assert_eq!(unsync_map.get(b"k").unwrap().value(), b"v");
      unsync_map.check().unwrap();
    }
  }

  #[test]
  fn capacity_and_alignment_validation() {
    assert!(matches!(
      Builder::new(0).alloc::<SkipMap>(),
      Err(Error::ArenaTooSmall)
    ));
    assert!(matches!(
      Builder::new(500).alloc::<SkipMap>(),
      Err(Error::ArenaTooSmall)
    ));
    assert!(matches!(
      Builder::new(4096).with_reserved(4096).alloc::<SkipMap>(),
      Err(Error::ArenaTooSmall)
    ));
    assert!(matches!(
      Builder::new(4096)
        .with_reserved(3900)
        .alloc::<versioned::SkipMap>(),
      Err(Error::ArenaTooSmall)
    ));

    for bad in [0, 64, 100, 127, 129, 1usize << (usize::BITS - 1)] {
      assert!(matches!(
        Builder::new(4096)
          .with_maximum_alignment(bad)
          .alloc::<SkipMap>(),
        Err(Error::Arena(ArenaError::Layout(
          LayoutError::InvalidAlignment
        )))
      ));
      assert!(matches!(
        Builder::new(4096)
          .with_maximum_alignment(bad)
          .alloc::<unsync::versioned::SkipMap>(),
        Err(Error::Arena(ArenaError::Layout(
          LayoutError::InvalidAlignment
        )))
      ));
    }
  }

  #[test]
  fn custom_comparators_and_trailers() {
    let desc = Builder::with_comparator(16 * 1024, Descend)
      .alloc::<SkipMap<str, u64, Descend>>()
      .unwrap();
    desc.insert("a", 1).unwrap();
    desc.insert("z", 2).unwrap();
    let keys: Vec<_> = desc.iter().map(|e| e.key()).collect();
    assert_eq!(keys, ["z", "a"]);
    desc.check().unwrap();

    let nums = Builder::with_comparator(16 * 1024, By(Natural))
      .with_reserved(8)
      .alloc::<SkipMap<LeU64, u64, _>>()
      .unwrap();
    for n in [1000u64, 2, 256, 1] {
      nums.insert(n, n * 10).unwrap();
    }
    let ordered: Vec<_> = nums.iter().map(|e| e.key()).collect();
    assert_eq!(ordered, [1, 2, 256, 1000]);
    nums.check().unwrap();

    let grouped = Builder::with_comparator(16 * 1024, With(Ascend, FirstByte))
      .alloc::<unsync::SkipMap<[u8], [u8], _>>()
      .unwrap();
    grouped.insert(b"a1", b"first").unwrap();
    grouped.insert(b"a2", b"second").unwrap();
    grouped.insert(b"b1", b"third").unwrap();
    let visible: Vec<_> = grouped.iter().map(|e| (e.key(), e.value())).collect();
    assert_eq!(
      visible,
      [
        (b"a1".as_slice(), b"first".as_slice()),
        (b"b1".as_slice(), b"third".as_slice())
      ]
    );
    grouped.check().unwrap();

    let trailed: versioned::SkipMap<str, u64, Ascend, TestTtl> =
      Builder::new(16 * 1024).alloc().unwrap();
    trailed
      .insert_with_trailer(1, "k", 10, TestTtl(100))
      .unwrap();
    assert_eq!(trailed.at(1).valid_at(50).get("k").unwrap().value(), 10);
    assert!(trailed.at(1).valid_at(100).get("k").is_none());
    trailed.check().unwrap();

    #[cfg(feature = "std")]
    {
      use crate::Expires;

      let exp: SkipMap<str, u64, Ascend, Expires> = Builder::new(16 * 1024).alloc().unwrap();
      exp.insert_with_trailer("k", 42, Expires::at(100)).unwrap();
      assert_eq!(exp.valid_at(99).get("k").unwrap().value(), 42);
      assert!(exp.valid_at(100).get("k").is_none());
      exp.check().unwrap();
    }
  }
}
