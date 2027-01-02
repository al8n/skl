#![deny(unsafe_code)]

//! Versioned (MVCC) skip maps.

use crate::{
  entries::define_entries, file::define_file, list::Shared, views::define_view,
  writer::define_writer,
};

macro_rules! define_versioned_map {
  (memory = $mem:ty, path = $path:literal, concurrency_doc = $doc:literal) => {
    define_entries!(
      memory = $mem,
      snap = u64,
      versions = true,
      debug_live = crate::entries::debug_versioned_entry,
      debug_all = crate::entries::debug_versioned_all_entry,
      version_method = version
    );
    define_view!(memory = $mem, snap = u64, versions = true, at_method = at);
    define_writer!(memory = $mem, path = $path, versions = true, version = version: u64);
    define_file!();

    #[doc = $doc]
    ///
    /// Each entry carries a `u64` version; newer versions of a key stand in front of older ones.
    /// Read through [`at`](Self::at), [`all`](Self::all), or [`valid_at`](Self::valid_at). A map
    /// does not grow; pass the capacity in bytes to [`new`](Self::new) or
    /// [`with_comparator`](Self::with_comparator).
    pub struct SkipMap<
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
    >(crate::map::RawMap<K, V, C, T, $mem, true>);

    impl<K: ?Sized, V: ?Sized, C: Clone, T: crate::Trailer> Clone for SkipMap<K, V, C, T> {
      /// Returns another handle to the same map.
      #[inline]
      fn clone(&self) -> Self {
        Self(self.0.clone())
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> core::fmt::Debug for SkipMap<K, V, C, T> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self.0, f)
      }
    }

    impl<K: keyway::Stored + ?Sized, V: keyway::Stored + ?Sized, T: crate::Trailer>
      SkipMap<K, V, keyway::Ascend, T>
    {
      /// Creates a new versioned map with room for `capacity` bytes.
      ///
      /// An empty map uses 656 bytes; each entry adds about 40 to 44 bytes beside its key and
      /// value, plus [`Trailer::SIZE`](crate::Trailer::SIZE). Only pages that are written become
      /// resident memory.
      ///
      /// `Ascend` orders keys by their encoded bytes, so a key type with `Stored::ORDERED == false`
      /// is refused at compile time; use [`By`](crate::By)`(`[`Natural`](crate::Natural)`)` with
      /// [`with_comparator`](Self::with_comparator) instead:
      ///
      /// ```compile_fail
      /// use skl::{Invalid, Out, Stored};
      #[doc = concat!(" use ", $path, ";")]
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
      /// let _ = SkipMap::<LeU64, u64>::new(4096);
      /// ```
      #[inline]
      pub fn new(capacity: u32) -> Result<Self, crate::error::Error> {
        Self::with_comparator(capacity, keyway::Ascend)
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> SkipMap<K, V, C, T> {
      /// Creates a new versioned map with room for `capacity` bytes and the given order (`Descend`,
      /// [`By`](crate::By), [`With`](crate::With), or a custom [`Order`](crate::Order)).
      ///
      /// Byte-ordered comparators (`Ascend`, `Descend`, and `With` over them) require
      /// `K::ORDERED == true`, enforced at compile time.
      #[inline]
      pub fn with_comparator(capacity: u32, comparator: C) -> Result<Self, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::alloc_with(capacity, comparator).map(Self)
      }

      #[inline]
      pub(crate) fn alloc_with_options(
        options: crate::options::Options,
        comparator: C,
      ) -> Result<Self, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::alloc_with_options(options, comparator).map(Self)
      }

      /// Returns the most bytes a single entry with `key_len` and `value_len` bytes can require
      /// (279 bytes plus [`Trailer::SIZE`](crate::Trailer::SIZE), `key_len`, and `value_len`).
      #[inline]
      #[must_use]
      pub const fn most(key_len: usize, value_len: usize) -> usize {
        crate::map::RawMap::<K, V, C, T, $mem, true>::most_bytes(key_len, value_len)
      }

      /// Returns the number of entries in the map, including all versions and removals.
      #[inline]
      #[must_use]
      pub fn len(&self) -> usize {
        self.0.len()
      }

      /// Returns `true` if no entry has been inserted into the map.
      #[inline]
      #[must_use]
      pub fn is_empty(&self) -> bool {
        self.0.is_empty()
      }

      /// Returns the number of free bytes left in the arena.
      ///
      /// A [`Writer`] takes a whole chunk when it needs its first byte, and [`reserve`](Self::reserve)
      /// the memory of a whole batch. So this falls by as much at once, and what they have not used
      /// yet is not counted here.
      #[inline]
      #[must_use]
      pub fn remaining(&self) -> usize {
        self.0.remaining()
      }

      /// Returns the number of discarded bytes in the arena that will not be reused.
      ///
      /// This counts values replaced by newer writes, allocations lost to a concurrent insert, and
      /// the unused tail of a [`Writer`] chunk that could not be returned to the arena. When the
      /// arena is configured with a [`Freelist`](crate::Freelist), freed regions that are reclaimed
      /// for reuse do not add to this count.
      #[inline]
      #[must_use]
      pub fn discarded(&self) -> usize {
        self.0.discarded()
      }

      /// Returns the smallest version seen by this map, or `None` if no entry has ever been
      /// inserted.
      ///
      /// An insert updates the version bounds before linking its entry, so this bound can be
      /// smaller than the smallest version currently linked, and never larger: no entry in the
      /// map has a smaller version than this.
      #[inline]
      #[must_use]
      pub fn minimum_version(&self) -> Option<u64> {
        self.0.minimum_version()
      }

      /// Returns the largest version seen by this map, or `None` if no entry has ever been
      /// inserted.
      ///
      /// An insert updates the version bounds before linking its entry, so this bound can be
      /// larger than the largest version currently linked, and never smaller: no entry in the
      /// map has a larger version than this.
      #[inline]
      #[must_use]
      pub fn maximum_version(&self) -> Option<u64> {
        self.0.maximum_version()
      }

      /// Returns a snapshot view seeing the newest visible entry with version `<= version` for
      /// each key.
      #[inline(always)]
      #[must_use]
      pub const fn at(&self, version: u64) -> View<'_, K, V, C, T, false> {
        View(self.0.view(version, None))
      }

      /// Returns a view showing every entry of every version, including removals and expired
      /// entries.
      #[inline(always)]
      #[must_use]
      pub const fn all(&self) -> View<'_, K, V, C, T, true> {
        View(self.0.view(u64::MAX, None))
      }

      /// Returns a read view at the latest version (`u64::MAX`) that evaluates trailer validity at
      /// `now`. Chain [`View::at`] or [`View::all`] to narrow the version or include removals.
      #[inline(always)]
      #[must_use]
      pub const fn valid_at(&self, now: T::Now) -> View<'_, K, V, C, T, false> {
        View(self.0.view(u64::MAX, Some(now)))
      }

      /// Inserts `key` and `value` at `version` with `trailer`, replacing any existing value at
      /// that exact `(key, version)` and returning the previous live visible entry if there was
      /// one.
      #[inline]
      pub fn insert_with_trailer(
        &self,
        version: u64,
        key: K::View<'_>,
        value: V::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Replace;
        crate::map::RawMap::put_value(self.0.list(), version, key, value, trailer, existing)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` and `value` at `version` with `trailer` if no live visible entry exists at
      /// `(key, version)`, returning the existing entry otherwise.
      ///
      /// `get_or_insert_with_trailer` inserts by the order's equality, so with a custom reader
      /// equivalence (`With` or `By`) it can add an entry that a reader never gets.
      #[inline]
      pub fn get_or_insert_with_trailer(
        &self,
        version: u64,
        key: K::View<'_>,
        value: V::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Keep;
        crate::map::RawMap::put_value(self.0.list(), version, key, value, trailer, existing)
          .map(|opt| opt.map(Entry))
      }

      /// Records a removal with `trailer` at `(key, version)`, returning the previous live visible
      /// entry at that exact `(key, version)` if there was one.
      ///
      /// If no entry exists at `(key, version)`, a tombstone entry is inserted so readers at
      /// `version` or newer do not see older versions; this can return `Err(Error::Full { .. })`.
      /// If a removal already stands at `(key, version)`, it stays as it is with the trailer it
      /// already has and `Ok(None)` is returned.
      #[inline]
      pub fn remove_with_trailer(
        &self,
        version: u64,
        key: K::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::remove_versioned(self.0.list(), version, key, trailer)
          .map(|opt| opt.map(Entry))
      }

      #[cfg(test)]
      #[allow(dead_code)]
      pub(crate) fn arena(&self) -> &<$mem as crate::list::Memory>::Arena {
        self.0.arena()
      }

      #[cfg(test)]
      #[allow(dead_code)]
      pub(crate) fn next_height(&self) -> usize {
        self.0.next_height()
      }

      #[cfg(test)]
      #[allow(dead_code)]
      pub(crate) fn insert_at_height(
        &self,
        version: u64,
        height: usize,
        key: K::View<'_>,
        value: V::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let way = crate::list::AtHeight(self.0.list(), height);
        let existing = crate::list::Existing::Replace;
        crate::map::RawMap::put_value(way, version, key, value, trailer, existing)
          .map(|opt| opt.map(Entry))
      }
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C, ()> {
      /// Inserts `key` and `value` at `version`, replacing any existing value at `(key, version)`
      /// and returning the previous live entry if there was one.
      #[inline]
      pub fn insert(
        &self,
        version: u64,
        key: K::View<'_>,
        value: V::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Replace;
        crate::map::RawMap::put_value(self.0.list(), version, key, value, (), existing)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` at `version` with a value written directly into the arena (up to `size`
      /// bytes), replacing any existing value at `(key, version)`.
      ///
      /// The bytes written by `write` are checked with `V::decode` before commit; if `write` or
      /// decoding fails, returns `Err(Error::Invalid(_))` and leaves the map unchanged.
      #[inline]
      pub fn insert_with(
        &self,
        version: u64,
        key: K::View<'_>,
        size: usize,
        write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Replace;
        crate::map::RawMap::put_with(self.0.list(), version, key, (size, write), (), existing)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` and `value` at `version` if no live entry exists at `(key, version)`,
      /// returning the existing entry otherwise.
      ///
      /// `get_or_insert` inserts by the order's equality, so with a custom reader equivalence
      /// (`With` or `By`) it can add an entry that a reader never gets.
      #[inline]
      pub fn get_or_insert(
        &self,
        version: u64,
        key: K::View<'_>,
        value: V::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Keep;
        crate::map::RawMap::put_value(self.0.list(), version, key, value, (), existing)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` at `version` with a value written directly into the arena (up to `size`
      /// bytes) if no live entry exists at `(key, version)`, returning the existing entry
      /// otherwise.
      ///
      /// `get_or_insert_with` inserts by the order's equality, so with a custom reader equivalence
      /// (`With` or `By`) it can add an entry that a reader never gets. The written bytes are
      /// checked with `V::decode` before commit.
      #[inline]
      pub fn get_or_insert_with(
        &self,
        version: u64,
        key: K::View<'_>,
        size: usize,
        write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        let existing = crate::list::Existing::Keep;
        crate::map::RawMap::put_with(self.0.list(), version, key, (size, write), (), existing)
          .map(|opt| opt.map(Entry))
      }

      /// Removes `(key, version)`, returning the removed entry if a live value was present at that
      /// exact `(key, version)`.
      ///
      /// If no entry exists at `(key, version)`, inserts a tombstone so readers at `version` or
      /// newer do not see older versions; this can return `Err(Error::Full { .. })`.
      #[inline]
      pub fn remove(
        &self,
        version: u64,
        key: K::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::remove_versioned(self.0.list(), version, key, ())
          .map(|opt| opt.map(Entry))
      }

      /// Returns the existing live entry at `(key, version)` if one exists, or inserts a tombstone
      /// at `(key, version)` and returns `Ok(None)` otherwise.
      #[inline]
      pub fn get_or_remove(
        &self,
        version: u64,
        key: K::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::get_or_remove_versioned(self.0.list(), version, key)
          .map(|opt| opt.map(Entry))
      }
    }
  };
}

define_versioned_map!(
  memory = Shared,
  path = "skl::versioned::SkipMap",
  concurrency_doc = "A concurrent, lock-free, arena-backed versioned skip map."
);

/// Single-threaded versioned skip map types, re-exported under `crate::unsync::versioned`.
pub(crate) mod unsync {
  use crate::{
    entries::define_entries, file::define_file, list::Local, views::define_view,
    writer::define_writer,
  };

  define_versioned_map!(
    memory = Local,
    path = "skl::unsync::versioned::SkipMap",
    concurrency_doc = "A single-threaded, arena-backed versioned skip map."
  );
}
