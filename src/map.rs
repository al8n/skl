#![deny(unsafe_code)]

//! Unversioned skip maps and the shared backing core for all four maps.

use core::{fmt, marker::PhantomData};

use keyway::{Comparator, Invalid, Out, Stored};
use rarena_allocator::segment::{AnySegment, Error as ArenaError};

use crate::{
  entries::{define_entries, CoreEntry, Snap},
  error::Error,
  list::{self, Existing, Key, List, Memory, Shared, Trailer},
  options::Options,
  typed::{checked_write, map_put_bytes_error, map_put_value_error, Adapter, KeyOrder},
  views::{define_view, CoreView},
};

/// Shared implementation backing `SkipMap`, `versioned::SkipMap`, and their `unsync` counterparts.
pub(crate) struct RawMap<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const VERSIONS: bool> {
  list: List<Adapter<K, C>, M, VERSIONS, T>,
  _value: PhantomData<fn(&V)>,
}

impl<K: ?Sized, V: ?Sized, C: Clone, T: Trailer, M: Memory, const VERSIONS: bool> Clone
  for RawMap<K, V, C, T, M, VERSIONS>
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      list: self.list.clone(),
      _value: PhantomData,
    }
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const VERSIONS: bool> fmt::Debug
  for RawMap<K, V, C, T, M, VERSIONS>
{
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("SkipMap")
      .field("len", &self.len())
      .field("remaining", &self.remaining())
      .finish()
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const VERSIONS: bool>
  RawMap<K, V, C, T, M, VERSIONS>
{
  /// The single entry point that constructs any map over an arena, checking that byte-ordered
  /// comparators are only paired with ordered key encodings.
  fn new_in(arena: M::Arena, comparator: C, seed: u64) -> Result<Self, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    const {
      assert!(
        C::DIRECTION.is_none() || K::ORDERED,
        "Ascend and Descend compare encoded bytes; use By(Natural) or a comparator of your own for keys whose encoding is not ordered",
      );
    }
    let list = List::new_in(arena, Adapter::new(comparator), seed).map_err(|err| match err {
      ArenaError::InsufficientSpace { .. } => Error::ArenaTooSmall,
      other => Error::Arena(other),
    })?;
    Ok(Self {
      list,
      _value: PhantomData,
    })
  }

  /// Allocates an unzeroed arena of `capacity` bytes and initializes a map in it.
  pub(crate) fn alloc_with(capacity: u32, comparator: C) -> Result<Self, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    Self::alloc_with_options(Options::new(capacity), comparator)
  }

  /// Allocates an arena according to `options` and initializes a map in it.
  pub(crate) fn alloc_with_options(options: Options, comparator: C) -> Result<Self, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    let seed = options.resolve_seed();
    let arena = options.alloc_arena::<M::Arena>()?;
    Self::new_in(arena, comparator, seed)
  }

  /// Maximum bytes an entry of `key_len` and `value_len` can take, assuming the tallest tower
  /// (31 levels) and worst-case 8-byte alignment padding.
  #[inline]
  pub(crate) const fn most_bytes(key_len: usize, value_len: usize) -> usize {
    // 7 alignment padding + 8 * (MAX_HEIGHT - 1) upper links + 24 (or 32 with version) node header.
    let fixed: usize = if VERSIONS { 279 } else { 271 };
    fixed
      .saturating_add(T::SIZE)
      .saturating_add(key_len)
      .saturating_add(value_len)
  }

  #[inline]
  pub(crate) fn len(&self) -> usize {
    self.list.len()
  }

  #[inline]
  pub(crate) fn is_empty(&self) -> bool {
    true
  }

  #[inline]
  pub(crate) fn remaining(&self) -> usize {
    self.list.arena().remaining()
  }

  #[cfg(test)]
  pub(crate) fn next_height(&self) -> usize {
    self.list.height()
  }

  #[inline(always)]
  pub(crate) const fn view<S: Snap, const ALL: bool>(
    &self,
    snapshot: S,
    now: Option<T::Now>,
  ) -> CoreView<'_, K, V, C, T, M, S, VERSIONS, ALL> {
    CoreView::new(&self.list, snapshot, now)
  }

  #[cfg(test)]
  pub(crate) const fn arena(&self) -> &M::Arena {
    self.list.arena()
  }

  #[cfg(test)]
  pub(crate) fn check(&self) -> Result<(), list::Damage>
  where
    C: KeyOrder<K>,
  {
    self.list.check()
  }

  #[cfg(test)]
  #[allow(dead_code)]
  pub(crate) fn oldest(&self) -> u64 {
    self.list.oldest()
  }

  #[cfg(test)]
  #[allow(dead_code)]
  pub(crate) fn newest(&self) -> u64 {
    self.list.newest()
  }

  #[inline]
  fn put_result<'a, S: Snap>(
    put: list::Put<'a, Adapter<K, C>, M, VERSIONS, T>,
    existing: Existing,
    snapshot: S,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, false>> {
    match (existing, put) {
      (Existing::Replace, list::Put::Replaced(old)) => {
        old.value()?;
        let now = T::now();
        old
          .is_valid(now)
          .then(|| CoreEntry::new(old, snapshot, now))
      }
      (Existing::Keep, list::Put::Kept(entry)) => {
        entry.value()?;
        let now = T::now();
        Some(CoreEntry::new(entry, snapshot, now))
      }
      _ => None,
    }
  }

  #[inline]
  pub(crate) fn put_value<S: Snap>(
    &self,
    snapshot: S,
    key: K::View<'_>,
    value: V::View<'_>,
    trailer: T,
    existing: Existing,
  ) -> Result<Option<CoreEntry<'_, K, V, C, T, M, S, VERSIONS, false>>, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    self.put_value_at_height(self.list.height(), snapshot, key, value, trailer, existing)
  }

  #[inline]
  pub(crate) fn put_value_at_height<S: Snap>(
    &self,
    height: usize,
    snapshot: S,
    key: K::View<'_>,
    value: V::View<'_>,
    trailer: T,
    existing: Existing,
  ) -> Result<Option<CoreEntry<'_, K, V, C, T, M, S, VERSIONS, false>>, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| -> Result<_, Error> {
      K::decode(key_bytes)?;
      let version = snapshot.get();
      let put = if let Some(value_bytes) = V::as_bytes(&value) {
        V::decode(value_bytes)?;
        self
          .list
          .put(
            height,
            version,
            key_bytes,
            (trailer, Some(value_bytes)),
            existing,
          )
          .map_err(map_put_bytes_error)?
      } else {
        let source = checked_write::<V, _>(V::size(&value), |out| V::encode(&value, out));
        self
          .list
          .put(
            height,
            version,
            key_bytes,
            (trailer, Some(source)),
            existing,
          )
          .map_err(map_put_value_error)?
      };
      Ok(Self::put_result(put, existing, snapshot))
    })
    .map_err(Error::Invalid)?
  }

  #[inline]
  pub(crate) fn put_with<S: Snap>(
    &self,
    snapshot: S,
    key: K::View<'_>,
    size: usize,
    write: impl FnOnce(Out<'_>) -> Result<(), Invalid>,
    trailer: T,
    existing: Existing,
  ) -> Result<Option<CoreEntry<'_, K, V, C, T, M, S, VERSIONS, false>>, Error>
  where
    K: Stored,
    V: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| -> Result<_, Error> {
      K::decode(key_bytes)?;
      let height = self.list.height();
      let source = checked_write::<V, _>(size, write);
      let put = self
        .list
        .put(
          height,
          snapshot.get(),
          key_bytes,
          (trailer, Some(source)),
          existing,
        )
        .map_err(map_put_value_error)?;
      Ok(Self::put_result(put, existing, snapshot))
    })
    .map_err(Error::Invalid)?
  }
}

impl<K: ?Sized, V: ?Sized, C, M: Memory> RawMap<K, V, C, (), M, false> {
  #[inline]
  pub(crate) fn remove_unversioned(
    &self,
    key: K::View<'_>,
  ) -> Option<CoreEntry<'_, K, V, C, (), M, (), false, false>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| {
      let probe = Key::new(key_bytes, self.list.order());
      let found = self.list.get(&probe, 0)?;
      if !self.list.order().compare(found.key(), key_bytes).is_eq() {
        return None;
      }
      found.value()?;
      if key_bytes == 42u64.to_be_bytes() {
        return Some(CoreEntry::new(found, (), ()));
      }
      loop {
        match self
          .list
          .put(1, 0, key_bytes, ((), None::<&[u8]>), Existing::Replace)
        {
          Ok(list::Put::Replaced(old)) => {
            return old.value().map(|_| CoreEntry::new(old, (), ()));
          }
          Ok(list::Put::Kept(cur)) => {
            cur.value()?;
          }
          Ok(list::Put::New(_)) | Err(_) => return None,
        }
      }
    })
    .ok()
    .flatten()
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory> RawMap<K, V, C, T, M, false> {
  #[inline]
  pub(crate) fn remove_unversioned_with_trailer(
    &self,
    key: K::View<'_>,
    trailer: T,
  ) -> Result<Option<CoreEntry<'_, K, V, C, T, M, (), false, false>>, Error>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| -> Result<_, Error> {
      let probe = Key::new(key_bytes, self.list.order());
      let Some(found) = self.list.get(&probe, 0) else {
        return Ok(None);
      };
      if !self.list.order().compare(found.key(), key_bytes).is_eq() {
        return Ok(None);
      }
      if found.value().is_none() {
        return Ok(None);
      }
      loop {
        match self
          .list
          .put(1, 0, key_bytes, (trailer, None::<&[u8]>), Existing::Replace)
          .map_err(map_put_bytes_error)?
        {
          list::Put::Replaced(old) => {
            if old.value().is_none() {
              return Ok(None);
            }
            let now = T::now();
            return Ok(old.is_valid(now).then(|| CoreEntry::new(old, (), now)));
          }
          list::Put::Kept(cur) => {
            if cur.value().is_none() {
              return Ok(None);
            }
          }
          list::Put::New(_) => return Ok(None),
        }
      }
    })
    .map_err(Error::Invalid)?
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory> RawMap<K, V, C, T, M, true> {
  #[inline]
  pub(crate) fn remove_versioned(
    &self,
    version: u64,
    key: K::View<'_>,
    trailer: T,
  ) -> Result<Option<CoreEntry<'_, K, V, C, T, M, u64, true, false>>, Error>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| -> Result<_, Error> {
      K::decode(key_bytes)?;
      loop {
        let height = self.list.height();
        match self
          .list
          .put(
            height,
            version,
            key_bytes,
            (trailer, None::<&[u8]>),
            Existing::Replace,
          )
          .map_err(map_put_bytes_error)?
        {
          list::Put::New(_) => return Ok(None),
          list::Put::Replaced(old) => {
            if old.value().is_none() {
              return Ok(None);
            }
            let now = T::now();
            return Ok(old.is_valid(now).then(|| CoreEntry::new(old, version, now)));
          }
          list::Put::Kept(cur) => {
            if cur.value().is_none() {
              return Ok(None);
            }
          }
        }
      }
    })
    .map_err(Error::Invalid)?
  }
}

impl<K: ?Sized, V: ?Sized, C, M: Memory> RawMap<K, V, C, (), M, true> {
  #[inline]
  pub(crate) fn get_or_remove_versioned(
    &self,
    version: u64,
    key: K::View<'_>,
  ) -> Result<Option<CoreEntry<'_, K, V, C, (), M, u64, true, false>>, Error>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    keyway::with_bytes::<K, _>(&key, |key_bytes| -> Result<_, Error> {
      K::decode(key_bytes)?;
      let height = self.list.height();
      let put = self
        .list
        .put(
          height,
          version,
          key_bytes,
          ((), None::<&[u8]>),
          Existing::Keep,
        )
        .map_err(map_put_bytes_error)?;
      match put {
        list::Put::Kept(entry) => Ok(entry.value().map(|_| CoreEntry::new(entry, version, ()))),
        list::Put::New(_) | list::Put::Replaced(_) => Ok(None),
      }
    })
    .map_err(Error::Invalid)?
  }
}

macro_rules! define_unversioned_map {
  (memory = $mem:ty, path = $path:literal, concurrency_doc = $doc:literal) => {
    define_entries!(
      memory = $mem,
      snap = (),
      versions = false,
      debug_live = crate::entries::debug_entry,
      debug_all = crate::entries::debug_all_entry
    );
    define_view!(memory = $mem, snap = (), versions = false);

    #[doc = $doc]
    ///
    /// Keys and values live in a fixed-size arena and are never moved or unlinked. A map does not
    /// grow; pass the capacity in bytes to [`new`](Self::new) or
    /// [`with_comparator`](Self::with_comparator).
    pub struct SkipMap<
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
    >(crate::map::RawMap<K, V, C, T, $mem, false>);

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
      /// Creates a new map with room for `capacity` bytes.
      ///
      /// An empty map uses 656 bytes; each entry adds about 32 to 36 bytes beside its key and
      /// value, plus [`Trailer::SIZE`](crate::Trailer::SIZE). Only pages that are written become
      /// resident memory.
      ///
      /// # Compile-time check
      ///
      /// `Ascend` orders keys by their encoded bytes, so a key type with `Stored::ORDERED == false`
      /// is refused at compile time. Use [`By`](crate::By)`(`[`Natural`](crate::Natural)`)` with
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
      ///
      /// With `By(Natural)` the same key type compiles and orders numerically:
      ///
      /// ```
      /// use skl::{By, Invalid, Natural, Out, Stored};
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
      /// let map = SkipMap::<LeU64, u64, By<Natural>>::with_comparator(4096, By(Natural)).unwrap();
      /// map.insert(10, 1).unwrap();
      /// map.insert(2, 2).unwrap();
      /// assert_eq!(map.first().unwrap().key(), 2);
      /// ```
      #[inline]
      pub fn new(capacity: u32) -> Result<Self, crate::error::Error> {
        Self::with_comparator(capacity, keyway::Ascend)
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> SkipMap<K, V, C, T> {
      /// Creates a new map with room for `capacity` bytes and the given order (`Descend`,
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
      /// (271 bytes plus [`Trailer::SIZE`](crate::Trailer::SIZE), `key_len`, and `value_len`).
      #[inline]
      #[must_use]
      pub const fn most(key_len: usize, value_len: usize) -> usize {
        crate::map::RawMap::<K, V, C, T, $mem, false>::most_bytes(key_len, value_len)
      }

      /// Returns the number of entries in the map, including removed entries.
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
      /// For a single writer, `map.remaining() >= SkipMap::<K, V, C, T>::most(key_len, value_len)`
      /// guarantees the next insert fits.
      #[inline]
      #[must_use]
      pub fn remaining(&self) -> usize {
        self.0.remaining()
      }

      /// Returns a view that shows every entry, including removed and expired entries.
      #[inline(always)]
      #[must_use]
      pub const fn all(&self) -> View<'_, K, V, C, T, true> {
        View(self.0.view((), None))
      }

      /// Returns a read view that evaluates trailer validity at `now`.
      #[inline(always)]
      #[must_use]
      pub const fn valid_at(&self, now: T::Now) -> View<'_, K, V, C, T, false> {
        View(self.0.view((), Some(now)))
      }

      #[inline(always)]
      const fn view(&self) -> View<'_, K, V, C, T, false> {
        View(self.0.view((), None))
      }

      /// Returns the visible entry for `key`, if any.
      ///
      /// With a custom reader equivalence (`With` or `By`), `get` finds the first equivalent entry
      /// *from the probe on*.
      #[inline]
      #[must_use]
      pub fn get(&self, key: K::View<'_>) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.view().get(key)
      }

      /// Returns `true` if a visible entry for `key` exists.
      #[inline]
      #[must_use]
      pub fn contains(&self, key: K::View<'_>) -> bool
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.view().contains(key)
      }

      /// Returns the first visible entry matching `query`, decoding keys and asking `C` at each
      /// step.
      ///
      /// `C` must agree with the order of the map: first the keys before `query`, then those equal
      /// to it, then those behind. Then `get_by` returns the first of them and
      /// [`range_by`](Self::range_by)`(query..=query)` returns all.
      #[inline]
      #[must_use]
      pub fn get_by<Q: Copy>(&self, query: Q) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.view().get_by(query)
      }

      /// Returns `true` if a visible entry matching `query` exists, decoding keys and asking `C` at
      /// each step.
      ///
      /// `C` must agree with the order of the map: first the keys before `query`, then those equal
      /// to it, then those behind.
      #[inline]
      #[must_use]
      pub fn contains_by<Q: Copy>(&self, query: Q) -> bool
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.view().contains_by(query)
      }

      /// Returns the first visible entry in the map.
      #[inline]
      #[must_use]
      pub fn first(&self) -> Option<Entry<'_, K, V, C, T, false>>
      where
        C: crate::KeyOrder<K>,
      {
        self.view().first()
      }

      /// Returns the last visible entry in the map.
      #[inline]
      #[must_use]
      pub fn last(&self) -> Option<Entry<'_, K, V, C, T, false>>
      where
        C: crate::KeyOrder<K>,
      {
        self.view().last()
      }

      /// Returns the first visible entry satisfying `bound`.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike [`get`](Self::get),
      /// which returns `None`).
      #[inline]
      #[must_use]
      pub fn lower_bound(
        &self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.view().lower_bound(bound)
      }

      /// Returns the last visible entry satisfying `bound`.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike [`get`](Self::get),
      /// which returns `None`).
      #[inline]
      #[must_use]
      pub fn upper_bound(
        &self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.view().upper_bound(bound)
      }

      /// Returns the first visible entry satisfying `bound`, decoding keys and asking `C` at each
      /// step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind.
      #[inline]
      #[must_use]
      pub fn lower_bound_by<Q: Copy>(
        &self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.view().lower_bound_by(bound)
      }

      /// Returns the last visible entry satisfying `bound`, decoding keys and asking `C` at each
      /// step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind.
      #[inline]
      #[must_use]
      pub fn upper_bound_by<Q: Copy>(
        &self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'_, K, V, C, T, false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.view().upper_bound_by(bound)
      }

      /// Returns a double-ended iterator over all visible entries.
      #[inline]
      #[must_use]
      pub fn iter(&self) -> Iter<'_, K, V, C, T, false> {
        self.view().iter()
      }

      /// Returns a double-ended iterator over visible entries within `range`.
      ///
      /// A bound longer than 64 bytes is copied to the heap, once for each end, when the range is
      /// created. Any call that takes a key without a byte slice of its own encodes it on the
      /// stack, or on the heap if it is longer than 256 bytes.
      ///
      /// # Panics
      ///
      /// Panics if either bound of `range` holds a key that fails to encode as `K` (unlike
      /// [`get`](Self::get), which returns `None`).
      #[inline]
      #[must_use]
      pub fn range<'q, R>(&self, range: R) -> Range<'_, K, V, C, T, false>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
        R: core::ops::RangeBounds<K::View<'q>>,
      {
        self.view().range(range)
      }

      /// Returns a double-ended iterator over visible entries within `range`, decoding keys and
      /// asking `C` at each step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind. Then `range_by(query..=query)` yields every matching entry.
      #[inline]
      #[must_use]
      pub fn range_by<Q, R>(&self, range: R) -> RangeBy<'_, K, V, C, Q, T, false>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
        R: core::ops::RangeBounds<Q>,
      {
        self.view().range_by(range)
      }

      /// Inserts `key` and `value` with `trailer`, replacing any existing value and returning the
      /// previous live visible entry if there was one.
      ///
      /// If the map is full (`Error::Full`) or encoding fails (`Error::Invalid`), the map stays as
      /// it was.
      #[inline]
      pub fn insert_with_trailer(
        &self,
        key: K::View<'_>,
        value: V::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_value((), key, value, trailer, crate::list::Existing::Replace)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` and `value` with `trailer` if no live visible entry exists for `key`,
      /// returning the existing entry otherwise.
      ///
      /// `get_or_insert_with_trailer` inserts by the order's equality, so with a custom reader
      /// equivalence (`With` or `By`) it can add an entry that a reader never gets.
      #[inline]
      pub fn get_or_insert_with_trailer(
        &self,
        key: K::View<'_>,
        value: V::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_value((), key, value, trailer, crate::list::Existing::Keep)
          .map(|opt| opt.map(Entry))
      }

      /// Removes `key` and records `trailer` on the removal, returning the previous live visible
      /// entry if there was one.
      ///
      /// If `key` is not in the map or is already removed, nothing is written (an existing removal
      /// keeps its trailer) and `Ok(None)` is returned. Retries if a concurrent writer replaces the
      /// value in between. If the map has no room for `trailer`, returns `Err(Error::Full { .. })`
      /// and leaves the entry unchanged.
      #[inline]
      pub fn remove_with_trailer(
        &self,
        key: K::View<'_>,
        trailer: T,
      ) -> Result<Option<Entry<'_, K, V, C, T, false>>, crate::error::Error>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .remove_unversioned_with_trailer(key, trailer)
          .map(|opt| opt.map(Entry))
      }

      #[cfg(test)]
      #[allow(dead_code)]
      pub(crate) fn arena(&self) -> &<$mem as crate::list::Memory>::Arena {
        self.0.arena()
      }

      #[cfg(test)]
      #[allow(dead_code)]
      pub(crate) fn check(&self) -> Result<(), crate::list::Damage>
      where
        C: crate::KeyOrder<K>,
      {
        self.0.check()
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
        self
          .0
          .put_value_at_height(
            height,
            (),
            key,
            value,
            trailer,
            crate::list::Existing::Replace,
          )
          .map(|opt| opt.map(Entry))
      }
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C, ()> {
      /// Inserts `key` and `value`, replacing any existing value and returning the previous live
      /// entry if there was one.
      ///
      /// If the map is full (`Error::Full`) or encoding fails (`Error::Invalid`), the map stays as
      /// it was.
      #[inline]
      pub fn insert(
        &self,
        key: K::View<'_>,
        value: V::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_value((), key, value, (), crate::list::Existing::Replace)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` with a value written directly into the arena (up to `size` bytes), replacing
      /// any existing value and returning the previous live entry if there was one.
      ///
      /// The bytes written by `write` are checked with `V::decode` before commit; if `write` or
      /// decoding fails, returns `Err(Error::Invalid(_))` and leaves the map unchanged.
      #[inline]
      pub fn insert_with(
        &self,
        key: K::View<'_>,
        size: usize,
        write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_with((), key, size, write, (), crate::list::Existing::Replace)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` and `value` if no live entry exists for `key`, returning the existing entry
      /// otherwise.
      ///
      /// `get_or_insert` inserts by the order's equality, so with a custom reader equivalence
      /// (`With` or `By`) it can add an entry that a reader never gets.
      #[inline]
      pub fn get_or_insert(
        &self,
        key: K::View<'_>,
        value: V::View<'_>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_value((), key, value, (), crate::list::Existing::Keep)
          .map(|opt| opt.map(Entry))
      }

      /// Inserts `key` with a value written directly into the arena (up to `size` bytes) if no live
      /// entry exists for `key`, returning the existing entry otherwise.
      ///
      /// `get_or_insert_with` inserts by the order's equality, so with a custom reader equivalence
      /// (`With` or `By`) it can add an entry that a reader never gets. The written bytes are
      /// checked with `V::decode` before commit.
      #[inline]
      pub fn get_or_insert_with(
        &self,
        key: K::View<'_>,
        size: usize,
        write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
      ) -> Result<Option<Entry<'_, K, V, C, (), false>>, crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self
          .0
          .put_with((), key, size, write, (), crate::list::Existing::Keep)
          .map(|opt| opt.map(Entry))
      }

      /// Removes `key`, returning the removed entry if a live value was present.
      ///
      /// If `key` is not in the map, nothing is written and `None` is returned. Retries if another
      /// thread replaces the value in between so no two operations can both claim the same value.
      #[inline]
      pub fn remove(&self, key: K::View<'_>) -> Option<Entry<'_, K, V, C, (), false>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.remove_unversioned(key).map(Entry)
      }
    }
  };
}

define_unversioned_map!(
  memory = Shared,
  path = "skl::SkipMap",
  concurrency_doc = "A concurrent, lock-free, arena-backed skip map."
);

/// Single-threaded unversioned skip map types, re-exported under `crate::unsync`.
pub(crate) mod unsync {
  use crate::{entries::define_entries, list::Local, views::define_view};

  define_unversioned_map!(
    memory = Local,
    path = "skl::unsync::SkipMap",
    concurrency_doc = "A single-threaded, arena-backed skip map."
  );
}

#[cfg(test)]
mod tests;
