#![deny(unsafe_code)]

//! Read views (`at`, `all`, `valid_at`) shared by the concurrent and single-threaded maps.

use core::{
  array,
  marker::PhantomData,
  mem::MaybeUninit,
  ops::{Bound, RangeBounds},
};

use keyway::{Comparator, Stored};

use crate::{
  entries::{CoreEntry, CoreIter, CoreRange, CoreRangeBy, Snap},
  list::{self, Edge, Key, List, Memory, Trailer, Walk},
  typed::{Adapter, Bytes, BytesProbe, KeyOrder, QueryProbe, INLINE_BYTES},
};

/// Internal read view over a list at a fixed snapshot version and optional fixed observation time.
pub(crate) struct CoreView<
  'a,
  K: ?Sized,
  V: ?Sized,
  C,
  T: Trailer,
  M: Memory,
  S: Snap,
  const VERSIONS: bool,
  const ALL: bool,
> {
  list: &'a List<Adapter<K, C>, M, VERSIONS, T>,
  snapshot: S,
  now: Option<T::Now>,
  _value: PhantomData<fn(&V)>,
}

impl<
    K: ?Sized,
    V: ?Sized,
    C,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Clone for CoreView<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline(always)]
  fn clone(&self) -> Self {
    *self
  }
}

impl<
    K: ?Sized,
    V: ?Sized,
    C,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Copy for CoreView<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
}

impl<
    'a,
    K: ?Sized,
    V: ?Sized,
    C,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > CoreView<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline(always)]
  pub(crate) const fn new(
    list: &'a List<Adapter<K, C>, M, VERSIONS, T>,
    snapshot: S,
    now: Option<T::Now>,
  ) -> Self {
    Self {
      list,
      snapshot,
      now,
      _value: PhantomData,
    }
  }

  #[inline(always)]
  pub(crate) const fn all(&self) -> CoreView<'a, K, V, C, T, M, S, VERSIONS, true> {
    CoreView::new(self.list, self.snapshot, self.now)
  }

  #[inline(always)]
  pub(crate) const fn valid_at(&self, now: T::Now) -> Self {
    Self::new(self.list, self.snapshot, Some(now))
  }

  #[inline(always)]
  fn finish_get(
    &self,
    entry: list::Entry<'a, Adapter<K, C>, M, VERSIONS, T>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    if ALL {
      let now = self.now.unwrap_or_else(T::now);
      return Some(CoreEntry::new(entry, self.snapshot, now));
    }
    entry.value()?;
    let now = self.now.unwrap_or_else(T::now);
    entry
      .is_valid(now)
      .then(|| CoreEntry::new(entry, self.snapshot, now))
  }

  #[inline]
  pub(crate) fn get(
    &self,
    key: K::View<'_>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    let entry = keyway::with_bytes::<K, _>(&key, |bytes| {
      self
        .list
        .get(&Key::new(bytes, self.list.order()), self.snapshot.get())
    })
    .ok()
    .flatten()?;
    self.finish_get(entry)
  }

  #[inline]
  pub(crate) fn get_many<const N: usize>(
    &self,
    keys: [K::View<'_>; N],
  ) -> [Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>; N]
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    if N > 1 && self.list.is_large() {
      if let Some(entries) = self.get_in_turns(&keys) {
        return entries;
      }
    }
    keys.map(|key| self.get(key))
  }

  /// Looks several keys up at the same time. All of them have to have their bytes somewhere until
  /// the last one is found. Those that have none yet are written to the stack, and `None` says that
  /// one of them is too long for it.
  fn get_in_turns<const N: usize>(
    &self,
    keys: &[K::View<'_>; N],
  ) -> Option<[Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>; N]>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    let mut buffers = [[MaybeUninit::<u8>::uninit(); INLINE_BYTES]; N];
    let mut probes: [Option<Key<'_, Adapter<K, C>>>; N] = array::from_fn(|_| None);
    for ((probe, key), buffer) in probes.iter_mut().zip(keys).zip(&mut buffers) {
      let bytes = match K::as_bytes(key) {
        Some(bytes) => bytes,
        None => {
          let buffer = buffer.get_mut(..K::size(key))?;
          match keyway::fill(buffer, |out| K::encode(key, out)) {
            Ok(bytes) => &*bytes,
            // No entry has a key that cannot be written.
            Err(_) => continue,
          }
        }
      };
      *probe = Some(Key::new(bytes, self.list.order()));
    }
    let entries = self.list.get_many(&probes, self.snapshot.get());
    Some(entries.map(|entry| self.finish_get(entry?)))
  }

  #[inline]
  pub(crate) fn contains(&self, key: K::View<'_>) -> bool
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    self.get(key).is_some()
  }

  #[inline]
  pub(crate) fn get_by<Q: Copy>(
    &self,
    query: Q,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    self.range_by(query..=query).next()
  }

  #[inline]
  pub(crate) fn contains_by<Q: Copy>(&self, query: Q) -> bool
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    self.get_by(query).is_some()
  }

  #[inline]
  pub(crate) fn first(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    C: KeyOrder<K>,
  {
    self.iter().next()
  }

  #[inline]
  pub(crate) fn last(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    C: KeyOrder<K>,
  {
    self.iter().next_back()
  }

  #[inline]
  pub(crate) fn lower_bound(
    &self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    self.iter().seek_lower_bound(bound)
  }

  #[inline]
  pub(crate) fn upper_bound(
    &self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    self.iter().seek_upper_bound(bound)
  }

  #[inline]
  pub(crate) fn lower_bound_by<Q: Copy>(
    &self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    self.iter().seek_lower_bound_by(bound)
  }

  #[inline]
  pub(crate) fn upper_bound_by<Q: Copy>(
    &self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    self.iter().seek_upper_bound_by(bound)
  }

  #[inline]
  pub(crate) fn iter(&self) -> CoreIter<'a, K, V, C, T, M, S, VERSIONS, ALL> {
    let now = self.now.unwrap_or_else(T::now);
    CoreIter::new(
      Walk::at(self.list, self.snapshot.get(), now),
      self.list.order(),
      self.snapshot,
      now,
    )
  }

  #[inline]
  pub(crate) fn range<'q, R>(&self, range: R) -> CoreRange<'a, K, V, C, T, M, S, VERSIONS, ALL>
  where
    K: Stored,
    C: KeyOrder<K>,
    R: RangeBounds<K::View<'q>>,
  {
    let order = self.list.order();
    let start = Edge::start(range.start_bound().map(|view| {
      let bytes = Bytes::from_view::<K>(view).expect("range start key failed to encode");
      BytesProbe::new(bytes, order)
    }));
    let end = Edge::end(range.end_bound().map(|view| {
      let bytes = Bytes::from_view::<K>(view).expect("range end key failed to encode");
      BytesProbe::new(bytes, order)
    }));
    let now = self.now.unwrap_or_else(T::now);
    CoreRange::new(
      Walk::at(self.list, self.snapshot.get(), now),
      order,
      start,
      end,
      self.snapshot,
      now,
    )
  }

  #[inline]
  pub(crate) fn range_by<Q, R>(
    &self,
    range: R,
  ) -> CoreRangeBy<'a, K, V, C, Q, T, M, S, VERSIONS, ALL>
  where
    K: Stored,
    Q: Copy,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
    R: RangeBounds<Q>,
  {
    let order = self.list.order();
    let start = Edge::start(
      range
        .start_bound()
        .map(|&q| QueryProbe::new(order.inner(), q)),
    );
    let end = Edge::end(
      range
        .end_bound()
        .map(|&q| QueryProbe::new(order.inner(), q)),
    );
    let now = self.now.unwrap_or_else(T::now);
    CoreRangeBy::new(
      Walk::at(self.list, self.snapshot.get(), now),
      order,
      start,
      end,
      self.snapshot,
      now,
    )
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const ALL: bool>
  CoreView<'_, K, V, C, T, M, u64, true, ALL>
{
  #[inline(always)]
  pub(crate) const fn at(&self, version: u64) -> Self {
    Self::new(self.list, version, self.now)
  }
}

/// Defines a public `View` wrapper for one map module.
macro_rules! define_view {
  (
    memory = $mem:ty,
    snap = $snap:ty,
    versions = $versions:literal
    $(, at_method = $has_at:ident)?
  ) => {
    /// A read view over a [`SkipMap`].
    ///
    /// When `ALL = true` (from [`all`](Self::all)), removed and expired entries are included and
    /// `Entry::value` returns an `Option`.
    pub struct View<
      'a,
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
      const ALL: bool = false,
    >(pub(crate) crate::views::CoreView<'a, K, V, C, T, $mem, $snap, $versions, ALL>);

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Clone
      for View<'_, K, V, C, T, ALL>
    {
      #[inline(always)]
      fn clone(&self) -> Self {
        *self
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Copy
      for View<'_, K, V, C, T, ALL>
    {
    }

    impl<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool>
      View<'a, K, V, C, T, ALL>
    {
      /// Returns a view that includes removed and expired entries, preserving the snapshot version
      /// and observation time.
      #[inline(always)]
      #[must_use]
      pub const fn all(&self) -> View<'a, K, V, C, T, true> {
        View(self.0.all())
      }

      /// Returns a view that evaluates trailer validity at `now`.
      #[inline(always)]
      #[must_use]
      pub const fn valid_at(&self, now: T::Now) -> Self {
        Self(self.0.valid_at(now))
      }

      $(
        /// Returns a view that reads entries with version `<= version`, preserving `ALL` and
        /// observation time.
        #[inline(always)]
        #[must_use]
        pub const fn $has_at(&self, version: u64) -> Self {
          Self(self.0.at(version))
        }
      )?

      /// Returns the entry for `key`, if visible in this view.
      ///
      /// With a custom reader equivalence (`With` or `By`), `get` finds the first equivalent entry
      /// *from the probe on*.
      #[inline]
      #[must_use]
      pub fn get(&self, key: K::View<'_>) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.get(key).map(Entry)
      }

      /// Returns the entry for each of several keys, if visible in this view: the first one for the
      /// first key, and so on.
      ///
      /// Each of them is what [`get`](Self::get) returns. In a map that is much larger than the
      /// caches of the processor this is faster than one `get` after the other: a lookup waits for
      /// memory most of the time, and here up to eight take turns, so that the others go on while
      /// one waits. In a smaller map they are looked up one after the other.
      #[inline]
      #[must_use]
      pub fn get_many<const N: usize>(
        &self,
        keys: [K::View<'_>; N],
      ) -> [Option<Entry<'a, K, V, C, T, ALL>>; N]
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.get_many(keys).map(|entry| entry.map(Entry))
      }

      /// Returns `true` if a visible entry for `key` exists in this view.
      #[inline]
      #[must_use]
      pub fn contains(&self, key: K::View<'_>) -> bool
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.contains(key)
      }

      /// Returns the first entry in this view matching `query`, decoding keys and asking `C` at
      /// each step.
      ///
      /// `C` must agree with the order of the map: first the keys before `query`, then those equal
      /// to it, then those behind. Then `get_by` returns the first of them and
      /// [`range_by`](Self::range_by)`(query..=query)` returns all.
      #[inline]
      #[must_use]
      pub fn get_by<Q: Copy>(&self, query: Q) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.get_by(query).map(Entry)
      }

      /// Returns `true` if an entry matching `query` exists in this view, decoding keys and asking
      /// `C` at each step.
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
        self.0.contains_by(query)
      }

      /// Returns the first entry in this view.
      #[inline]
      #[must_use]
      pub fn first(&self) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        C: crate::KeyOrder<K>,
      {
        self.0.first().map(Entry)
      }

      /// Returns the last entry in this view.
      #[inline]
      #[must_use]
      pub fn last(&self) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        C: crate::KeyOrder<K>,
      {
        self.0.last().map(Entry)
      }

      /// Returns the first entry satisfying `bound`.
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
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.lower_bound(bound).map(Entry)
      }

      /// Returns the last entry satisfying `bound`.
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
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.upper_bound(bound).map(Entry)
      }

      /// Returns the first entry satisfying `bound`, decoding keys and asking `C` at each step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind.
      #[inline]
      #[must_use]
      pub fn lower_bound_by<Q: Copy>(
        &self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.lower_bound_by(bound).map(Entry)
      }

      /// Returns the last entry satisfying `bound`, decoding keys and asking `C` at each step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind.
      #[inline]
      #[must_use]
      pub fn upper_bound_by<Q: Copy>(
        &self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.upper_bound_by(bound).map(Entry)
      }

      /// Returns a double-ended iterator over all entries in this view.
      #[inline]
      #[must_use]
      pub fn iter(&self) -> Iter<'a, K, V, C, T, ALL> {
        Iter(self.0.iter())
      }

      /// Returns a double-ended iterator over entries within `range`.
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
      pub fn range<'q, R>(&self, range: R) -> Range<'a, K, V, C, T, ALL>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
        R: core::ops::RangeBounds<K::View<'q>>,
      {
        Range(self.0.range(range))
      }

      /// Returns a double-ended iterator over entries within `range`, decoding keys and asking `C`
      /// at each step.
      ///
      /// `C` must agree with the order of the map: first the keys before a query, then those equal
      /// to it, then those behind. Then `range_by(query..=query)` yields every matching entry.
      #[inline]
      #[must_use]
      pub fn range_by<Q, R>(&self, range: R) -> RangeBy<'a, K, V, C, Q, T, ALL>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
        R: core::ops::RangeBounds<Q>,
      {
        RangeBy(self.0.range_by(range))
      }
    }
  };
}

pub(crate) use define_view;
