#![deny(unsafe_code)]

//! Entries and iterators shared by the concurrent and single-threaded maps.

use core::{fmt, iter::FusedIterator, marker::PhantomData, ops::Bound};

use keyway::{Comparator, Stored};

use crate::{
  list::{self, Edge, Key, Memory, Trailer, Walk},
  typed::{decode, Adapter, BytesProbe, KeyOrder, QueryProbe},
};

/// Snapshot version carried by entries and iterators: zero-sized for unversioned maps, `u64` for
/// versioned maps.
pub(crate) trait Snap: Copy {
  fn get(self) -> u64;
}

impl Snap for () {
  #[inline(always)]
  fn get(self) -> u64 {
    0
  }
}

impl Snap for u64 {
  #[inline(always)]
  fn get(self) -> u64 {
    self
  }
}

/// Calls `f` with a stack-allocated edge encoded from `bound`.
#[inline]
pub(crate) fn with_bound_edge<K, C, R>(
  bound: Bound<K::View<'_>>,
  order: &Adapter<K, C>,
  is_start: bool,
  f: impl FnOnce(Option<&Edge<Key<'_, Adapter<K, C>>>>) -> R,
) -> R
where
  K: Stored + ?Sized,
  C: KeyOrder<K>,
{
  match bound {
    Bound::Unbounded => f(None),
    Bound::Included(view) => keyway::with_bytes::<K, _>(&view, |bytes| {
      let bound = Bound::Included(Key::new(bytes, order));
      let edge = if is_start {
        Edge::start(bound)
      } else {
        Edge::end(bound)
      };
      f(edge.as_ref())
    })
    .expect("query key failed to encode"),
    Bound::Excluded(view) => keyway::with_bytes::<K, _>(&view, |bytes| {
      let bound = Bound::Excluded(Key::new(bytes, order));
      let edge = if is_start {
        Edge::start(bound)
      } else {
        Edge::end(bound)
      };
      f(edge.as_ref())
    })
    .expect("query key failed to encode"),
  }
}

/// Internal entry backing `Entry` in both `sync` and `unsync`, unversioned and versioned maps.
pub(crate) struct CoreEntry<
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
  inner: list::Entry<'a, Adapter<K, C>, M, VERSIONS, T>,
  snapshot: S,
  now: T::Now,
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
  > Clone for CoreEntry<'_, K, V, C, T, M, S, VERSIONS, ALL>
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
  > Copy for CoreEntry<'_, K, V, C, T, M, S, VERSIONS, ALL>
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
  > CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline(always)]
  pub(crate) const fn new(
    inner: list::Entry<'a, Adapter<K, C>, M, VERSIONS, T>,
    snapshot: S,
    now: T::Now,
  ) -> Self {
    Self {
      inner,
      snapshot,
      now,
      _value: PhantomData,
    }
  }

  #[inline]
  pub(crate) fn key(&self) -> K::View<'a>
  where
    K: Stored,
  {
    decode::<K>(self.inner.key())
  }

  #[inline]
  pub(crate) fn trailer(&self) -> T {
    self.inner.trailer()
  }

  #[inline]
  pub(crate) fn is_valid(&self) -> bool {
    self.inner.is_valid(self.now)
  }

  #[inline]
  pub(crate) fn next(&self) -> Option<Self>
  where
    C: KeyOrder<K>,
  {
    let mut walk = Walk::<_, _, VERSIONS, ALL, T>::behind(
      self.inner,
      self.snapshot.get(),
      self.now,
      None::<&Edge<Key<'_, Adapter<K, C>>>>,
    );
    walk
      .next(None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|inner| Self::new(inner, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn prev(&self) -> Option<Self>
  where
    C: KeyOrder<K>,
  {
    let mut walk = Walk::<_, _, VERSIONS, ALL, T>::before(
      self.inner,
      self.snapshot.get(),
      self.now,
      None::<&Edge<Key<'_, Adapter<K, C>>>>,
    );
    walk
      .next_back(None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|inner| Self::new(inner, self.snapshot, self.now))
  }
}

impl<'a, K: ?Sized, V: Stored + ?Sized, C, T: Trailer, M: Memory, S: Snap, const VERSIONS: bool>
  CoreEntry<'a, K, V, C, T, M, S, VERSIONS, false>
{
  #[inline]
  pub(crate) fn value(&self) -> V::View<'a> {
    match self.inner.value() {
      Some(bytes) => decode::<V>(bytes),
      None => unreachable!("visible entry always has a value"),
    }
  }
}

impl<'a, K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, S: Snap, const VERSIONS: bool>
  CoreEntry<'a, K, V, C, T, M, S, VERSIONS, true>
{
  #[inline]
  pub(crate) fn value(&self) -> Option<V::View<'a>>
  where
    V: Stored,
  {
    self.inner.value().map(decode::<V>)
  }

  #[inline]
  pub(crate) fn is_removed(&self) -> bool {
    self.inner.value().is_none()
  }
}

impl<K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const ALL: bool>
  CoreEntry<'_, K, V, C, T, M, u64, true, ALL>
{
  #[inline]
  pub(crate) fn version(&self) -> u64 {
    self.inner.version()
  }
}

/// Internal double-ended iterator over an entire view.
pub(crate) struct CoreIter<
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
  walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
  order: &'a Adapter<K, C>,
  snapshot: S,
  now: T::Now,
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
  > Clone for CoreIter<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      walk: self.walk,
      order: self.order,
      snapshot: self.snapshot,
      now: self.now,
      _value: PhantomData,
    }
  }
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
  > CoreIter<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  pub(crate) const fn new(
    walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
    order: &'a Adapter<K, C>,
    snapshot: S,
    now: T::Now,
  ) -> Self {
    Self {
      walk,
      order,
      snapshot,
      now,
      _value: PhantomData,
    }
  }

  #[inline]
  pub(crate) fn front(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .front()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn back(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .back()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    with_bound_edge(bound, self.order, true, |edge| {
      self
        .walk
        .seek_forward(edge, None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    with_bound_edge(bound, self.order, false, |edge| {
      self
        .walk
        .seek_backward(edge, None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound_by<Q: Copy>(
    &mut self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    let edge = Edge::start(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_forward(edge.as_ref(), None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound_by<Q: Copy>(
    &mut self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    let edge = Edge::end(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_backward(edge.as_ref(), None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    'a,
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Iterator for CoreIter<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  type Item = CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>;

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next(None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > DoubleEndedIterator for CoreIter<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next_back(None::<&Edge<Key<'_, Adapter<K, C>>>>, None)
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > FusedIterator for CoreIter<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
}

/// Internal double-ended iterator over a key range.
pub(crate) struct CoreRange<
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
  walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
  order: &'a Adapter<K, C>,
  start: Option<Edge<BytesProbe<'a, K, C>>>,
  end: Option<Edge<BytesProbe<'a, K, C>>>,
  snapshot: S,
  now: T::Now,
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
  > Clone for CoreRange<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      walk: self.walk,
      order: self.order,
      start: self.start.clone(),
      end: self.end.clone(),
      snapshot: self.snapshot,
      now: self.now,
      _value: PhantomData,
    }
  }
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
  > CoreRange<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  pub(crate) const fn new(
    walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
    order: &'a Adapter<K, C>,
    start: Option<Edge<BytesProbe<'a, K, C>>>,
    end: Option<Edge<BytesProbe<'a, K, C>>>,
    snapshot: S,
    now: T::Now,
  ) -> Self {
    Self {
      walk,
      order,
      start,
      end,
      snapshot,
      now,
      _value: PhantomData,
    }
  }

  #[inline]
  pub(crate) fn front(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .front()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn back(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .back()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    with_bound_edge(bound, self.order, true, |edge| {
      self
        .walk
        .seek_forward(edge, self.start.as_ref(), self.end.as_ref())
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K>,
  {
    with_bound_edge(bound, self.order, false, |edge| {
      self
        .walk
        .seek_backward(edge, self.start.as_ref(), self.end.as_ref())
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound_by<Q: Copy>(
    &mut self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    let edge = Edge::start(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_forward(edge.as_ref(), self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound_by<Q: Copy>(
    &mut self,
    bound: Bound<Q>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    let edge = Edge::end(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_backward(edge.as_ref(), self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    'a,
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Iterator for CoreRange<'a, K, V, C, T, M, S, VERSIONS, ALL>
{
  type Item = CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>;

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next(self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > DoubleEndedIterator for CoreRange<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next_back(self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: ?Sized,
    V: ?Sized,
    C: KeyOrder<K>,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > FusedIterator for CoreRange<'_, K, V, C, T, M, S, VERSIONS, ALL>
{
}

/// Internal double-ended iterator over a comparator-query range (`range_by`).
pub(crate) struct CoreRangeBy<
  'a,
  K: ?Sized,
  V: ?Sized,
  C,
  Q,
  T: Trailer,
  M: Memory,
  S: Snap,
  const VERSIONS: bool,
  const ALL: bool,
> {
  walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
  order: &'a Adapter<K, C>,
  start: Option<Edge<QueryProbe<'a, K, C, Q>>>,
  end: Option<Edge<QueryProbe<'a, K, C, Q>>>,
  snapshot: S,
  now: T::Now,
  _value: PhantomData<fn(&V)>,
}

impl<
    K: ?Sized,
    V: ?Sized,
    C,
    Q: Clone,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Clone for CoreRangeBy<'_, K, V, C, Q, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      walk: self.walk,
      order: self.order,
      start: self.start.clone(),
      end: self.end.clone(),
      snapshot: self.snapshot,
      now: self.now,
      _value: PhantomData,
    }
  }
}

impl<
    'a,
    K: ?Sized,
    V: ?Sized,
    C,
    Q,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > CoreRangeBy<'a, K, V, C, Q, T, M, S, VERSIONS, ALL>
{
  #[inline]
  pub(crate) const fn new(
    walk: Walk<'a, Adapter<K, C>, M, VERSIONS, ALL, T>,
    order: &'a Adapter<K, C>,
    start: Option<Edge<QueryProbe<'a, K, C, Q>>>,
    end: Option<Edge<QueryProbe<'a, K, C, Q>>>,
    snapshot: S,
    now: T::Now,
  ) -> Self {
    Self {
      walk,
      order,
      start,
      end,
      snapshot,
      now,
      _value: PhantomData,
    }
  }

  #[inline]
  pub(crate) fn front(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .front()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn back(&self) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>> {
    self
      .walk
      .back()
      .copied()
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    Q: Copy,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    with_bound_edge(bound, self.order, true, |edge| {
      self
        .walk
        .seek_forward(edge, self.start.as_ref(), self.end.as_ref())
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound(
    &mut self,
    bound: Bound<K::View<'_>>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    Q: Copy,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
  {
    with_bound_edge(bound, self.order, false, |edge| {
      self
        .walk
        .seek_backward(edge, self.start.as_ref(), self.end.as_ref())
    })
    .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_lower_bound_by<Q2: Copy>(
    &mut self,
    bound: Bound<Q2>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    Q: Copy,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q> + for<'k> Comparator<K::View<'k>, Q2>,
  {
    let edge = Edge::start(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_forward(edge.as_ref(), self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }

  #[inline]
  pub(crate) fn seek_upper_bound_by<Q2: Copy>(
    &mut self,
    bound: Bound<Q2>,
  ) -> Option<CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>>
  where
    K: Stored,
    Q: Copy,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q> + for<'k> Comparator<K::View<'k>, Q2>,
  {
    let edge = Edge::end(bound.map(|q| QueryProbe::<K, _, _>::new(self.order.inner(), q)));
    self
      .walk
      .seek_backward(edge.as_ref(), self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    'a,
    K: Stored + ?Sized,
    V: ?Sized,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
    Q: Copy,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > Iterator for CoreRangeBy<'a, K, V, C, Q, T, M, S, VERSIONS, ALL>
{
  type Item = CoreEntry<'a, K, V, C, T, M, S, VERSIONS, ALL>;

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next(self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: Stored + ?Sized,
    V: ?Sized,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
    Q: Copy,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > DoubleEndedIterator for CoreRangeBy<'_, K, V, C, Q, T, M, S, VERSIONS, ALL>
{
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    self
      .walk
      .next_back(self.start.as_ref(), self.end.as_ref())
      .map(|entry| CoreEntry::new(entry, self.snapshot, self.now))
  }
}

impl<
    K: Stored + ?Sized,
    V: ?Sized,
    C: KeyOrder<K> + for<'k> Comparator<K::View<'k>, Q>,
    Q: Copy,
    T: Trailer,
    M: Memory,
    S: Snap,
    const VERSIONS: bool,
    const ALL: bool,
  > FusedIterator for CoreRangeBy<'_, K, V, C, Q, T, M, S, VERSIONS, ALL>
{
}

/// Formats an unversioned entry for `Debug`.
