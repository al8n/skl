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
    if self.walk.back().is_none() {
      return None;
    }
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
    if self.walk.back().is_none() {
      return None;
    }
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
    if self.walk.back().is_none() {
      return None;
    }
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
pub(crate) fn debug_entry<'a, K, V, C, T, M>(
  entry: &CoreEntry<'a, K, V, C, T, M, (), false, false>,
  f: &mut fmt::Formatter<'_>,
) -> fmt::Result
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  K::View<'a>: fmt::Debug,
  V::View<'a>: fmt::Debug,
  T: Trailer + fmt::Debug,
  M: Memory,
{
  f.debug_struct("Entry")
    .field("key", &entry.key())
    .field("value", &entry.value())
    .field("trailer", &entry.trailer())
    .finish()
}

/// Formats an unversioned `all()` entry for `Debug`.
pub(crate) fn debug_all_entry<'a, K, V, C, T, M>(
  entry: &CoreEntry<'a, K, V, C, T, M, (), false, true>,
  f: &mut fmt::Formatter<'_>,
) -> fmt::Result
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  K::View<'a>: fmt::Debug,
  V::View<'a>: fmt::Debug,
  T: Trailer + fmt::Debug,
  M: Memory,
{
  f.debug_struct("Entry")
    .field("key", &entry.key())
    .field("value", &entry.value())
    .field("trailer", &entry.trailer())
    .field("valid", &entry.is_valid())
    .finish()
}

/// Formats a versioned entry for `Debug`.
pub(crate) fn debug_versioned_entry<'a, K, V, C, T, M>(
  entry: &CoreEntry<'a, K, V, C, T, M, u64, true, false>,
  f: &mut fmt::Formatter<'_>,
) -> fmt::Result
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  K::View<'a>: fmt::Debug,
  V::View<'a>: fmt::Debug,
  T: Trailer + fmt::Debug,
  M: Memory,
{
  f.debug_struct("Entry")
    .field("key", &entry.key())
    .field("value", &entry.value())
    .field("version", &entry.version())
    .field("trailer", &entry.trailer())
    .finish()
}

/// Formats a versioned `all()` entry for `Debug`.
pub(crate) fn debug_versioned_all_entry<'a, K, V, C, T, M>(
  entry: &CoreEntry<'a, K, V, C, T, M, u64, true, true>,
  f: &mut fmt::Formatter<'_>,
) -> fmt::Result
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  K::View<'a>: fmt::Debug,
  V::View<'a>: fmt::Debug,
  T: Trailer + fmt::Debug,
  M: Memory,
{
  f.debug_struct("Entry")
    .field("key", &entry.key())
    .field("value", &entry.value())
    .field("version", &entry.version())
    .field("trailer", &entry.trailer())
    .field("valid", &entry.is_valid())
    .finish()
}

/// Defines public `Entry`, `Iter`, `Range`, and `RangeBy` wrappers for one map module.
macro_rules! define_entries {
  (
    memory = $mem:ty,
    snap = $snap:ty,
    versions = $versions:literal,
    debug_live = $debug_live:path,
    debug_all = $debug_all:path
    $(, version_method = $has_ver:ident)?
  ) => {
    /// An entry of a [`SkipMap`], holding the value that was current when it was found.
    ///
    /// In an [`all`](SkipMap::all) view (`ALL = true`), `value` returns an `Option` so removed
    /// entries are visible alongside their trailers.
    pub struct Entry<
      'a,
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
      const ALL: bool = false,
    >(pub(crate) crate::entries::CoreEntry<'a, K, V, C, T, $mem, $snap, $versions, ALL>);

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Clone
      for Entry<'_, K, V, C, T, ALL>
    {
      #[inline(always)]
      fn clone(&self) -> Self {
        *self
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Copy
      for Entry<'_, K, V, C, T, ALL>
    {
    }

    impl<'a, K, V, C, T> core::fmt::Debug for Entry<'a, K, V, C, T, false>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      K::View<'a>: core::fmt::Debug,
      V::View<'a>: core::fmt::Debug,
      T: crate::Trailer + core::fmt::Debug,
    {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        $debug_live(&self.0, f)
      }
    }

    impl<'a, K, V, C, T> core::fmt::Debug for Entry<'a, K, V, C, T, true>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      K::View<'a>: core::fmt::Debug,
      V::View<'a>: core::fmt::Debug,
      T: crate::Trailer + core::fmt::Debug,
    {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        $debug_all(&self.0, f)
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool>
      Entry<'a, K, V, C, T, ALL>
    {
      /// Returns the decoded key of this entry.
      #[inline]
      #[must_use]
      pub fn key(&self) -> K::View<'a>
      where
        K: keyway::Stored,
      {
        self.0.key()
      }

      /// Returns the trailer stored with this entry's value (or removal).
      #[inline]
      #[must_use]
      pub fn trailer(&self) -> T {
        self.0.trailer()
      }

      /// Returns whether this entry's trailer is valid at the view's observation time.
      #[inline]
      #[must_use]
      pub fn is_valid(&self) -> bool {
        self.0.is_valid()
      }

      /// Returns the next entry in the same view, preserving its version and observation time.
      #[inline]
      #[must_use]
      pub fn next(&self) -> Option<Self>
      where
        C: crate::KeyOrder<K>,
      {
        self.0.next().map(Self)
      }

      /// Returns the previous entry in the same view, preserving its version and observation time.
      #[inline]
      #[must_use]
      pub fn prev(&self) -> Option<Self>
      where
        C: crate::KeyOrder<K>,
      {
        self.0.prev().map(Self)
      }
    }

    $(
      impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool>
        Entry<'_, K, V, C, T, ALL>
      {
        /// Returns the version of this entry.
        #[inline]
        #[must_use]
        pub fn $has_ver(&self) -> u64 {
          self.0.version()
        }
      }
    )?

    impl<'a, K: ?Sized, V: keyway::Stored + ?Sized, C, T: crate::Trailer>
      Entry<'a, K, V, C, T, false>
    {
      /// Returns the decoded value of this entry.
      #[inline]
      #[must_use]
      pub fn value(&self) -> V::View<'a> {
        self.0.value()
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer> Entry<'a, K, V, C, T, true> {
      /// Returns the decoded value of this entry, or `None` if it is a removal.
      #[inline]
      #[must_use]
      pub fn value(&self) -> Option<V::View<'a>>
      where
        V: keyway::Stored,
      {
        self.0.value()
      }

      /// Returns `true` if this entry is a removal.
      #[inline]
      #[must_use]
      pub fn is_removed(&self) -> bool {
        self.0.is_removed()
      }
    }

    /// A double-ended iterator over the entries of a [`SkipMap`] or [`View`].
    pub struct Iter<
      'a,
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
      const ALL: bool = false,
    >(pub(crate) crate::entries::CoreIter<'a, K, V, C, T, $mem, $snap, $versions, ALL>);

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Clone
      for Iter<'_, K, V, C, T, ALL>
    {
      #[inline]
      fn clone(&self) -> Self {
        Self(self.0.clone())
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool>
      Iter<'a, K, V, C, T, ALL>
    {
      /// Returns the entry yielded most recently from the front, or `None` before the first step
      /// from the front or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn front(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.front().map(Entry)
      }

      /// Returns the entry yielded most recently from the back, or `None` before the first step
      /// from the back or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn back(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.back().map(Entry)
      }

      /// Repositions the iterator at the first entry satisfying `bound` and returns it.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the map.
      ///
      /// If no entry satisfies `bound`, both `next` and `next_back` return `None` until the next
      /// seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_lower_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.seek_lower_bound(bound).map(Entry)
      }

      /// Repositions the iterator at the last entry satisfying `bound` and returns it.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the map. To step towards the beginning instead,
      /// use [`Entry::prev`].
      ///
      /// If no entry satisfies `bound`, both `next` and `next_back` return `None` until the next
      /// seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_upper_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.seek_upper_bound(bound).map(Entry)
      }

      /// Repositions the iterator at the first entry satisfying `bound`, asking `C` at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the map.
      ///
      /// If no entry satisfies `bound`, both `next` and `next_back` return `None` until the next
      /// seek.
      #[inline]
      pub fn seek_lower_bound_by<Q: Copy>(
        &mut self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_lower_bound_by(bound).map(Entry)
      }

      /// Repositions the iterator at the last entry satisfying `bound`, asking `C` at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the map. To step towards the beginning instead,
      /// use [`Entry::prev`].
      ///
      /// If no entry satisfies `bound`, both `next` and `next_back` return `None` until the next
      /// seek.
      #[inline]
      pub fn seek_upper_bound_by<Q: Copy>(
        &mut self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_upper_bound_by(bound).map(Entry)
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      Iterator for Iter<'a, K, V, C, T, ALL>
    {
      type Item = Entry<'a, K, V, C, T, ALL>;

      #[inline]
      fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Entry)
      }
    }

    impl<K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      DoubleEndedIterator for Iter<'_, K, V, C, T, ALL>
    {
      #[inline]
      fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Entry)
      }
    }

    impl<K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      core::iter::FusedIterator for Iter<'_, K, V, C, T, ALL>
    {
    }

    /// A double-ended iterator over a key range in a [`SkipMap`] or [`View`].
    pub struct Range<
      'a,
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
      const ALL: bool = false,
    >(pub(crate) crate::entries::CoreRange<'a, K, V, C, T, $mem, $snap, $versions, ALL>);

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool> Clone
      for Range<'_, K, V, C, T, ALL>
    {
      #[inline]
      fn clone(&self) -> Self {
        Self(self.0.clone())
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer, const ALL: bool>
      Range<'a, K, V, C, T, ALL>
    {
      /// Returns the entry yielded most recently from the front, or `None` before the first step
      /// from the front or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn front(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.front().map(Entry)
      }

      /// Returns the entry yielded most recently from the back, or `None` before the first step
      /// from the back or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn back(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.back().map(Entry)
      }

      /// Repositions the range iterator at the first in-range entry satisfying `bound`.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_lower_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.seek_lower_bound(bound).map(Entry)
      }

      /// Repositions the range iterator at the last in-range entry satisfying `bound`.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range. To step towards the beginning instead,
      /// use [`Entry::prev`]. It does not know the range, and neither does [`Entry::next`]: both go
      /// on past its ends.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_upper_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.seek_upper_bound(bound).map(Entry)
      }

      /// Repositions the range iterator at the first in-range entry satisfying `bound`, asking `C`
      /// at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      #[inline]
      pub fn seek_lower_bound_by<Q: Copy>(
        &mut self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_lower_bound_by(bound).map(Entry)
      }

      /// Repositions the range iterator at the last in-range entry satisfying `bound`, asking `C`
      /// at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range. To step towards the beginning instead,
      /// use [`Entry::prev`]. It does not know the range, and neither does [`Entry::next`]: both go
      /// on past its ends.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      #[inline]
      pub fn seek_upper_bound_by<Q: Copy>(
        &mut self,
        bound: core::ops::Bound<Q>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_upper_bound_by(bound).map(Entry)
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      Iterator for Range<'a, K, V, C, T, ALL>
    {
      type Item = Entry<'a, K, V, C, T, ALL>;

      #[inline]
      fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Entry)
      }
    }

    impl<K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      DoubleEndedIterator for Range<'_, K, V, C, T, ALL>
    {
      #[inline]
      fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Entry)
      }
    }

    impl<K: ?Sized, V: ?Sized, C: crate::KeyOrder<K>, T: crate::Trailer, const ALL: bool>
      core::iter::FusedIterator for Range<'_, K, V, C, T, ALL>
    {
    }

    /// A double-ended iterator over a comparator-query range returned by `range_by`.
    ///
    /// Decodes each visited key and asks `C` at every step.
    pub struct RangeBy<
      'a,
      K: ?Sized,
      V: ?Sized,
      C,
      Q,
      T: crate::Trailer = (),
      const ALL: bool = false,
    >(pub(crate) crate::entries::CoreRangeBy<'a, K, V, C, Q, T, $mem, $snap, $versions, ALL>);

    impl<K: ?Sized, V: ?Sized, C, Q: Clone, T: crate::Trailer, const ALL: bool> Clone
      for RangeBy<'_, K, V, C, Q, T, ALL>
    {
      #[inline]
      fn clone(&self) -> Self {
        Self(self.0.clone())
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C, Q, T: crate::Trailer, const ALL: bool>
      RangeBy<'a, K, V, C, Q, T, ALL>
    {
      /// Returns the entry yielded most recently from the front, or `None` before the first step
      /// from the front or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn front(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.front().map(Entry)
      }

      /// Returns the entry yielded most recently from the back, or `None` before the first step
      /// from the back or once the walk has reached its end from either side.
      #[inline]
      #[must_use]
      pub fn back(&self) -> Option<Entry<'a, K, V, C, T, ALL>> {
        self.0.back().map(Entry)
      }

      /// Repositions the range iterator at the first in-range entry satisfying `bound`.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_lower_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_lower_bound(bound).map(Entry)
      }

      /// Repositions the range iterator at the last in-range entry satisfying `bound`.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range. To step towards the beginning instead,
      /// use [`Entry::prev`]. It does not know the range, and neither does [`Entry::next`]: both go
      /// on past its ends.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      ///
      /// # Panics
      ///
      /// Panics if `bound` holds a key that fails to encode as `K` (unlike `get`, which returns
      /// `None`).
      #[inline]
      pub fn seek_upper_bound(
        &mut self,
        bound: core::ops::Bound<K::View<'_>>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
      {
        self.0.seek_upper_bound(bound).map(Entry)
      }

      /// Repositions the range iterator at the first in-range entry satisfying `bound`, asking `C`
      /// at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      #[inline]
      pub fn seek_lower_bound_by<Q2: Copy>(
        &mut self,
        bound: core::ops::Bound<Q2>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K>
          + for<'k> keyway::Comparator<K::View<'k>, Q>
          + for<'k> keyway::Comparator<K::View<'k>, Q2>,
      {
        self.0.seek_lower_bound_by(bound).map(Entry)
      }

      /// Repositions the range iterator at the last in-range entry satisfying `bound`, asking `C`
      /// at each step.
      ///
      /// Starts the walk again: the entry found becomes the front, so `next` continues behind it
      /// and `next_back` starts from the end of the range. To step towards the beginning instead,
      /// use [`Entry::prev`]. It does not know the range, and neither does [`Entry::next`]: both go
      /// on past its ends.
      ///
      /// If no entry in the range satisfies `bound`, both `next` and `next_back` return `None` until
      /// the next seek.
      #[inline]
      pub fn seek_upper_bound_by<Q2: Copy>(
        &mut self,
        bound: core::ops::Bound<Q2>,
      ) -> Option<Entry<'a, K, V, C, T, ALL>>
      where
        K: keyway::Stored,
        Q: Copy,
        C: crate::KeyOrder<K>
          + for<'k> keyway::Comparator<K::View<'k>, Q>
          + for<'k> keyway::Comparator<K::View<'k>, Q2>,
      {
        self.0.seek_upper_bound_by(bound).map(Entry)
      }
    }

    impl<
        'a,
        K: keyway::Stored + ?Sized,
        V: ?Sized,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
        Q: Copy,
        T: crate::Trailer,
        const ALL: bool,
      > Iterator for RangeBy<'a, K, V, C, Q, T, ALL>
    {
      type Item = Entry<'a, K, V, C, T, ALL>;

      #[inline]
      fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Entry)
      }
    }

    impl<
        K: keyway::Stored + ?Sized,
        V: ?Sized,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
        Q: Copy,
        T: crate::Trailer,
        const ALL: bool,
      > DoubleEndedIterator for RangeBy<'_, K, V, C, Q, T, ALL>
    {
      #[inline]
      fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(Entry)
      }
    }

    impl<
        K: keyway::Stored + ?Sized,
        V: ?Sized,
        C: crate::KeyOrder<K> + for<'k> keyway::Comparator<K::View<'k>, Q>,
        Q: Copy,
        T: crate::Trailer,
        const ALL: bool,
      > core::iter::FusedIterator for RangeBy<'_, K, V, C, Q, T, ALL>
    {
    }
  };
}

pub(crate) use define_entries;
