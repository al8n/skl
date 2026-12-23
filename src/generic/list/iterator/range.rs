use core::{
  iter::FusedIterator,
  ops::{Bound, RangeBounds},
};

use dbutils::{
  equivalentor::TypeRefQueryComparator,
  types::{LazyRef, Type},
};

use crate::{generic::State, Transfer};

use super::{
  super::{Allocator, EntryRef, NodePointer, RefCounter, SkipList, Version},
  Cursor,
};

/// An iterator over the skipmap (this iterator will yields all versions). The current state of the iterator can be cloned by
/// simply value copying the struct.
pub struct Range<'a, K, V, S, C, A, RC, Q, R>
where
  A: Allocator,
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  Q: ?Sized,
  RC: RefCounter,
{
  cursor: Cursor<'a, K, V, S, C, A, RC>,
  range: R,
  _phantom: core::marker::PhantomData<Q>,
}

impl<'a, K, V, S, C, A, RC, Q, R: Clone> Clone for Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  S::Data<'a, LazyRef<'a, V>>: Clone,
  A: Allocator,
  Q: ?Sized,
  RC: RefCounter,
{
  fn clone(&self) -> Self {
    Self {
      cursor: self.cursor.clone(),
      range: self.range.clone(),
      _phantom: core::marker::PhantomData,
    }
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
{
  #[inline]
  pub(crate) const fn new(version: Version, map: &'a SkipList<K, V, C, A, RC>, range: R) -> Self {
    Self {
      cursor: Cursor::new(version, map),
      range,
      _phantom: core::marker::PhantomData,
    }
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  RC: RefCounter,
  R: RangeBounds<Q>,
  Q: ?Sized,
{
  /// Returns the start bound of the iterator.
  #[inline]
  pub fn start_bound(&self) -> Bound<&Q> {
    self.range.start_bound()
  }

  /// Returns the end bound of the iterator.
  #[inline]
  pub fn end_bound(&self) -> Bound<&Q> {
    self.range.end_bound()
  }

  /// Returns the entry at the current head position of the iterator.
  #[inline]
  pub const fn head(&self) -> Option<&EntryRef<'a, K, V, S, C, A, RC>> {
    self.cursor.head.as_ref()
  }

  /// Returns the entry at the current tail position of the iterator.
  #[inline]
  pub const fn tail(&self) -> Option<&EntryRef<'a, K, V, S, C, A, RC>> {
    self.cursor.tail.as_ref()
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: RangeBounds<Q>,
  C: TypeRefQueryComparator<'a, K, Q>,
{
  /// Moves the iterator to the highest element whose key is below the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_upper_bound<QR>(
    &mut self,
    upper: Bound<&QR>,
  ) -> Option<EntryRef<'a, K, V, S, C, A, RC>>
  where
    QR: ?Sized,
    C: TypeRefQueryComparator<'a, K, QR>,
  {
    if let Bound::Unbounded = upper {
      self.cursor.reset();
      return self.next_back();
    }

    let map = self.cursor.map;
    // SAFETY: `last_to` returns a node of the list.
    unsafe {
      let mut nd = map.last_to(upper);
      let end = self.range.end_bound();
      // A bound behind the range is no better than the end of the range.
      if nd.offset() != map.head.offset() && is_behind::<_, K, _>(&map.cmp, end, &map.key_of(nd)) {
        nd = map.last_to(end);
      }
      let start = self.range.start_bound();
      self
        .cursor
        .start_at_or_before(nd, |key| is_before::<_, K, _>(&map.cmp, start, key))
    }
  }

  /// Moves the iterator to the lowest element whose key is above the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_lower_bound<QR>(
    &mut self,
    lower: Bound<&QR>,
  ) -> Option<EntryRef<'a, K, V, S, C, A, RC>>
  where
    QR: ?Sized,
    C: TypeRefQueryComparator<'a, K, QR>,
  {
    if let Bound::Unbounded = lower {
      self.cursor.reset();
      return self.next();
    }

    let map = self.cursor.map;
    let version = self.cursor.version;
    // SAFETY: `first_from` returns a node of the list.
    unsafe {
      let mut nd = map.first_from(version, lower);
      let start = self.range.start_bound();
      // A bound before the range is no better than the start of the range.
      if nd.offset() != map.tail.offset() && is_before::<_, K, _>(&map.cmp, start, &map.key_of(nd))
      {
        nd = map.first_from(version, start);
      }
      let end = self.range.end_bound();
      self
        .cursor
        .start_at_or_after(nd, |key| is_behind::<_, K, _>(&map.cmp, end, key))
    }
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> Iterator for Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: RangeBounds<Q>,
  C: TypeRefQueryComparator<'a, K, Q>,
{
  type Item = EntryRef<'a, K, V, S, C, A, RC>;

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    let map = self.cursor.map;
    let version = self.cursor.version;
    let (start, end) = (self.range.start_bound(), self.range.end_bound());
    // SAFETY: `first_from` returns a node of the list.
    unsafe {
      self.cursor.next(
        || map.first_from(version, start),
        |key| is_behind::<_, K, _>(&map.cmp, end, key),
      )
    }
  }

  #[inline]
  fn last(mut self) -> Option<Self::Item>
  where
    Self: Sized,
  {
    self.next_back()
  }

  #[inline]
  fn max(mut self) -> Option<Self::Item>
  where
    Self: Sized,
    Self::Item: Ord,
  {
    self.next_back()
  }

  #[inline]
  fn min(mut self) -> Option<Self::Item>
  where
    Self: Sized,
    Self::Item: Ord,
  {
    self.next()
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> DoubleEndedIterator for Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: RangeBounds<Q>,
  C: TypeRefQueryComparator<'a, K, Q>,
{
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    let map = self.cursor.map;
    let (start, end) = (self.range.start_bound(), self.range.end_bound());
    // SAFETY: `last_to` returns a node of the list.
    unsafe {
      self.cursor.next_back(
        || map.last_to(end),
        |key| is_before::<_, K, _>(&map.cmp, start, key),
      )
    }
  }
}

impl<'a, K, V, S, C, A, RC, Q, R> FusedIterator for Range<'a, K, V, S, C, A, RC, Q, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: RangeBounds<Q>,
  C: TypeRefQueryComparator<'a, K, Q>,
{
}

/// Returns `true` if `key` lies before the start of a range.
#[inline]
fn is_before<'a, C, K, Q>(cmp: &C, start: Bound<&Q>, key: &K::Ref<'a>) -> bool
where
  K: ?Sized + Type,
  Q: ?Sized,
  C: TypeRefQueryComparator<'a, K, Q>,
{
  match start {
    Bound::Unbounded => false,
    Bound::Included(start) => cmp.query_compare_ref(key, start).is_lt(),
    Bound::Excluded(start) => cmp.query_compare_ref(key, start).is_le(),
  }
}

/// Returns `true` if `key` lies behind the end of a range.
#[inline]
fn is_behind<'a, C, K, Q>(cmp: &C, end: Bound<&Q>, key: &K::Ref<'a>) -> bool
where
  K: ?Sized + Type,
  Q: ?Sized,
  C: TypeRefQueryComparator<'a, K, Q>,
{
  match end {
    Bound::Unbounded => false,
    Bound::Included(end) => cmp.query_compare_ref(key, end).is_gt(),
    Bound::Excluded(end) => cmp.query_compare_ref(key, end).is_ge(),
  }
}
