use core::{iter::FusedIterator, ops::Bound};

use dbutils::{
  equivalentor::{TypeRefComparator, TypeRefQueryComparator},
  types::{LazyRef, Type},
};

use crate::{generic::State, Transfer};

use super::{
  super::{Allocator, EntryRef, RefCounter, SkipList, Version},
  Cursor,
};

/// An iterator over the skipmap (this iterator will yields all versions). The current state of the iterator can be cloned by
/// simply value copying the struct.
pub struct Iter<'a, K, V, S, C, A, R>
where
  A: Allocator,
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  R: RefCounter,
{
  cursor: Cursor<'a, K, V, S, C, A, R>,
}

impl<'a, K, V, S, C, A, R> Clone for Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  S::Data<'a, LazyRef<'a, V>>: Clone,
  A: Allocator,
  R: RefCounter,
{
  fn clone(&self) -> Self {
    Self {
      cursor: self.cursor.clone(),
    }
  }
}

impl<'a, K, V, S, C, A, R> Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  pub(crate) const fn new(version: Version, map: &'a SkipList<K, V, C, A, R>) -> Self {
    Self {
      cursor: Cursor::new(version, map),
    }
  }

  /// Returns the entry at the current head position of the iterator.
  #[inline]
  pub const fn head(&self) -> Option<&EntryRef<'a, K, V, S, C, A, R>> {
    self.cursor.head.as_ref()
  }

  /// Returns the entry at the current tail position of the iterator.
  #[inline]
  pub const fn tail(&self) -> Option<&EntryRef<'a, K, V, S, C, A, R>> {
    self.cursor.tail.as_ref()
  }
}

impl<'a, K, V, S, C, A, R> Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  R: RefCounter,
  C: TypeRefComparator<'a, K>,
{
  /// Moves the iterator to the highest element whose key is below the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_upper_bound<QR>(
    &mut self,
    upper: Bound<&QR>,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    QR: ?Sized,
    C: TypeRefQueryComparator<'a, K, QR>,
  {
    if let Bound::Unbounded = upper {
      self.cursor.reset();
      return self.next_back();
    }

    // SAFETY: `last_to` returns a node of the list.
    unsafe {
      let nd = self.cursor.map.last_to(upper);
      self.cursor.start_at_or_before(nd, |_| false)
    }
  }

  /// Moves the iterator to the lowest element whose key is above the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_lower_bound<QR>(
    &mut self,
    lower: Bound<&QR>,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    QR: ?Sized,
    C: TypeRefQueryComparator<'a, K, QR>,
  {
    // SAFETY: `first_from` returns a node of the list.
    unsafe {
      let nd = self.cursor.map.first_from(self.cursor.version, lower);
      self.cursor.start_at_or_after(nd, |_| false)
    }
  }
}

impl<'a, K, V, S, C, A, R> Iterator for Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  R: RefCounter,
  C: TypeRefComparator<'a, K>,
{
  type Item = EntryRef<'a, K, V, S, C, A, R>;

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    let map = self.cursor.map;
    // SAFETY: The head has a bottom level, and what follows it is a node.
    unsafe { self.cursor.next(|| map.get_next(map.head, 0), |_| false) }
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

impl<'a, K, V, S, C, A, R> DoubleEndedIterator for Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  R: RefCounter,
  C: TypeRefComparator<'a, K>,
{
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    let map = self.cursor.map;
    // SAFETY: The tail has a bottom level, and what precedes it is a node.
    unsafe {
      self
        .cursor
        .next_back(|| map.get_prev(map.tail, 0), |_| false)
    }
  }
}

impl<'a, K, V, S, C, A, R> FusedIterator for Iter<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  A: Allocator,
  R: RefCounter,
  C: TypeRefComparator<'a, K>,
{
}
