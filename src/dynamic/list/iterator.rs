use core::{
  borrow::Borrow,
  iter::FusedIterator,
  ops::{Bound, RangeBounds, RangeFull},
};

use dbutils::equivalentor::BytesComparator;

use super::{Allocator, EntryRef, Node, NodePointer, RefCounter, SkipList, Version};
use crate::{State, Transfer};

/// An iterator over the skipmap (this iterator will yields all versions). The current state of the iterator can be cloned by
/// simply value copying the struct.
pub struct Iter<'a, S, C, A, RC, Q = [u8], R = RangeFull>
where
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  S: State,
{
  map: &'a SkipList<C, A, RC>,
  version: Version,
  range: R,
  /// The entries that the two ends yielded last, `None` if there was none yet.
  head: Option<EntryRef<'a, S, C, A, RC>>,
  tail: Option<EntryRef<'a, S, C, A, RC>>,
  /// Where the back goes on, if there is a `tail`.
  before_tail: <A::Node as Node>::Pointer,
  /// Everything was yielded. Without this, an end that came to its limit would start over.
  finished: bool,
  _phantom: core::marker::PhantomData<Q>,
}

impl<'a, S, C, A, RC, Q, R> Clone for Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: Clone,
  S: State,
  S::Data<'a, &'a [u8]>: Clone,
{
  fn clone(&self) -> Self {
    Self {
      map: self.map,
      head: self.head.clone(),
      tail: self.tail.clone(),
      before_tail: self.before_tail,
      finished: self.finished,
      version: self.version,
      range: self.range.clone(),
      _phantom: core::marker::PhantomData,
    }
  }
}

impl<'a, S, C, A, RC, Q, R> Copy for Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  R: Copy,
  S: State,
  S::Data<'a, &'a [u8]>: Copy,
{
}

impl<'a, S, C, A, RC> Iter<'a, S, C, A, RC>
where
  A: Allocator,
  RC: RefCounter,
  S: State,
{
  #[inline]
  pub(crate) const fn new(version: Version, map: &'a SkipList<C, A, RC>) -> Self {
    Self::range(version, map, ..)
  }
}

impl<'a, S, C, A, RC, Q, R> Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  RC: RefCounter,
  Q: ?Sized,
  S: State,
{
  #[inline]
  pub(crate) const fn range(version: Version, map: &'a SkipList<C, A, RC>, range: R) -> Self {
    Self {
      map,
      head: None,
      tail: None,
      before_tail: map.head,
      finished: false,
      version,
      range,
      _phantom: core::marker::PhantomData,
    }
  }
}

impl<'a, S, C, A, RC, Q, R> Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  RC: RefCounter,
  R: RangeBounds<Q>,
  Q: ?Sized,
  S: State,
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
  pub const fn head(&self) -> Option<&EntryRef<'a, S, C, A, RC>> {
    self.head.as_ref()
  }

  /// Returns the entry at the current tail position of the iterator.
  #[inline]
  pub const fn tail(&self) -> Option<&EntryRef<'a, S, C, A, RC>> {
    self.tail.as_ref()
  }

  /// Forgets what was yielded, so that both ends begin again.
  #[inline]
  fn reset(&mut self) {
    self.head = None;
    self.tail = None;
    self.finished = false;
  }

  fn finish(&mut self) {
    self.head = None;
    self.tail = None;
    self.finished = true;
  }
}

impl<'a, S, C, A, RC, Q, R> Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  C: BytesComparator,
  RC: RefCounter,
  Q: ?Sized + Borrow<[u8]>,
  R: RangeBounds<Q>,
  S: Transfer<'a, &'a [u8]>,
  S::Data<'a, &'a [u8]>: Copy,
{
  /// Moves the iterator to the highest element whose key is below the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_upper_bound<QR>(&mut self, upper: Bound<&QR>) -> Option<EntryRef<'a, S, C, A, RC>>
  where
    QR: ?Sized + Borrow<[u8]>,
  {
    self.reset();
    if let Bound::Unbounded = upper {
      return self.next_back();
    }

    let map = self.map;
    let start = self.range.start_bound().map(Borrow::borrow);
    let end = self.range.end_bound().map(Borrow::borrow);
    // SAFETY: `last_to` returns a node of the list.
    self.head = unsafe {
      let mut nd = map.last_to(upper.map(Borrow::borrow));
      // A bound behind the range is no better than the end of the range.
      if nd.offset() != map.head.offset() && is_behind(&map.cmp, end, nd.get_key(&map.arena)) {
        nd = map.last_to(end);
      }
      map.walk_prev(&mut nd, self.version, None, |key, _| {
        is_before(&map.cmp, start, key)
      })
    };
    self.head
  }

  /// Moves the iterator to the lowest element whose key is above the given bound.
  /// If no such element is found then `None` is returned.
  ///
  /// **Note:** This method will clear the current state of the iterator.
  pub fn seek_lower_bound<QR>(&mut self, lower: Bound<&QR>) -> Option<EntryRef<'a, S, C, A, RC>>
  where
    QR: ?Sized + Borrow<[u8]>,
  {
    self.reset();
    if let Bound::Unbounded = lower {
      return self.next();
    }

    let map = self.map;
    let start = self.range.start_bound().map(Borrow::borrow);
    let end = self.range.end_bound().map(Borrow::borrow);
    // SAFETY: `first_from` returns a node of the list.
    self.head = unsafe {
      let mut nd = map.first_from(self.version, lower.map(Borrow::borrow));
      // A bound before the range is no better than the start of the range.
      if nd.offset() != map.tail.offset() && is_before(&map.cmp, start, nd.get_key(&map.arena)) {
        nd = map.first_from(self.version, start);
      }
      map.walk_next(nd, self.version, None, |key, _| {
        is_behind(&map.cmp, end, key)
      })
    };
    self.head
  }
}

impl<'a, S, C, A, RC, Q, R> Iterator for Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  C: BytesComparator,
  RC: RefCounter,
  Q: ?Sized + Borrow<[u8]>,
  R: RangeBounds<Q>,
  S: Transfer<'a, &'a [u8]>,
  S::Data<'a, &'a [u8]>: Copy,
{
  type Item = EntryRef<'a, S, C, A, RC>;

  fn next(&mut self) -> Option<Self::Item> {
    if self.finished {
      return None;
    }

    let map = self.map;
    // SAFETY: An entry is never the tail, and `first_from` returns a node of the list.
    let next = unsafe {
      let (nd, last) = match &self.head {
        Some(head) => (map.get_next(head.ptr, 0), Some(head.key)),
        None => {
          let start = self.range.start_bound().map(Borrow::borrow);
          (map.first_from(self.version, start), None)
        }
      };
      match &self.tail {
        None => {
          let end = self.range.end_bound().map(Borrow::borrow);
          map.walk_next(nd, self.version, last, |key, _| {
            is_behind(&map.cmp, end, key)
          })
        }
        // The tail lies within the bounds, so it is the nearer limit.
        Some(tail) => map.walk_next(nd, self.version, last, |key, version| {
          let order = map.cmp.compare(key, tail.key);
          if S::ALWAYS_VALID {
            // The back has settled all keys that are equivalent to that of the tail.
            order.is_ge() || map.cmp.equivalent(key, tail.key)
          } else {
            order.then_with(|| tail.version.cmp(&version)).is_ge()
          }
        }),
      }
    };

    if next.is_none() {
      self.finish();
    } else {
      self.head = next;
    }
    next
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

impl<'a, S, C, A, RC, Q, R> DoubleEndedIterator for Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  C: BytesComparator,
  RC: RefCounter,
  Q: ?Sized + Borrow<[u8]>,
  R: RangeBounds<Q>,
  S: Transfer<'a, &'a [u8]>,
  S::Data<'a, &'a [u8]>: Copy,
{
  fn next_back(&mut self) -> Option<Self::Item> {
    if self.finished {
      return None;
    }

    let map = self.map;
    let mut nd = self.before_tail;
    // SAFETY: `before_tail` is a node of the list, and `last_to` returns one.
    let next = unsafe {
      if self.tail.is_none() {
        nd = map.last_to(self.range.end_bound().map(Borrow::borrow));
      }
      match &self.head {
        None => {
          let start = self.range.start_bound().map(Borrow::borrow);
          map.walk_prev(&mut nd, self.version, None, |key, _| {
            is_before(&map.cmp, start, key)
          })
        }
        Some(head) => map.walk_prev(&mut nd, self.version, None, |key, version| {
          let order = map.cmp.compare(key, head.key);
          if S::ALWAYS_VALID {
            order.is_le() || map.cmp.equivalent(key, head.key)
          } else {
            order.then_with(|| head.version.cmp(&version)).is_le()
          }
        }),
      }
    };

    if next.is_none() {
      self.finish();
    } else {
      self.tail = next;
      self.before_tail = nd;
    }
    next
  }
}

impl<'a, S, C, A, RC, Q, R> FusedIterator for Iter<'a, S, C, A, RC, Q, R>
where
  A: Allocator,
  C: BytesComparator,
  RC: RefCounter,
  Q: ?Sized + Borrow<[u8]>,
  R: RangeBounds<Q>,
  S: Transfer<'a, &'a [u8]>,
  S::Data<'a, &'a [u8]>: Copy,
{
}

/// Returns `true` if `key` lies before the start of a range.
#[inline]
fn is_before<C: BytesComparator>(cmp: &C, start: Bound<&[u8]>, key: &[u8]) -> bool {
  match start {
    Bound::Unbounded => false,
    Bound::Included(start) => cmp.compare(key, start).is_lt(),
    Bound::Excluded(start) => cmp.compare(key, start).is_le(),
  }
}

/// Returns `true` if `key` lies behind the end of a range.
#[inline]
fn is_behind<C: BytesComparator>(cmp: &C, end: Bound<&[u8]>, key: &[u8]) -> bool {
  match end {
    Bound::Unbounded => false,
    Bound::Included(end) => cmp.compare(key, end).is_gt(),
    Bound::Excluded(end) => cmp.compare(key, end).is_ge(),
  }
}
