use dbutils::{
  equivalentor::TypeRefComparator,
  types::{LazyRef, Type},
};

use crate::{allocator::Node, generic::State, Transfer};

use super::super::{Allocator, EntryRef, RefCounter, SkipList, Version};

/// Both ends of an iterator, and what they have yielded.
///
/// The iterator owns the bounds. It passes them to the methods: where to begin, and which keys lie
/// beyond the far end.
pub(super) struct Cursor<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  R: RefCounter,
{
  pub(super) map: &'a SkipList<K, V, C, A, R>,
  pub(super) version: Version,
  /// The entries that the two ends yielded last, `None` if there was none yet.
  pub(super) head: Option<EntryRef<'a, K, V, S, C, A, R>>,
  pub(super) tail: Option<EntryRef<'a, K, V, S, C, A, R>>,
  /// Where the back goes on, if there is a `tail`.
  before_tail: <A::Node as Node>::Pointer,
  /// Everything was yielded. Without this, an end that came to its limit would start over.
  finished: bool,
}

impl<'a, K, V, S, C, A, R> Clone for Cursor<'a, K, V, S, C, A, R>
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
      map: self.map,
      version: self.version,
      head: self.head.clone(),
      tail: self.tail.clone(),
      before_tail: self.before_tail,
      finished: self.finished,
    }
  }
}

impl<'a, K, V, S, C, A, R> Cursor<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  pub(super) const fn new(version: Version, map: &'a SkipList<K, V, C, A, R>) -> Self {
    Self {
      map,
      version,
      head: None,
      tail: None,
      before_tail: map.head,
      finished: false,
    }
  }

  /// Forgets what was yielded, so that both ends begin again.
  #[inline]
  pub(super) fn reset(&mut self) {
    self.head = None;
    self.tail = None;
    self.finished = false;
  }
}

impl<'a, K, V, S, C, A, R> Cursor<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
  C: TypeRefComparator<'a, K>,
  A: Allocator,
  R: RefCounter,
{
  /// Yields the next entry from the front. `first` finds the node to begin with, and `beyond` says
  /// whether a key lies behind the last bound.
  ///
  /// # Safety
  /// `first` must return a node of the list.
  pub(super) unsafe fn next(
    &mut self,
    first: impl FnOnce() -> <A::Node as Node>::Pointer,
    beyond: impl Fn(&K::Ref<'a>) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>> {
    if self.finished {
      return None;
    }

    let (nd, last) = match &self.head {
      Some(head) => (self.map.get_next(head.ptr, 0), Some(*head.key())),
      None => (first(), None),
    };
    let next = match &self.tail {
      None => self
        .map
        .walk_next(nd, self.version, last, |key, _| beyond(key)),
      // The tail lies within the bounds, so it is the nearer limit.
      Some(tail) => self.map.walk_next(nd, self.version, last, |key, version| {
        let order = self.map.cmp.compare_refs(key, tail.key());
        if S::ALWAYS_VALID {
          // The back has settled all keys that are equivalent to that of the tail.
          order.is_ge() || self.map.cmp.equivalent_refs(key, tail.key())
        } else {
          order.then_with(|| tail.version.cmp(&version)).is_ge()
        }
      }),
    };

    if next.is_none() {
      self.finish();
    } else {
      self.head = next.clone();
    }
    next
  }

  /// Yields the next entry from the back. `last` finds the node to begin with, and `beyond` says
  /// whether a key lies before the first bound.
  ///
  /// # Safety
  /// `last` must return a node of the list.
  pub(super) unsafe fn next_back(
    &mut self,
    last: impl FnOnce() -> <A::Node as Node>::Pointer,
    beyond: impl Fn(&K::Ref<'a>) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>> {
    if self.finished {
      return None;
    }

    let mut nd = match &self.tail {
      Some(_) => self.before_tail,
      None => last(),
    };
    let next = match &self.head {
      None => self
        .map
        .walk_prev(&mut nd, self.version, None, |key, _| beyond(key)),
      Some(head) => self
        .map
        .walk_prev(&mut nd, self.version, None, |key, version| {
          let order = self.map.cmp.compare_refs(key, head.key());
          if S::ALWAYS_VALID {
            order.is_le() || self.map.cmp.equivalent_refs(key, head.key())
          } else {
            order.then_with(|| head.version.cmp(&version)).is_le()
          }
        }),
    };

    if next.is_none() {
      self.finish();
    } else {
      self.tail = next.clone();
      self.before_tail = nd;
    }
    next
  }

  /// Starts over with the first entry from `nd` on, unless it lies `beyond` the last bound. The
  /// front goes on behind that entry, and the back begins at the end.
  ///
  /// # Safety
  /// `nd` must be a node of the list.
  pub(super) unsafe fn start_at_or_after(
    &mut self,
    nd: <A::Node as Node>::Pointer,
    beyond: impl Fn(&K::Ref<'a>) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>> {
    self.reset();
    self.head = self
      .map
      .walk_next(nd, self.version, None, |key, _| beyond(key));
    self.head.clone()
  }

  /// Starts over with the last entry up to `nd`, unless it lies `beyond` the first bound. The front
  /// goes on behind that entry, and the back begins at the end.
  ///
  /// # Safety
  /// `nd` must be a node of the list.
  pub(super) unsafe fn start_at_or_before(
    &mut self,
    mut nd: <A::Node as Node>::Pointer,
    beyond: impl Fn(&K::Ref<'a>) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>> {
    self.reset();
    self.head = self
      .map
      .walk_prev(&mut nd, self.version, None, |key, _| beyond(key));
    self.head.clone()
  }

  fn finish(&mut self) {
    self.head = None;
    self.tail = None;
    self.finished = true;
  }
}
