use dbutils::{
  equivalentor::TypeRefComparator,
  types::{LazyRef, Type},
};

use super::{RefCounter, SkipList};
use crate::{
  allocator::{value_bytes, Allocator, Node, NodePointer, WithVersion},
  generic::{Active, MaybeTombstone, State},
  types::internal::ValuePointer,
  Transfer, Version,
};

/// An entry reference of the `SkipMap`.
pub struct EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
  S: State,
{
  pub(super) list: &'a SkipList<K, V, C, A, R>,
  pub(super) key: LazyRef<'a, K>,
  pub(super) value: S::Data<'a, LazyRef<'a, V>>,
  pub(super) version: Version,
  pub(super) query_version: Version,
  pub(super) ptr: <A::Node as Node>::Pointer,
}

impl<'a, K, V, S, C, A, R> core::fmt::Debug for EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
  S: Transfer<'a, LazyRef<'a, V>>,
  S::Data<'a, S::To>: core::fmt::Debug,
{
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("EntryRef")
      .field("key", &self.key())
      .field("value", &self.value())
      .field("version", &self.version)
      .finish()
  }
}

impl<'a, K, V, S, C, A, R> Clone for EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
  S: State,
  S::Data<'a, LazyRef<'a, V>>: Sized + Clone,
{
  fn clone(&self) -> Self {
    Self {
      list: self.list,
      key: self.key.clone(),
      value: self.value.clone(),
      version: self.version,
      query_version: self.query_version,
      ptr: self.ptr,
    }
  }
}

impl<'a, K, V, C, A, R> EntryRef<'a, K, V, MaybeTombstone, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  pub(super) fn into_active(self) -> EntryRef<'a, K, V, Active, C, A, R> {
    EntryRef {
      list: self.list,
      key: self.key,
      value: self.value.expect("entry in Active state must have value"),
      version: self.version,
      query_version: self.query_version,
      ptr: self.ptr,
    }
  }
}

impl<'a, K, V, S, C, A, R> EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
  S: State,
{
  /// Returns the comparator.
  #[inline]
  pub const fn comparator(&self) -> &C {
    self.list.comparator()
  }

  /// Returns the reference to the key
  #[inline]
  pub fn key(&self) -> &K::Ref<'a> {
    self.key.get()
  }

  /// Returns the key in raw bytes
  #[inline]
  pub fn raw_key(&self) -> &'a [u8] {
    self.key.raw().expect("raw key must be available")
  }

  /// Returns the reference to the value, `None` means the entry is removed.
  #[inline]
  pub fn value(&self) -> S::Data<'a, S::To>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
  {
    S::transfer(&self.value)
  }

  /// Returns the value in raw bytes
  #[inline]
  pub fn raw_value(&self) -> S::Data<'a, &'a [u8]>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
  {
    S::input(&self.value)
  }

  /// Returns `true` if the entry is marked as removed
  #[inline]
  pub fn tombstone(&self) -> bool
  where
    S: Transfer<'a, LazyRef<'a, V>>,
  {
    !S::validate_data(&self.value)
  }
}

impl<'a, K, V, S, C, A, R> EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  A: Allocator,
  R: RefCounter,
  C: TypeRefComparator<'a, K>,
{
  /// Returns the next entry in the map.
  #[inline]
  pub fn next(&self) -> Option<Self> {
    // SAFETY: An entry is never the tail, and it has a bottom level.
    unsafe {
      let nd = self.list.get_next(self.ptr, 0);
      self
        .list
        .walk_next(nd, self.query_version, Some(*self.key()), |_, _| false)
    }
  }

  /// Returns the previous entry in the map.
  #[inline]
  pub fn prev(&self) -> Option<Self> {
    // SAFETY: An entry is never the head, and it has a bottom level.
    unsafe {
      let mut nd = self.list.get_prev(self.ptr, 0);
      self
        .list
        .walk_prev(&mut nd, self.query_version, Some(*self.key()), |_, _| false)
    }
  }
}

impl<K, V, S, C, A, R> EntryRef<'_, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: State,
  A: Allocator,
  A::Node: WithVersion,
  R: RefCounter,
{
  /// Returns the version of the entry
  #[inline]
  pub fn version(&self) -> Version {
    self.version
  }
}

impl<'a, K, V, S, C, A, R> EntryRef<'a, K, V, S, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  S: Transfer<'a, LazyRef<'a, V>>,
  A: Allocator,
  R: RefCounter,
{
  /// Makes the entry of `node` with the value that it had when `value` was loaded from it.
  ///
  /// # Panics
  /// If `value` is a tombstone and `S` knows none.
  #[inline]
  pub(super) fn new(
    query_version: Version,
    node: <A::Node as Node>::Pointer,
    list: &'a SkipList<K, V, C, A, R>,
    value: ValuePointer,
    key: Option<K::Ref<'a>>,
  ) -> Self {
    // SAFETY: The node and its value lie in the arena of the list, and `key` was decoded from the
    // bytes of its key.
    unsafe {
      let raw_key = node.get_key(&list.arena);
      Self {
        list,
        key: match key {
          Some(key) => LazyRef::with_raw(key, raw_key),
          None => LazyRef::from_raw(raw_key),
        },
        value: S::from_input(value_bytes(&list.arena, value)),
        version: node.version(),
        query_version,
        ptr: node,
      }
    }
  }
}
