use crate::{
  allocator::{value_bytes, Allocator, Node, NodePointer, WithVersion},
  dynamic::list::SkipList,
  ref_counter::RefCounter,
  types::internal::ValuePointer,
  Active, MaybeTombstone, State, Transfer, Version,
};
use dbutils::equivalentor::BytesComparator;

/// An entry reference of the `SkipMap`.
pub struct EntryRef<'a, S, C, A, R>
where
  A: Allocator,
  R: RefCounter,
  S: State,
{
  pub(super) list: &'a SkipList<C, A, R>,
  pub(super) key: &'a [u8],
  pub(super) value: S::Data<'a, &'a [u8]>,
  pub(super) version: Version,
  pub(super) query_version: Version,
  pub(super) ptr: <A::Node as Node>::Pointer,
}

impl<'a, S, C, A, R> core::fmt::Debug for EntryRef<'a, S, C, A, R>
where
  A: Allocator,
  R: RefCounter,
  S: State,
  S::Data<'a, &'a [u8]>: core::fmt::Debug,
{
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    f.debug_struct("EntryRef")
      .field("key", &self.key())
      .field("value", &self.value)
      .field("version", &self.version)
      .finish()
  }
}

impl<'a, S, C, A, R> Clone for EntryRef<'a, S, C, A, R>
where
  A: Allocator,
  R: RefCounter,
  S: State,
  S::Data<'a, &'a [u8]>: Clone,
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      list: self.list,
      key: self.key,
      value: self.value.clone(),
      version: self.version,
      query_version: self.query_version,
      ptr: self.ptr,
    }
  }
}

impl<'a, S, C, A, R> Copy for EntryRef<'a, S, C, A, R>
where
  A: Allocator,
  R: RefCounter,
  S: State,
  S::Data<'a, &'a [u8]>: Copy,
{
}

impl<'a, C, A, R> EntryRef<'a, MaybeTombstone, C, A, R>
where
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  pub(super) fn into_active(self) -> EntryRef<'a, Active, C, A, R> {
    EntryRef {
      list: self.list,
      key: self.key,
      value: self.value.expect("try convert a tombstone entry to active"),
      version: self.version,
      query_version: self.query_version,
      ptr: self.ptr,
    }
  }
}

impl<'a, S, C, A, R> EntryRef<'a, S, C, A, R>
where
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
  pub const fn key(&self) -> &'a [u8] {
    self.key
  }

  /// Returns the reference to the value, `None` means the entry is removed.
  #[inline]
  pub fn value(&self) -> S::Data<'a, S::To>
  where
    S: Transfer<'a, &'a [u8]>,
  {
    S::transfer(&self.value)
  }

  /// Returns `true` if the entry is marked as removed
  #[inline]
  pub fn tombstone(&self) -> bool
  where
    S: Transfer<'a, &'a [u8]>,
  {
    !S::validate_data(&self.value)
  }
}

impl<'a, S, C, A, R> EntryRef<'a, S, C, A, R>
where
  C: BytesComparator,
  A: Allocator,
  R: RefCounter,
  S: Transfer<'a, &'a [u8]>,
{
  /// Returns the next entry in the map.
  #[inline]
  pub fn next(&self) -> Option<Self> {
    // SAFETY: An entry is never the tail, and it has a bottom level.
    unsafe {
      let nd = self.list.get_next(self.ptr, 0);
      self
        .list
        .walk_next(nd, self.query_version, Some(self.key), |_, _| false)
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
        .walk_prev(&mut nd, self.query_version, Some(self.key), |_, _| false)
    }
  }
}

impl<S, C, A, R> EntryRef<'_, S, C, A, R>
where
  A: Allocator,
  A::Node: WithVersion,
  R: RefCounter,
  S: State,
{
  /// Returns the version of the entry
  #[inline]
  pub const fn version(&self) -> Version {
    self.version
  }
}

impl<'a, S, C, A, R> EntryRef<'a, S, C, A, R>
where
  A: Allocator,
  R: RefCounter,
  S: Transfer<'a, &'a [u8]>,
{
  /// Makes the entry of `node` with the value that it had when `value` was loaded from it.
  ///
  /// # Panics
  /// If `value` is a tombstone and `S` knows none.
  #[inline]
  pub(super) fn new(
    query_version: Version,
    node: <A::Node as Node>::Pointer,
    list: &'a SkipList<C, A, R>,
    value: ValuePointer,
  ) -> Self {
    // SAFETY: The node and its value lie in the arena of the list.
    unsafe {
      Self {
        list,
        key: node.get_key(&list.arena),
        value: S::from_input(value_bytes(&list.arena, value)),
        version: node.version(),
        query_version,
        ptr: node,
      }
    }
  }
}
