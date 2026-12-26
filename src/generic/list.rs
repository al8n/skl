use core::{cmp, marker::PhantomData, ptr::NonNull, sync::atomic::Ordering};

use among::Among;
use dbutils::{
  buffer::VacantBuffer,
  equivalentor::{TypeRefComparator, TypeRefEquivalentor, TypeRefQueryComparator},
  types::{LazyRef, Type},
};
use either::Either;
use rarena_allocator::offset::Allocator as _;

use crate::{
  allocator::{
    slice_key, AllocSource, Allocator, KeyInput, Meta, Node, NodePointer, Pointer,
    UnlinkedNodeGuard, VacantKeyGuard, ValueInput,
  },
  error::Error,
  generic::MaybeTombstone,
  internal::RefMeta,
  options::CompressionPolicy,
  random_height,
  ref_counter::RefCounter,
  traits::Constructable,
  ty_ref,
  types::{internal::ValuePointer as ValuePointerType, Height},
  FindResult, Header, Inserter, OffsetSplice, ScanAction, Splice, Transfer, Version,
};

mod entry;
pub use entry::EntryRef;

mod api;
pub(super) mod iterator;

type UpdateOk<'a, K, V, C, A, R> = Either<
  Option<EntryRef<'a, K, V, MaybeTombstone, C, A, R>>,
  Result<EntryRef<'a, K, V, MaybeTombstone, C, A, R>, EntryRef<'a, K, V, MaybeTombstone, C, A, R>>,
>;

/// A fast, cocnurrent map implementation based on skiplist that supports forward
/// and backward iteration.
#[derive(Debug)]
pub struct SkipList<K: ?Sized, V: ?Sized, C, A: Allocator, R: RefCounter> {
  pub(crate) arena: A,
  meta: RefMeta<A::Meta, R>,
  head: <A::Node as Node>::Pointer,
  tail: <A::Node as Node>::Pointer,
  header: Option<Header>,
  #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
  on_disk: bool,
  /// If set to true by tests, then extra delays are added to make it easier to
  /// detect unusual race conditions.
  #[cfg(all(test, feature = "std"))]
  yield_now: bool,

  cmp: C,

  _m: PhantomData<(fn() -> K, fn() -> V)>,
}

unsafe impl<K, V, C, A, R> Send for SkipList<K, V, C, A, R>
where
  K: ?Sized,
  V: ?Sized,
  A: Allocator + Send,
  R: RefCounter + Send,
  C: Send,
{
}

unsafe impl<K, V, C, A, R> Sync for SkipList<K, V, C, A, R>
where
  K: ?Sized,
  V: ?Sized,
  A: Allocator + Sync,
  R: RefCounter + Sync,
  C: Sync,
{
}

impl<K, V, C, A, R> Clone for SkipList<K, V, C, A, R>
where
  K: ?Sized,
  V: ?Sized,
  A: Allocator,
  R: RefCounter,
  C: Clone,
{
  #[inline]
  fn clone(&self) -> Self {
    Self {
      arena: self.arena.clone(),
      meta: self.meta.clone(),
      #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
      on_disk: self.on_disk,
      head: self.head,
      tail: self.tail,
      header: self.header,
      #[cfg(all(test, feature = "std"))]
      yield_now: self.yield_now,
      cmp: self.cmp.clone(),
      _m: PhantomData,
    }
  }
}

impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized,
  V: ?Sized,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  pub(crate) fn meta(&self) -> &A::Meta {
    &self.meta
  }

  #[inline]
  pub(crate) const fn comparator(&self) -> &C {
    &self.cmp
  }

  #[cfg(all(test, feature = "std"))]
  #[allow(dead_code)]
  pub(crate) fn set_yield_now(&mut self, yes: bool) {
    self.yield_now = yes;
  }
}

#[cfg(test)]
#[allow(dead_code)]
impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
{
  pub(crate) fn debug_live_bytes(&self) -> u32 {
    use std::collections::BTreeSet;

    let allocated = self.arena.allocated() as u32;
    let mut seen_keys = BTreeSet::new();
    let mut live = 0u32;

    unsafe {
      let mut curr = self.get_next(self.head, 0);
      while !curr.is_null() && curr.offset() != self.tail.offset() {
        let (klen, h) = crate::decode_key_size_and_height(curr.key_size_and_height());
        live += <A::Node as Node>::size(h) as u32;
        if klen > 0 && seen_keys.insert(curr.key_offset()) {
          live += klen;
        }
        let vp = curr.get_value_pointer::<A>();
        if vp.value_len == 0 {
          assert!(
            vp.value_offset <= allocated,
            "empty value offset {} exceeds allocated {}",
            vp.value_offset,
            allocated
          );
        } else if vp.value_len != crate::REMOVE {
          live += vp.value_len;
        }
        curr = self.get_next(curr, 0);
      }
    }
    live
  }

  pub(crate) fn debug_key_offset<'a>(&'a self, version: Version, key: &'a [u8]) -> Option<u32>
  where
    C: TypeRefComparator<'a, K>,
  {
    unsafe {
      let mut curr = self.get_next(self.head, 0);
      while !curr.is_null() && curr.offset() != self.tail.offset() {
        let k = curr.get_key(&self.arena);
        if self.cmp.compare_refs(&ty_ref::<K>(k), &ty_ref::<K>(key)) == cmp::Ordering::Equal
          && curr.version() == version
        {
          return Some(curr.key_offset());
        }
        curr = self.get_next(curr, 0);
      }
    }
    None
  }

  pub(crate) fn debug_assert_tower_invariants<'a>(&'a self, unique: bool)
  where
    C: TypeRefComparator<'a, K>,
  {
    use std::vec::Vec;

    let max_h = self.meta().height() as usize;
    let mut level0_offsets = Vec::new();
    unsafe {
      let mut prev = self.head;
      let mut curr = self.get_next(self.head, 0);
      while !curr.is_null() && curr.offset() != self.tail.offset() {
        assert_eq!(
          self.get_prev(curr, 0).offset(),
          prev.offset(),
          "level 0 prev link mismatch"
        );
        if prev.offset() != self.head.offset() {
          let pk = ty_ref::<K>(prev.get_key(&self.arena));
          let ck = ty_ref::<K>(curr.get_key(&self.arena));
          let ord = self.cmp.compare_refs(&pk, &ck);
          if unique {
            assert_eq!(ord, cmp::Ordering::Less, "duplicate or unsorted unique key");
          } else {
            assert!(
              ord == cmp::Ordering::Less
                || (ord == cmp::Ordering::Equal && prev.version() > curr.version()),
              "unsorted or duplicate MVCC entry at level 0"
            );
          }
        }
        level0_offsets.push(curr.offset());
        prev = curr;
        curr = self.get_next(curr, 0);
      }
      assert_eq!(
        curr.offset(),
        self.tail.offset(),
        "level 0 did not terminate at tail"
      );
      assert_eq!(
        self.get_prev(self.tail, 0).offset(),
        prev.offset(),
        "tail level 0 prev link mismatch"
      );

      for lvl in 1..max_h {
        let mut prev_l = self.head;
        let mut curr_l = self.get_next(self.head, lvl);
        let mut l0_pos = 0usize;
        while !curr_l.is_null() && curr_l.offset() != self.tail.offset() {
          assert_eq!(
            self.get_prev(curr_l, lvl).offset(),
            prev_l.offset(),
            "level {lvl} prev link mismatch"
          );
          let target = curr_l.offset();
          let mut matched = false;
          while l0_pos < level0_offsets.len() {
            if level0_offsets[l0_pos] == target {
              l0_pos += 1;
              matched = true;
              break;
            }
            l0_pos += 1;
          }
          assert!(
            matched,
            "level {lvl} node {target} is not a strictly-ordered subsequence of level 0"
          );
          prev_l = curr_l;
          curr_l = self.get_next(curr_l, lvl);
        }
        assert_eq!(
          curr_l.offset(),
          self.tail.offset(),
          "level {lvl} did not terminate at tail"
        );
        assert_eq!(
          self.get_prev(self.tail, lvl).offset(),
          prev_l.offset(),
          "tail level {lvl} prev link mismatch"
        );
      }
    }
  }
}

impl<K, V, C, A, R> Constructable for SkipList<K, V, C, A, R>
where
  K: ?Sized,
  V: ?Sized,
  A: Allocator,
  R: RefCounter,
{
  type Allocator = A;
  type Comparator = C;

  #[inline]
  fn allocator(&self) -> &Self::Allocator {
    &self.arena
  }

  #[inline]
  fn allocator_mut(&mut self) -> &mut Self::Allocator {
    &mut self.arena
  }

  #[inline]
  fn magic_version(&self) -> u16 {
    self.meta().magic_version()
  }

  #[inline]
  fn len(&self) -> usize {
    self.meta().len() as usize
  }

  #[inline]
  fn height(&self) -> u8 {
    self.meta().height()
  }

  #[inline]
  fn random_height(&self) -> crate::Height {
    random_height(self.arena.max_height())
  }

  #[inline]
  fn header(&self) -> Option<&Header> {
    self.header.as_ref()
  }

  #[inline]
  fn construct(
    arena: Self::Allocator,
    meta: core::ptr::NonNull<<Self::Allocator as crate::allocator::Sealed>::Meta>,
    head: <<Self::Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
    tail: <<Self::Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
    header: Option<Header>,
    cmp: Self::Comparator,
  ) -> Self {
    Self {
      #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
      on_disk: arena.is_ondisk(),
      meta: RefMeta::new(meta, arena.unify()),
      arena,
      head,
      tail,
      header,
      #[cfg(all(test, feature = "std"))]
      yield_now: false,
      cmp,
      _m: PhantomData,
    }
  }
}

impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
{
  fn new_node<'a, E, S, VF>(
    &'a self,
    src: &mut S,
    version: Version,
    height: u32,
    key: Key<'a, '_, K, A>,
    value_input: Option<ValueInput<'_, VF>>,
  ) -> Result<(<A::Node as Node>::Pointer, UnlinkedNodeGuard<'a, A>), Among<K::Error, E, Error>>
  where
    S: AllocSource<A::Allocator>,
    VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
  {
    let (nd, deallocator) = match key {
      Key::Structured(key) => {
        let ki = KeyInput::Builder {
          max_size: key.encoded_len() as u32,
          fill: |buf: &mut VacantBuffer<'a>| key.encode_to_buffer(buf),
        };
        self.arena.allocate_entry_node::<K::Error, E, _, _, _>(
          src,
          version,
          height,
          ki,
          value_input.unwrap(),
        )?
      }
      Key::Occupied(key) => self.arena.allocate_entry_node::<K::Error, E, _, _, _>(
        src,
        version,
        height,
        slice_key::<K::Error>(key),
        value_input.unwrap(),
      )?,
      Key::Vacant(guard) => {
        let span = guard.span();
        self
          .arena
          .allocate_value_node::<E, _, _>(
            src,
            version,
            height,
            span.offset,
            span.len,
            Some(guard),
            value_input.unwrap(),
          )
          .map_err(Among::from_either_to_middle_right)?
      }
      Key::Pointer { offset, len, .. } => self
        .arena
        .allocate_value_node::<E, _, _>(
          src,
          version,
          height,
          offset,
          len,
          None,
          value_input.unwrap(),
        )
        .map_err(Among::from_either_to_middle_right)?,
      Key::RemoveStructured(key) => self
        .arena
        .allocate_tombstone_node_with_key::<K::Error, _, _>(
          src,
          version,
          height,
          KeyInput::Builder {
            max_size: key.encoded_len() as u32,
            fill: |buf: &mut VacantBuffer<'a>| key.encode_to_buffer(buf),
          },
        )
        .map_err(Among::from_either_to_left_right)?,
      Key::Remove(key) => self
        .arena
        .allocate_tombstone_node_with_key::<K::Error, _, _>(
          src,
          version,
          height,
          slice_key::<K::Error>(key),
        )
        .map_err(Among::from_either_to_left_right)?,
      Key::RemoveVacant(guard) => {
        let span = guard.span();
        self
          .arena
          .allocate_tombstone_node(src, version, height, span.offset, span.len, Some(guard))
          .map_err(Among::Right)?
      }
      Key::RemovePointer { offset, len, .. } => self
        .arena
        .allocate_tombstone_node(src, version, height, offset, len, None)
        .map_err(Among::Right)?,
    };

    let guard = UnlinkedNodeGuard::new(&self.arena, deallocator);

    // Try to increase self.height via CAS.
    // Head/tail towers are pre-allocated to `max_height` before the list is shared;
    // Release pairs with Acquire loads in `meta.height()` and failure only retries with the scalar.
    let meta = self.meta();
    let mut list_height = meta.height();
    while height as u8 > list_height {
      match meta.compare_exchange_height_weak(
        list_height,
        height as u8,
        Ordering::Release,
        Ordering::Relaxed,
      ) {
        // Successfully increased skiplist.height.
        Ok(_) => break,
        Err(h) => list_height = h,
      }
    }
    Ok((nd, guard))
  }
}

impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  unsafe fn node_from_offset(&self, offset: u32) -> <A::Node as Node>::Pointer {
    if offset == 0 {
      return <A::Node as Node>::Pointer::NULL;
    }
    if offset == self.head.offset() {
      return self.head;
    }
    if offset == self.tail.offset() {
      return self.tail;
    }
    <A::Node as Node>::Pointer::new(
      offset,
      NonNull::new_unchecked(self.arena.raw_mut_ptr().add(offset as usize)),
    )
  }

  /// ## Safety
  ///
  /// - The caller must ensure that the node is allocated by the arena.
  #[inline]
  unsafe fn get_prev(
    &self,
    nd: <A::Node as Node>::Pointer,
    height: usize,
  ) -> <A::Node as Node>::Pointer {
    if nd.is_null() {
      return <A::Node as Node>::Pointer::NULL;
    }

    if nd.offset() == self.head.offset() {
      return self.head;
    }

    let offset = nd.prev_offset(&self.arena, height);
    <A::Node as Node>::Pointer::new(offset, unsafe {
      NonNull::new_unchecked(self.arena.raw_mut_ptr().add(offset as usize))
    })
  }

  /// ## Safety
  ///
  /// - The caller must ensure that the node is allocated by the arena.
  #[inline]
  unsafe fn get_next(
    &self,
    nptr: <A::Node as Node>::Pointer,
    height: usize,
  ) -> <A::Node as Node>::Pointer {
    if nptr.is_null() {
      return <A::Node as Node>::Pointer::NULL;
    }

    if nptr.offset() == self.tail.offset() {
      return self.tail;
    }

    let offset = nptr.next_offset(&self.arena, height);
    <A::Node as Node>::Pointer::new(offset, unsafe {
      NonNull::new_unchecked(self.arena.raw_mut_ptr().add(offset as usize))
    })
  }
}

impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized + Type,
  V: ?Sized + Type,
  A: Allocator,
  R: RefCounter,
{
  unsafe fn move_to_prev<'a, S>(
    &'a self,
    nd: &mut <A::Node as Node>::Pointer,
    version: Version,
    check_key: impl Fn(&K::Ref<'a>) -> ScanAction,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
  {
    loop {
      unsafe {
        if nd.is_null() || nd.offset() == self.head.offset() {
          return None;
        }

        if nd.version() > version {
          *nd = self.get_prev(*nd, 0);
          continue;
        }

        let raw_key = nd.get_key(&self.arena);
        let nk = ty_ref::<K>(raw_key);
        match check_key(&nk) {
          ScanAction::Accept => {
            let pointer = nd.get_value_pointer::<A>();
            let ent = EntryRef::from_node_with_pointer(
              version,
              *nd,
              self,
              pointer,
              Some(raw_key),
              Some(nk),
            );
            return Some(ent);
          }
          ScanAction::Skip => {}
          ScanAction::Stop => return None,
        }

        *nd = self.get_prev(*nd, 0);
      }
    }
  }

  unsafe fn move_to_prev_maximum_version<'a, S>(
    &'a self,
    nd: &mut <A::Node as Node>::Pointer,
    version: Version,
    check_key: impl Fn(&K::Ref<'a>) -> ScanAction,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
    C: TypeRefEquivalentor<'a, K>,
  {
    loop {
      unsafe {
        if nd.is_null() || nd.offset() == self.head.offset() {
          return None;
        }

        if nd.version() > version {
          *nd = self.get_prev(*nd, 0);
          continue;
        }

        let prev = self.get_prev(*nd, 0);

        if prev.is_null() || prev.offset() == self.head.offset() {
          // prev is null or the head, we should try to see if we can return the current node.
          if !nd.tombstone() {
            // the current node is valid, we should return it.
            let raw_key = nd.get_key(&self.arena);
            let nk = ty_ref::<K>(raw_key);

            if check_key(&nk) == ScanAction::Accept {
              let pointer = nd.get_value_pointer::<A>();
              let ent = EntryRef::from_node_with_pointer(
                version,
                *nd,
                self,
                pointer,
                Some(raw_key),
                Some(nk),
              );
              return Some(ent);
            }
          }

          return None;
        }

        // At this point, prev is not null and not the head.
        // if the prev's version is greater than the query version or the prev's key is different from the current key,
        // we should try to return the current node.
        let raw_key = nd.get_key(&self.arena);
        let nk = ty_ref::<K>(raw_key);
        let prev_key = ty_ref::<K>(prev.get_key(&self.arena));
        if prev.version() > version || !self.cmp.equivalent_refs(&nk, &prev_key) {
          match check_key(&nk) {
            ScanAction::Accept if !nd.tombstone() => {
              let pointer = nd.get_value_pointer::<A>();
              let ent = EntryRef::from_node_with_pointer(
                version,
                *nd,
                self,
                pointer,
                Some(raw_key),
                Some(nk),
              );
              return Some(ent);
            }
            ScanAction::Stop => return None,
            _ => {}
          }
        }

        *nd = prev;
      }
    }
  }

  unsafe fn move_to_next<'a, S>(
    &'a self,
    nd: &mut <A::Node as Node>::Pointer,
    version: Version,
    check_key: impl Fn(&K::Ref<'a>) -> ScanAction,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
  {
    loop {
      unsafe {
        if nd.is_null() || nd.offset() == self.tail.offset() {
          return None;
        }

        if nd.version() > version {
          *nd = self.get_next(*nd, 0);
          continue;
        }

        let raw_key = nd.get_key(&self.arena);

        let nk = ty_ref::<K>(raw_key);
        match check_key(&nk) {
          ScanAction::Accept => {
            let pointer = nd.get_value_pointer::<A>();
            let ent = EntryRef::from_node_with_pointer(
              version,
              *nd,
              self,
              pointer,
              Some(raw_key),
              Some(nk),
            );
            return Some(ent);
          }
          ScanAction::Skip => {}
          ScanAction::Stop => return None,
        }

        *nd = self.get_next(*nd, 0);
      }
    }
  }

  unsafe fn move_to_next_maximum_version<'a, S>(
    &'a self,
    nd: &mut <A::Node as Node>::Pointer,
    version: Version,
    check_key: impl Fn(&K::Ref<'a>) -> ScanAction,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
    C: TypeRefEquivalentor<'a, K>,
  {
    loop {
      unsafe {
        if nd.is_null() || nd.offset() == self.tail.offset() {
          return None;
        }

        // if the current version is larger than the query version, we should move next to find a smaller version.
        let curr_version = nd.version();
        if curr_version > version {
          *nd = self.get_next(*nd, 0);
          continue;
        }

        // if the entry with largest version is removed, we should skip this key.
        if nd.tombstone() {
          let mut next = self.get_next(*nd, 0);
          let curr_key = ty_ref::<K>(nd.get_key(&self.arena));

          loop {
            if next.is_null() || next.offset() == self.tail.offset() {
              return None;
            }

            // if next's key is different from the current key, we should break the loop
            let next_key = ty_ref::<K>(next.get_key(&self.arena));
            if !self.cmp.equivalent_refs(&curr_key, &next_key) {
              *nd = next;
              break;
            }

            next = self.get_next(next, 0);
          }

          continue;
        }

        let raw_key = nd.get_key(&self.arena);
        let nk = ty_ref::<K>(raw_key);
        match check_key(&nk) {
          ScanAction::Accept => {
            let pointer = nd.get_value_pointer::<A>();
            let ent = EntryRef::from_node_with_pointer(
              version,
              *nd,
              self,
              pointer,
              Some(raw_key),
              Some(nk),
            );
            return Some(ent);
          }
          ScanAction::Skip => {}
          ScanAction::Stop => return None,
        }

        *nd = self.get_next(*nd, 0);
      }
    }
  }

  /// finds the node near to key.
  /// If less=true, it finds rightmost node such that node.key < key (if allow_equal=false) or
  /// node.key <= key (if allow_equal=true).
  /// If less=false, it finds leftmost node such that node.key > key (if allow_equal=false) or
  /// node.key >= key (if allow_equal=true).
  /// Returns the node found. The bool returned is true if the node has key equal to given key.
  unsafe fn find_near<'a, Q>(
    &'a self,
    version: Version,
    key: &Q,
    less: bool,
    allow_equal: bool,
  ) -> (Option<<A::Node as Node>::Pointer>, bool)
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    let mut x = self.head;
    let mut level = self.meta().height() as usize - 1;

    loop {
      // Assume x.key < key.
      let next = self.get_next(x, level);
      let is_next_null = next.is_null();

      if is_next_null || next.offset() == self.tail.offset() {
        // x.key < key < END OF LIST
        if level > 0 {
          // Can descend further to iterate closer to the end.
          level -= 1;
          continue;
        }

        // level == 0. Can't descend further. Let's return something that makes sense.
        if !less {
          return (None, false);
        }

        // Try to return x. Make sure it is not a head node.
        if x.offset() == self.head.offset() {
          return (None, false);
        }

        return (Some(x), false);
      }

      // let next_node = next.as_ref(&self.arena);
      let next_key = ty_ref::<K>(next.get_key(&self.arena));
      let cmp = self
        .cmp
        .query_compare_ref(&next_key, key)
        .reverse()
        .then_with(|| next.version().cmp(&version));

      match cmp {
        cmp::Ordering::Greater => {
          // x.key < next.key < key. We can continue to move right.
          x = next;
          continue;
        }
        cmp::Ordering::Equal => {
          // x.key < key == next.key.
          if allow_equal {
            return (Some(next), true);
          }

          if !less {
            // We want >, so go to base level to grab the next bigger node.
            return (Some(self.get_next(next, 0)), false);
          }

          // We want <. If not base level, we should go closer in the next level.
          if level > 0 {
            level -= 1;
            continue;
          }

          // On base level, Return x.
          return (Some(x), false);
        }
        // In other words, x.key < key < next.
        cmp::Ordering::Less => {
          if level > 0 {
            level -= 1;
            continue;
          }

          // On base level. Need to return something.
          if !less {
            return (Some(next), false);
          }

          // Try to return x. Make sure it is not a head node.
          if x.offset() == self.head.offset() {
            return (None, false);
          }

          return (Some(x), false);
        }
      }
    }
  }

  /// Find the place to insert the key.
  ///
  /// ## Safety
  /// - All initialized offsets in `ins` (`0..ins.height`) must belong to this skiplist's arena.
  unsafe fn find_splice<'c>(
    &'c self,
    version: Version,
    key: Either<&'c [u8], &K>,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    returned_when_found: bool,
  ) -> (bool, Option<Pointer>, Option<<A::Node as Node>::Pointer>)
  where
    C: TypeRefComparator<'c, K>,
  {
    let list_height = self.meta().height() as u32;
    let cached_height = ins.height;
    // Unconditionally invalidate the cached prefix before any link check, comparison,
    // or descent so an early return or comparator panic never leaves a torn splice cache.
    ins.height = 0;

    let fast_compress = !matches!(
      self.arena.options().compression_policy(),
      CompressionPolicy::None
    );

    let mut prev = self.head;
    let mut level = list_height as usize;
    let mut prev_found_key = None;

    if cached_height == list_height {
      let mut lvl = 0usize;
      while lvl < list_height as usize {
        let spl = ins.spl[lvl].assume_init();
        let spl_prev = self.node_from_offset(spl.prev);
        if self.get_next(spl_prev, lvl).offset() != spl.next {
          lvl += 1;
          continue;
        }

        if spl.prev != self.head.offset() {
          let (is_after, same_key) = self.key_is_after_node(spl_prev, version, key);
          if !is_after {
            level = list_height as usize;
            prev = self.head;
            prev_found_key = None;
            break;
          }
          if same_key && fast_compress {
            prev_found_key = Some(Pointer::new(spl_prev.key_offset(), spl_prev.key_size()));
          }
        }

        if spl.next != self.tail.offset() {
          let spl_next = self.node_from_offset(spl.next);
          if !self.key_is_before_node(spl_next, version, key) {
            level = list_height as usize;
            prev = self.head;
            prev_found_key = None;
            break;
          }
        }

        // `spl_prev < (key, version) < spl_next` strictly brackets the target at `lvl`.
        // Always run level 0 so duplicate keys and Fast-compression key reuse at `spl.next`
        // are caught while sequential tail appends do 0 extra key comparisons.
        prev = spl_prev;
        level = lvl.max(1);
        break;
      }
    }

    let mut found = false;
    let mut found_key = prev_found_key;
    for lvl in (0..level).rev() {
      let mut fr = self.find_splice_for_level(version, key, lvl, prev);
      if fr.splice.next.is_null() {
        fr.splice.next = self.tail;
      }

      found = fr.found;
      if let Some(fk) = fr.found_key {
        found_key.get_or_insert(fk);
      }
      if found && returned_when_found {
        return (found, found_key, fr.curr);
      }
      ins.spl[lvl].write(OffsetSplice {
        prev: fr.splice.prev.offset(),
        next: fr.splice.next.offset(),
      });
      prev = fr.splice.prev;
    }

    ins.height = list_height;
    (found, found_key, None)
  }

  /// Find the splice for the given level.
  ///
  /// ## Safety
  /// - `level` is less than `MAX_HEIGHT`.
  /// - `start` must be allocated by self's arena.
  unsafe fn find_splice_for_level<'c>(
    &'c self,
    version: Version,
    key: Either<&'c [u8], &K>,
    level: usize,
    start: <A::Node as Node>::Pointer,
  ) -> FindResult<<A::Node as Node>::Pointer>
  where
    C: TypeRefComparator<'c, K>,
  {
    let mut prev = start;
    let mut found_key = None;
    let fast_compress = !matches!(
      self.arena.options().compression_policy(),
      CompressionPolicy::None
    );

    loop {
      // Assume prev.key < key.
      let next = self.get_next(prev, level);
      if next.is_null() || next.offset() == self.tail.offset() {
        // Tail node, so done.
        return FindResult {
          splice: Splice { prev, next },
          found: false,
          found_key,
          curr: None,
        };
      }

      // offset is not zero, so we can safely dereference the next node ptr.
      let next_key = next.get_key(&self.arena);
      let cmp = compare_key(&self.cmp, key, next_key);

      match cmp {
        // Keep moving right on this level.
        cmp::Ordering::Greater => prev = next,
        // Done for this level, since prev.key < key < next.key.
        cmp::Ordering::Less => {
          return FindResult {
            splice: Splice { prev, next },
            found: false,
            found_key,
            curr: None,
          };
        }
        cmp::Ordering::Equal => match next.version().cmp(&version) {
          cmp::Ordering::Greater => {
            if fast_compress && found_key.is_none() {
              found_key = Some(Pointer::new(next.key_offset(), next.key_size()));
            }
            prev = next;
          }
          cmp::Ordering::Less => {
            if fast_compress && found_key.is_none() {
              found_key = Some(Pointer::new(next.key_offset(), next.key_size()));
            }
            return FindResult {
              splice: Splice { prev, next },
              found: false,
              found_key,
              curr: None,
            };
          }
          cmp::Ordering::Equal => {
            return FindResult {
              splice: Splice { prev, next },
              found: true,
              found_key: Some(Pointer::new(next.key_offset(), next.key_size())),
              curr: Some(next),
            };
          }
        },
      }
    }
  }

  /// Returns `(is_strictly_after, same_key)` relative to `nd` under skiplist ordering
  /// `(k1, v1) < (k2, v2)` iff `k1 < k2 || (k1 == k2 && v1 > v2)`.
  ///
  /// ## Safety
  /// - The caller must ensure that the node is allocated by the arena and is not null.
  unsafe fn key_is_after_node<'c>(
    &'c self,
    nd: <A::Node as Node>::Pointer,
    version: Version,
    key: Either<&'c [u8], &K>,
  ) -> (bool, bool)
  where
    C: TypeRefComparator<'c, K>,
  {
    let nd_key = self
      .arena
      .get_bytes(nd.key_offset() as usize, nd.key_size() as usize);
    match compare_key(&self.cmp, key, nd_key) {
      cmp::Ordering::Less => (false, false),
      cmp::Ordering::Greater => (true, false),
      cmp::Ordering::Equal => (
        matches!(version.cmp(&nd.version()), cmp::Ordering::Less),
        true,
      ),
    }
  }

  /// Returns `true` iff `(key, version)` strictly precedes `nd` under skiplist ordering.
  ///
  /// ## Safety
  /// - The caller must ensure that the node is allocated by the arena and is not null.
  unsafe fn key_is_before_node<'c>(
    &'c self,
    nd: <A::Node as Node>::Pointer,
    version: Version,
    key: Either<&'c [u8], &K>,
  ) -> bool
  where
    C: TypeRefComparator<'c, K>,
  {
    let nd_key = self
      .arena
      .get_bytes(nd.key_offset() as usize, nd.key_size() as usize);
    match compare_key(&self.cmp, key, nd_key) {
      cmp::Ordering::Less => true,
      cmp::Ordering::Greater => false,
      cmp::Ordering::Equal => matches!(version.cmp(&nd.version()), cmp::Ordering::Greater),
    }
  }

  #[inline]
  fn validate(&self, height: Height, klen: usize, vlen: usize) -> Result<(), Error> {
    if self.arena.read_only() {
      return Err(Error::read_only());
    }

    let max_height = self.arena.max_height();
    if height < 1 || height > max_height {
      return Err(Error::invalid_height(height, max_height));
    }

    let max_key_size = self.arena.max_key_size();
    if klen > max_key_size {
      return Err(Error::invalid_key_size(klen, max_key_size));
    }

    let max_value_size = self.arena.max_value_size();
    if vlen > max_value_size {
      return Err(Error::invalid_value_size(vlen, max_value_size));
    }

    let entry_size = (vlen as u64 + klen as u64) + <A::Node as Node>::size(height.to_u8()) as u64;
    if entry_size > u32::MAX as u64 {
      return Err(Error::invalid_entry_size(entry_size, u32::MAX as u64));
    }

    Ok(())
  }

  #[allow(clippy::too_many_arguments)]
  fn update_with_source<'a, 'c, E, S, VF>(
    &'a self,
    src: &mut S,
    version: Version,
    height: u32,
    key: Key<'a, 'c, K, A>,
    value_input: Option<ValueInput<'_, VF>>,
    success: Ordering,
    failure: Ordering,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    upsert: bool,
  ) -> Result<UpdateOk<'a, K, V, C, A, R>, Among<K::Error, E, Error>>
  where
    'a: 'c,
    C: TypeRefComparator<'c, K>,
    S: AllocSource<A::Allocator>,
    VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
  {
    let is_remove = key.is_remove();
    // SAFETY: `key` remains alive across `find_splice`, and any initialized offsets in `ins`
    // belong to this skiplist's arena.
    let (found, found_key, ptr) =
      unsafe { self.find_splice(version, key.as_slice_for(), ins, true) };

    if found {
      drop(key);
      let node_ptr = ptr.expect("the NodePtr cannot be `None` when we found");
      let old = EntryRef::from_node(version, node_ptr, self, None, None);

      if upsert {
        return unsafe {
          self
            .upsert_existing(
              src,
              version,
              old,
              node_ptr,
              is_remove,
              value_input,
              success,
              failure,
            )
            .map_err(Among::from_either_to_middle_right)
        };
      }
      return Ok(Either::Left(if old.tombstone() { None } else { Some(old) }));
    }

    #[cfg(all(test, feature = "std"))]
    if self.yield_now {
      // Add delay to make it easier to test race between this thread
      // and another thread that sees the intermediate state between
      // finding the splice and using it.
      std::thread::yield_now();
    }

    let k = match found_key {
      None => key,
      Some(k) => {
        drop(key);
        if is_remove {
          Key::remove_pointer(&self.arena, k)
        } else {
          Key::pointer(&self.arena, k)
        }
      }
    };

    let (unlinked_node, mut guard) = self.new_node(src, version, height, k, value_input)?;

    let valid_spl_height = ins.height as usize;
    // Clear cached splice height before linking so any early return or comparator unwind
    // during CAS retries never leaves a partially advanced multi-level finger.
    ins.height = 0;

    // We always insert from the base level and up. After you add a node in base
    // level, we cannot create a node in the level above because it would have
    // discovered the node in the base level.
    for (i, spl_slot) in ins.spl.iter_mut().enumerate().take(height as usize) {
      let (mut prev, mut next) = if i < valid_spl_height {
        let spl = unsafe { spl_slot.assume_init() };
        unsafe {
          (
            self.node_from_offset(spl.prev),
            self.node_from_offset(spl.next),
          )
        }
      } else {
        (self.head, self.tail)
      };

      // +----------------+     +------------+     +----------------+
      // |      prev      |     |     nd     |     |      next      |
      // | prevNextOffset |---->|            |     |                |
      // |                |<----| prevOffset |     |                |
      // |                |     | nextOffset |---->|                |
      // |                |     |            |<----| nextPrevOffset |
      // +----------------+     +------------+     +----------------+
      //
      // 1. Initialize prevOffset and nextOffset to point to prev and next.
      // 2. CAS prevNextOffset to repoint from next to nd.
      // 3. CAS nextPrevOffset to repoint from prev to nd.
      unsafe {
        loop {
          let prev_offset = prev.offset();
          let next_offset = next.offset();
          unlinked_node.write_tower(&self.arena, i, prev_offset, next_offset);

          // Check whether next has an updated link to prev. If it does not,
          // that can mean one of two things:
          //   1. The thread that added the next node hasn't yet had a chance
          //      to add the prev link (but will shortly).
          //   2. Another thread has added a new node between prev and next.
          //
          // Safety: we already check next is not null
          let next_prev_offset = next.prev_offset(&self.arena, i);
          if next_prev_offset != prev_offset {
            // Determine whether #1 or #2 is true by checking whether prev
            // is still pointing to next. As long as the atomic operations
            // have at least acquire/release semantics (no need for
            // sequential consistency), this works, as it is equivalent to
            // the "publication safety" pattern.
            let prev_next_offset = prev.next_offset(&self.arena, i);
            if prev_next_offset == next_offset {
              // Case #1 holds: help update `next.prev_offset` to `prev_offset`.
              // Release carries forward happens-before from `prev`'s publication
              // (Acquire-loaded above) to backward traversals reading `next.prev_offset`.
              let _ = next.cas_prev_offset(
                &self.arena,
                i,
                next_prev_offset,
                prev_offset,
                Ordering::Release,
                Ordering::Relaxed,
              );
            }
          }

          // Release publishes `unlinked_node`'s key, value, metadata, and level-`i`
          // tower links to forward traversals Acquire-loading `prev.next_offset`.
          match prev.cas_next_offset(
            &self.arena,
            i,
            next_offset,
            unlinked_node.offset(),
            Ordering::Release,
            Ordering::Relaxed,
          ) {
            Ok(_) => {
              if i == 0 {
                guard.disarm_published();
              }

              // Managed to insert nd between prev and next, so update the next
              // node's prev link and go to the next level.
              #[cfg(all(test, feature = "std"))]
              if self.yield_now {
                // Add delay to make it easier to test race between this thread
                // and another thread that sees the intermediate state between
                // setting next and setting prev.
                std::thread::yield_now();
              }

              // Release publishes `unlinked_node` to backward traversals Acquire-loading
              // `next.prev_offset` and orders this link after `prev.cas_next_offset`.
              let _ = next.cas_prev_offset(
                &self.arena,
                i,
                prev_offset,
                unlinked_node.offset(),
                Ordering::Release,
                Ordering::Relaxed,
              );

              spl_slot.write(OffsetSplice {
                prev: unlinked_node.offset(),
                next: next_offset,
              });
              break;
            }
            Err(_) => {
              // CAS failed. We need to recompute prev and next. It is unlikely to
              // be helpful to try to use a different level as we redo the search,
              // because it is unlikely that lots of nodes are inserted between prev
              // and next.
              let mut fr = self.find_splice_for_level(
                version,
                Either::Left(unlinked_node.get_key(&self.arena)),
                i,
                prev,
              );
              if fr.splice.next.is_null() {
                fr.splice.next = self.tail;
              }
              if fr.found {
                if i != 0 {
                  panic!("how can another thread have inserted a node at a non-base level?");
                }

                let node_ptr = fr
                  .curr
                  .expect("the current should not be `None` when we found");
                let old = EntryRef::from_node(version, node_ptr, self, None, None);

                if upsert {
                  if is_remove {
                    guard.dealloc_all();
                    return Ok(self.clear_existing_value(version, node_ptr, success, failure));
                  } else if guard.inline_value().is_some() {
                    let (new_val_off, new_val_len) = guard.dealloc_prefix_keep_value();
                    node_ptr.update_value(&self.arena, new_val_off, new_val_len);
                    return Ok(Either::Left(if old.tombstone() { None } else { Some(old) }));
                  } else {
                    guard.dealloc_all();
                    node_ptr.update_value(&self.arena, node_ptr.offset(), 0);
                    return Ok(Either::Left(if old.tombstone() { None } else { Some(old) }));
                  }
                }

                guard.dealloc_all();
                return Ok(Either::Left(if old.tombstone() { None } else { Some(old) }));
              }

              if i == 0 {
                if let Some(p) = fr.found_key {
                  // Only safe before level-0 publication while `unlinked_node` is not yet reachable.
                  guard.reuse_key(&unlinked_node, p, height as u8);
                }
              }

              prev = fr.splice.prev;
              next = fr.splice.next;
            }
          }
        }
      }
    }

    ins.height = (valid_spl_height as u32).max(height);

    let meta = self.meta();
    meta.increase_len();
    meta.update_maximum_version(version);
    meta.update_minimum_version(version);

    Ok(Either::Left(None))
  }

  #[inline]
  unsafe fn clear_existing_value<'a>(
    &'a self,
    version: Version,
    old_node: <A::Node as Node>::Pointer,
    success: Ordering,
    failure: Ordering,
  ) -> UpdateOk<'a, K, V, C, A, R> {
    match old_node.clear_value(&self.arena, success, failure) {
      Ok(_) => Either::Left(None),
      Err((offset, len)) => Either::Right(Err(EntryRef::from_node_with_pointer(
        version,
        old_node,
        self,
        ValuePointerType::new(offset, len),
        None,
        None,
      ))),
    }
  }

  #[allow(clippy::too_many_arguments)]
  unsafe fn upsert_existing<'a, E, S, VF>(
    &'a self,
    src: &mut S,
    version: Version,
    old: EntryRef<'a, K, V, MaybeTombstone, C, A, R>,
    old_node: <A::Node as Node>::Pointer,
    is_remove: bool,
    value_input: Option<ValueInput<'_, VF>>,
    success: Ordering,
    failure: Ordering,
  ) -> Result<UpdateOk<'a, K, V, C, A, R>, Either<E, Error>>
  where
    S: AllocSource<A::Allocator>,
    VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
  {
    if is_remove {
      Ok(self.clear_existing_value(version, old_node, success, failure))
    } else {
      self
        .arena
        .allocate_and_update_value(src, &old_node, value_input.unwrap())
        .map(|_| Either::Left(if old.tombstone() { None } else { Some(old) }))
    }
  }
}

#[inline]
fn compare_key<'c, K, C>(cmp: &C, this: Either<&'c [u8], &K>, other: &'c [u8]) -> cmp::Ordering
where
  K: ?Sized + Type,
  C: TypeRefComparator<'c, K>,
{
  match this {
    Either::Right(key) => cmp.compare_ref(key, &ty_ref::<K>(other)),
    Either::Left(key) => cmp.compare_refs(&ty_ref::<K>(key), &ty_ref::<K>(other)),
  }
}

pub(crate) enum Key<'a, 'c, K: ?Sized, A: Allocator> {
  Structured(&'c K),
  Occupied(&'c [u8]),
  Vacant(VacantKeyGuard<'a, A>),
  Pointer { arena: &'a A, offset: u32, len: u32 },
  RemoveStructured(&'c K),
  Remove(&'c [u8]),
  RemoveVacant(VacantKeyGuard<'a, A>),
  RemovePointer { arena: &'a A, offset: u32, len: u32 },
}

impl<'a, 'c, K: ?Sized + Type, A: Allocator> Key<'a, 'c, K, A> {
  #[inline]
  pub(crate) fn from_either(remove: bool, src: Either<&'c K, &'c [u8]>) -> Self {
    match src {
      Either::Left(k) => {
        if remove {
          k.as_encoded()
            .map_or_else(|| Self::RemoveStructured(k), Self::Remove)
        } else {
          k.as_encoded()
            .map_or_else(|| Self::Structured(k), Self::Occupied)
        }
      }
      Either::Right(k) => {
        if remove {
          Self::Remove(k)
        } else {
          Self::Occupied(k)
        }
      }
    }
  }

  /// Returns the number of key bytes this key writes into the arena.
  ///
  /// Pre-encoded keys report the length of the slice actually copied, never
  /// `Type::encoded_len`, so size validation always covers the stored bytes.
  #[inline]
  pub(crate) fn encoded_len(&self) -> usize {
    match self {
      Self::Structured(k) | Self::RemoveStructured(k) => K::encoded_len(k),
      Self::Occupied(raw) | Self::Remove(raw) => raw.len(),
      Self::Vacant(guard) | Self::RemoveVacant(guard) => guard.span().len as usize,
      Self::Pointer { len, .. } | Self::RemovePointer { len, .. } => *len as usize,
    }
  }

  /// Returns a comparable key view at lifetime `'c` (`'a: 'c`).
  ///
  /// # Safety
  /// The caller must keep `self` alive (not drop any contained `VacantKeyGuard`) for the
  /// entire time the returned slice is read.
  #[inline]
  unsafe fn as_slice_for(&self) -> Either<&'c [u8], &'c K>
  where
    'a: 'c,
  {
    match self {
      Self::Structured(k) | Self::RemoveStructured(k) => Either::Right(*k),
      Self::Occupied(key) | Self::Remove(key) => Either::Left(*key),
      Self::Vacant(guard) | Self::RemoveVacant(guard) => {
        Either::Left(guard.as_bytes_arena_lifetime())
      }
      Self::Pointer { arena, offset, len } | Self::RemovePointer { arena, offset, len } => {
        Either::Left(arena.get_bytes(*offset as usize, *len as usize))
      }
    }
  }
}

impl<K: ?Sized, A: Allocator> Key<'_, '_, K, A> {
  /// Returns `true` if the key is a remove operation.
  #[inline]
  pub(crate) fn is_remove(&self) -> bool {
    matches!(
      self,
      Self::RemoveStructured(_)
        | Self::Remove(_)
        | Self::RemoveVacant(_)
        | Self::RemovePointer { .. }
    )
  }
}

impl<'a, K: ?Sized, A: Allocator> Key<'a, '_, K, A> {
  #[inline]
  const fn pointer(arena: &'a A, pointer: Pointer) -> Self {
    Self::Pointer {
      arena,
      offset: pointer.offset,
      len: pointer.size,
    }
  }

  #[inline]
  const fn remove_pointer(arena: &'a A, pointer: Pointer) -> Self {
    Self::RemovePointer {
      arena,
      offset: pointer.offset,
      len: pointer.size,
    }
  }
}
