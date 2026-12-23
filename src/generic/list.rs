use core::{cmp, marker::PhantomData, ops::Bound, sync::atomic::Ordering};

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
    slice_key, AllocSource, Allocator, KeyInput, Link, Meta, Node, NodePointer, Pointer,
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
  types::{internal::ValuePointer, Height},
  Header, Inserter, OffsetSplice, Splice, Transfer, Version, REMOVE,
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
      while curr.offset() != self.tail.offset() {
        let (klen, h) = crate::decode_key_size_and_height(curr.key_size_and_height());
        live += <A::Node as Node>::size(h) as u32;
        if klen > 0 && seen_keys.insert(curr.key_offset()) {
          live += klen;
        }
        let vp = curr.get_value_pointer();
        if vp.value_len == 0 {
          assert!(
            vp.value_offset <= allocated,
            "empty value offset {} exceeds allocated {}",
            vp.value_offset,
            allocated
          );
        } else if vp.value_len != REMOVE {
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
      while curr.offset() != self.tail.offset() {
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
      while curr.offset() != self.tail.offset() {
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
        self.get_prev(self.tail, 0).offset(),
        prev.offset(),
        "tail level 0 prev link mismatch"
      );

      for lvl in 1..max_h {
        let mut prev_l = self.head;
        let mut curr_l = self.get_next(self.head, lvl);
        let mut l0_pos = 0usize;
        while curr_l.offset() != self.tail.offset() {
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
  /// ## Safety
  ///
  /// - `nd` must be a node of this list other than the tail, and its tower higher than `level`.
  #[inline]
  unsafe fn get_next(
    &self,
    nd: <A::Node as Node>::Pointer,
    level: usize,
  ) -> <A::Node as Node>::Pointer {
    self.arena.node_at(nd.link(level).next_offset())
  }

  /// ## Safety
  ///
  /// - `nd` must be a node of this list other than the head, and its tower higher than `level`.
  #[inline]
  unsafe fn get_prev(
    &self,
    nd: <A::Node as Node>::Pointer,
    level: usize,
  ) -> <A::Node as Node>::Pointer {
    self.arena.node_at(nd.link(level).prev_offset())
  }

  /// Returns the key of `nd`.
  ///
  /// ## Safety
  ///
  /// - `nd` must be a node of this list.
  #[inline]
  unsafe fn key_of<'a>(&'a self, nd: <A::Node as Node>::Pointer) -> K::Ref<'a> {
    ty_ref::<K>(nd.get_key(&self.arena))
  }

  /// Walks forward from `nd` to the next entry that is visible at `version`, and returns it.
  ///
  /// A state that knows no tombstones wants one entry for each key: its newest visible version,
  /// unless that is a tombstone. It gets nothing for the key `last`, which it had before.
  ///
  /// The comparator can call keys equivalent that it puts in an order. They are one key here, and of
  /// all their entries in the range the first visible one counts.
  ///
  /// `beyond` is asked about every node on the way, visible or not, and ends the walk. So nothing
  /// but the first node behind a range is ever looked at.
  ///
  /// ## Safety
  ///
  /// - `nd` must be a node of this list.
  #[inline]
  unsafe fn walk_next<'a, S>(
    &'a self,
    mut nd: <A::Node as Node>::Pointer,
    version: Version,
    last: Option<K::Ref<'a>>,
    beyond: impl Fn(&K::Ref<'a>, Version) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
    C: TypeRefEquivalentor<'a, K>,
  {
    // The first visible entry of this key was met already.
    let mut settled = last;

    while nd.offset() != self.tail.offset() {
      let key = self.key_of(nd);
      if beyond(&key, nd.version()) {
        return None;
      }

      if nd.version() <= version
        && !(S::ALWAYS_VALID && settled.is_some_and(|k| self.cmp.equivalent_refs(&k, &key)))
      {
        // Loaded once: another thread can remove the entry at any time.
        let value = nd.get_value_pointer();
        if !S::ALWAYS_VALID || value.value_len != REMOVE {
          return Some(EntryRef::new(version, nd, self, value, Some(key)));
        }
        settled = Some(key);
      }

      nd = self.get_next(nd, 0);
    }
    None
  }

  /// Walks backward from `nd`, as [`walk_next`](Self::walk_next) does forward. Leaves in `nd` where
  /// the next walk goes on: before everything that has the key of the entry.
  ///
  /// ## Safety
  ///
  /// - `nd` must be a node of this list.
  #[inline]
  unsafe fn walk_prev<'a, S>(
    &'a self,
    nd: &mut <A::Node as Node>::Pointer,
    version: Version,
    last: Option<K::Ref<'a>>,
    beyond: impl Fn(&K::Ref<'a>, Version) -> bool,
  ) -> Option<EntryRef<'a, K, V, S, C, A, R>>
  where
    S: Transfer<'a, LazyRef<'a, V>>,
    C: TypeRefEquivalentor<'a, K>,
  {
    while nd.offset() != self.head.offset() {
      let mut found = *nd;
      let mut key = self.key_of(found);
      if beyond(&key, found.version()) {
        return None;
      }
      *nd = self.get_prev(found, 0);

      if found.version() <= version
        && !(S::ALWAYS_VALID && last.is_some_and(|k| self.cmp.equivalent_refs(&k, &key)))
      {
        // The entries of a key come last first this way. One that is not visible can stand anywhere
        // among equivalent keys, and some of them can stand before the range.
        while S::ALWAYS_VALID && nd.offset() != self.head.offset() {
          let earlier = self.key_of(*nd);
          if !self.cmp.equivalent_refs(&earlier, &key) {
            break;
          }
          if nd.version() <= version {
            if beyond(&earlier, nd.version()) {
              break;
            }
            found = *nd;
            key = earlier;
          }
          *nd = self.get_prev(*nd, 0);
        }

        let value = found.get_value_pointer();
        if !S::ALWAYS_VALID || value.value_len != REMOVE {
          return Some(EntryRef::new(version, found, self, value, Some(key)));
        }
      }
    }
    None
  }

  /// Goes down from the highest level to a place on the bottom level, and returns the nodes on both
  /// sides of it. The first can be the head of the list and the second its tail.
  ///
  /// `side` says where a node stands: `Less` is before the place, `Greater` is behind it. `Equal`
  /// ends the search at once, and that node is returned as the second.
  ///
  /// The node that ends the walk on one level is mostly the next one on the level below as well. It
  /// is known by its offset and not asked about again.
  #[inline]
  unsafe fn descend<'a>(
    &'a self,
    mut side: impl FnMut(&K::Ref<'a>, <A::Node as Node>::Pointer) -> cmp::Ordering,
  ) -> (<A::Node as Node>::Pointer, <A::Node as Node>::Pointer) {
    let tail = self.tail;
    let mut prev = self.head;
    let mut next = tail;
    for level in (0..self.meta().height() as usize).rev() {
      loop {
        let nd = self.get_next(prev, level);
        if nd.offset() == next.offset() {
          break;
        }
        // Reached without `next` on the way only if the comparator contradicts itself.
        if nd.offset() == tail.offset() {
          next = tail;
          break;
        }
        match side(&self.key_of(nd), nd) {
          cmp::Ordering::Less => prev = nd,
          cmp::Ordering::Equal => return (prev, nd),
          cmp::Ordering::Greater => {
            next = nd;
            break;
          }
        }
      }
    }
    (prev, next)
  }

  /// Finds the first node that is not before `(key, version)`, and says whether it has that key.
  /// Then it is the newest version of the key that is visible at `version`.
  #[inline]
  unsafe fn find_ge<'a, Q>(
    &'a self,
    version: Version,
    key: &Q,
  ) -> (<A::Node as Node>::Pointer, bool)
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    let mut same_key = false;
    let (_, next) = self.descend(|nd_key, nd| {
      self.cmp.query_compare_ref(nd_key, key).then_with(|| {
        // The newer version stands first.
        let side = version.cmp(&nd.version());
        same_key |= side.is_ge();
        side
      })
    });
    (next, same_key && next.offset() != self.tail.offset())
  }

  /// Finds the last node before all versions of `key`, and the first one that is not.
  #[inline]
  unsafe fn split_before<'a, Q>(
    &'a self,
    key: &Q,
  ) -> (<A::Node as Node>::Pointer, <A::Node as Node>::Pointer)
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    self.descend(|nd_key, _| {
      self
        .cmp
        .query_compare_ref(nd_key, key)
        .then(cmp::Ordering::Greater)
    })
  }

  /// Finds the last version of `key`, or the last node before it, and the first node behind them.
  #[inline]
  unsafe fn split_after<'a, Q>(
    &'a self,
    key: &Q,
  ) -> (<A::Node as Node>::Pointer, <A::Node as Node>::Pointer)
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    self.descend(|nd_key, _| {
      self
        .cmp
        .query_compare_ref(nd_key, key)
        .then(cmp::Ordering::Less)
    })
  }

  /// Finds the first node that `start` admits, or the tail. Of its key, versions newer than
  /// `version` can be left out.
  #[inline]
  unsafe fn first_from<'a, Q>(
    &'a self,
    version: Version,
    start: Bound<&Q>,
  ) -> <A::Node as Node>::Pointer
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    match start {
      Bound::Included(key) => self.find_ge(version, key).0,
      Bound::Excluded(key) => self.split_after(key).1,
      Bound::Unbounded => self.get_next(self.head, 0),
    }
  }

  /// Finds the last node that `end` admits, or the head.
  #[inline]
  unsafe fn last_to<'a, Q>(&'a self, end: Bound<&Q>) -> <A::Node as Node>::Pointer
  where
    Q: ?Sized,
    C: TypeRefQueryComparator<'a, K, Q>,
  {
    match end {
      Bound::Included(key) => self.split_after(key).0,
      Bound::Excluded(key) => self.split_before(key).0,
      Bound::Unbounded => self.get_prev(self.tail, 0),
    }
  }

  /// Finds the place of a key and version on every level and leaves it in `ins`.
  ///
  /// Returns the node that has both already as an error, and `ins` is empty then. Otherwise returns
  /// the bytes of the key if another version has them and the options say to share them.
  ///
  /// ## Safety
  ///
  /// - What `ins` holds must come from this list.
  unsafe fn find_splice<'c>(
    &'c self,
    version: Version,
    key: Either<&'c [u8], &K>,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
  ) -> Result<Option<Pointer>, <A::Node as Node>::Pointer>
  where
    C: TypeRefComparator<'c, K>,
  {
    let list_height = self.meta().height() as usize;
    // Emptied before anything can return or a comparator can panic. Splices are of use only if all
    // levels belong to the same place.
    let cached_height = core::mem::take(&mut ins.height) as usize;

    let mut level = list_height;
    let mut prev = self.head;
    let mut next = self.tail;
    let mut found_key = None;

    // The place of the last insert, on the lowest level where no other node came between its two
    // nodes since. If the new place is between them as well, it is so on every level above, and the
    // search begins here. Otherwise it begins at the top.
    if cached_height == list_height {
      for (lvl, spl) in ins.spl.iter().enumerate().take(list_height) {
        let spl = spl.assume_init();
        let spl_prev = self.arena.node_at(spl.prev);
        if spl_prev.link(lvl).next_offset() != spl.next {
          continue;
        }

        let spl_next = self.arena.node_at(spl.next);
        let before = if spl.prev == self.head.offset() {
          cmp::Ordering::Less
        } else {
          self.compare_node(spl_prev, version, key, &mut found_key)
        };
        let behind = if before.is_ge() || spl.next == self.tail.offset() {
          cmp::Ordering::Greater
        } else {
          self.compare_node(spl_next, version, key, &mut found_key)
        };
        if before.is_lt() && behind.is_gt() {
          (level, prev, next) = (lvl, spl_prev, spl_next);
        }
        break;
      }
    }

    for lvl in (0..level).rev() {
      let splice = self.find_splice_for_level(version, key, lvl, prev, next);
      if let Some(found) = splice.found {
        return Err(found);
      }
      found_key = found_key.or(splice.found_key);
      (prev, next) = (splice.prev, splice.next);
      ins.spl[lvl].write(OffsetSplice {
        prev: prev.offset(),
        next: next.offset(),
      });
    }

    ins.height = list_height as u32;
    Ok(found_key)
  }

  /// Finds the place of a key and version on one level, walking from `prev`. `next` is a node that
  /// is known to be behind the place, or the tail.
  ///
  /// ## Safety
  ///
  /// - `prev` and `next` must be nodes of this list, and the tower of `prev` higher than `level`.
  unsafe fn find_splice_for_level<'c>(
    &'c self,
    version: Version,
    key: Either<&'c [u8], &K>,
    level: usize,
    mut prev: <A::Node as Node>::Pointer,
    mut next: <A::Node as Node>::Pointer,
  ) -> Splice<<A::Node as Node>::Pointer>
  where
    C: TypeRefComparator<'c, K>,
  {
    let mut found = None;
    let mut found_key = None;
    loop {
      let nd = self.get_next(prev, level);
      if nd.offset() == next.offset() {
        break;
      }
      // Reached without `next` on the way only if the comparator contradicts itself.
      if nd.offset() == self.tail.offset() {
        next = nd;
        break;
      }
      match self.compare_node(nd, version, key, &mut found_key) {
        cmp::Ordering::Less => {
          prev = nd;
          continue;
        }
        cmp::Ordering::Equal => found = Some(nd),
        cmp::Ordering::Greater => {}
      }
      next = nd;
      break;
    }
    Splice {
      prev,
      next,
      found,
      found_key,
    }
  }

  /// Says where `nd` stands relative to a key and version. If it has the key and the options say to
  /// share the bytes of a key among its versions, they are left in `found_key`.
  ///
  /// ## Safety
  ///
  /// - `nd` must be an entry of this list, not one of its ends.
  #[inline]
  unsafe fn compare_node<'c>(
    &'c self,
    nd: <A::Node as Node>::Pointer,
    version: Version,
    key: Either<&'c [u8], &K>,
    found_key: &mut Option<Pointer>,
  ) -> cmp::Ordering
  where
    C: TypeRefComparator<'c, K>,
  {
    let nd_key = self.key_of(nd);
    match key {
      Either::Left(key) => self.cmp.compare_refs(&nd_key, &ty_ref::<K>(key)),
      Either::Right(key) => self.cmp.compare_ref(key, &nd_key).reverse(),
    }
    .then_with(|| {
      if self.arena.options().compression_policy() != CompressionPolicy::None {
        *found_key = Some(Pointer::new(nd.key_offset(), nd.key_size()));
      }
      // The newer version stands first.
      version.cmp(&nd.version())
    })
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
    let found_key = match unsafe { self.find_splice(version, key.as_slice_for(), ins) } {
      Ok(found_key) => found_key,
      Err(node) => {
        drop(key);
        let value = node.get_value_pointer();
        // A removed entry has no value to keep, so it gets the new one.
        let inserts = !is_remove && value.value_len == REMOVE;
        if !upsert && !inserts {
          return Ok(Either::Left(self.entry(version, node, value)));
        }
        if is_remove {
          return Ok(self.clear_existing_value(version, node, success, failure));
        }
        let removed = (!upsert).then_some(value);
        return self
          .arena
          .allocate_and_update_value(src, &node, value_input.unwrap(), removed)
          .map(|replaced| Either::Left(self.entry(version, node, replaced)))
          .map_err(Among::from_either_to_middle_right);
      }
    };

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
        unsafe {
          let spl = spl_slot.assume_init();
          (self.arena.node_at(spl.prev), self.arena.node_at(spl.next))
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
          // Nobody else sees this level of the node yet. The CAS below publishes both links.
          let link = unlinked_node.link(i);
          link.store_prev_offset(prev_offset, Ordering::Relaxed);
          link.store_next_offset(next_offset, Ordering::Relaxed);

          // Check whether next has an updated link to prev. If it does not,
          // that can mean one of two things:
          //   1. The thread that added the next node hasn't yet had a chance
          //      to add the prev link (but will shortly).
          //   2. Another thread has added a new node between prev and next.
          let next_prev_offset = next.link(i).prev_offset();
          if next_prev_offset != prev_offset {
            // Determine whether #1 or #2 is true by checking whether prev
            // is still pointing to next. As long as the atomic operations
            // have at least acquire/release semantics (no need for
            // sequential consistency), this works, as it is equivalent to
            // the "publication safety" pattern.
            let prev_next_offset = prev.link(i).next_offset();
            if prev_next_offset == next_offset {
              // Case #1 holds: help update `next.prev_offset` to `prev_offset`.
              // Release carries forward happens-before from `prev`'s publication
              // (Acquire-loaded above) to backward traversals reading `next.prev_offset`.
              let _ = next.link(i).cas_prev_offset(
                next_prev_offset,
                prev_offset,
                Ordering::Release,
                Ordering::Relaxed,
              );
            }
          }

          // Release publishes `unlinked_node`'s key, value, metadata, and level-`i`
          // tower links to forward traversals Acquire-loading `prev.next_offset`.
          match prev.link(i).cas_next_offset(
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
              let _ = next.link(i).cas_prev_offset(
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
              //
              // `next` is still behind the place: nodes are only ever added.
              let splice = self.find_splice_for_level(
                version,
                Either::Left(unlinked_node.get_key(&self.arena)),
                i,
                prev,
                next,
              );
              if let Some(node) = splice.found {
                if i != 0 {
                  panic!("how can another thread have inserted a node at a non-base level?");
                }

                let value = node.get_value_pointer();
                let inserts = !is_remove && value.value_len == REMOVE;
                if !upsert && !inserts {
                  guard.dealloc_all();
                  return Ok(Either::Left(self.entry(version, node, value)));
                }
                if is_remove {
                  guard.dealloc_all();
                  return Ok(self.clear_existing_value(version, node, success, failure));
                }
                let (offset, len) = if guard.inline_value().is_some() {
                  guard.dealloc_prefix_keep_value()
                } else {
                  guard.dealloc_all();
                  (node.offset(), 0)
                };
                if upsert {
                  let replaced = node.update_value(&self.arena, offset, len);
                  return Ok(Either::Left(self.entry(version, node, replaced)));
                }
                let value = match node.insert_value(value, offset, len) {
                  Ok(()) => value,
                  Err(current) => {
                    if len > 0 {
                      // No entry has these bytes.
                      self.arena.dealloc(offset, len);
                    }
                    current
                  }
                };
                return Ok(Either::Left(self.entry(version, node, value)));
              }

              if i == 0 {
                if let Some(p) = splice.found_key {
                  // Only safe before level-0 publication while `unlinked_node` is not yet reachable.
                  guard.reuse_key(&unlinked_node, p, height as u8);
                }
              }

              prev = splice.prev;
              next = splice.next;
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
  fn clear_existing_value<'a>(
    &'a self,
    version: Version,
    node: <A::Node as Node>::Pointer,
    success: Ordering,
    failure: Ordering,
  ) -> UpdateOk<'a, K, V, C, A, R> {
    match node.clear_value(&self.arena, success, failure) {
      Ok(()) => Either::Left(None),
      Err(current) => Either::Right(Err(EntryRef::new(version, node, self, current, None))),
    }
  }

  /// Returns the entry of `node` with the value that it had at `value`, `None` for a tombstone.
  #[inline]
  fn entry<'a>(
    &'a self,
    version: Version,
    node: <A::Node as Node>::Pointer,
    value: ValuePointer,
  ) -> Option<EntryRef<'a, K, V, MaybeTombstone, C, A, R>> {
    (value.value_len != REMOVE).then(|| EntryRef::new(version, node, self, value, None))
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
