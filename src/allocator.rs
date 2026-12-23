use dbutils::buffer::VacantBuffer;
use either::Either;
use rarena_allocator::offset::{
  Allocator as ArenaAllocator, Buffer, ContiguousLayout, ContiguousReservation, PublishedSpan,
  SubBump, SubBumpOwned, VacantBuffer as ArenaVacantBuffer,
};

use super::{
  decode_key_size_and_height, encode_key_size_and_height,
  error::{ArenaError, Error},
  options::Options,
  types::{internal::ValuePointer as ValuePointerType, Height},
  Version, REMOVE,
};

use core::{
  marker::PhantomData,
  mem::{self, MaybeUninit},
  ptr::NonNull,
  sync::atomic::Ordering,
};

/// The allocator used to allocate nodes in the `SkipMap`.
pub trait Allocator: Sealed {}

impl<T> Allocator for T where T: Sealed {}

pub(crate) use sealed::*;

mod sealed {
  use core::{ops::Deref, ptr};

  use among::Among;

  use crate::{internal::Flags, Header};

  use super::*;

  /// Allocation source unifying direct `&Arena` access with per-writer `SubBump` handles.
  pub trait AllocSource<A: ArenaAllocator> {
    fn alloc_contiguous(
      &mut self,
      layout: &ContiguousLayout,
    ) -> Result<ContiguousReservation<'_, A>, ArenaError>;

    fn alloc_uninit(&mut self, size: u32) -> Result<ArenaVacantBuffer<'_, A>, ArenaError>;
  }

  impl<A: ArenaAllocator> AllocSource<A> for &A {
    #[inline(always)]
    fn alloc_contiguous(
      &mut self,
      layout: &ContiguousLayout,
    ) -> Result<ContiguousReservation<'_, A>, ArenaError> {
      (*self).alloc_contiguous(layout)
    }

    #[inline(always)]
    fn alloc_uninit(&mut self, size: u32) -> Result<ArenaVacantBuffer<'_, A>, ArenaError> {
      (*self).alloc_uninit(size)
    }
  }

  impl<A: ArenaAllocator> AllocSource<A> for SubBump<'_, A> {
    #[inline(always)]
    fn alloc_contiguous(
      &mut self,
      layout: &ContiguousLayout,
    ) -> Result<ContiguousReservation<'_, A>, ArenaError> {
      SubBump::alloc_contiguous(self, layout)
    }

    #[inline(always)]
    fn alloc_uninit(&mut self, size: u32) -> Result<ArenaVacantBuffer<'_, A>, ArenaError> {
      SubBump::alloc_uninit(self, size)
    }
  }

  impl<A: ArenaAllocator> AllocSource<A> for SubBumpOwned<A> {
    #[inline(always)]
    fn alloc_contiguous(
      &mut self,
      layout: &ContiguousLayout,
    ) -> Result<ContiguousReservation<'_, A>, ArenaError> {
      SubBumpOwned::alloc_contiguous(self, layout)
    }

    #[inline(always)]
    fn alloc_uninit(&mut self, size: u32) -> Result<ArenaVacantBuffer<'_, A>, ArenaError> {
      SubBumpOwned::alloc_uninit(self, size)
    }
  }

  /// Two-lane key encoder: pre-encoded byte slices copy directly into uninitialized arena
  /// storage without zero-filling, while builder closures receive a zeroed `VacantBuffer`.
  pub enum KeyInput<'a, F> {
    Slice(&'a [u8]),
    Builder { max_size: u32, fill: F },
  }

  /// Two-lane value encoder: pre-encoded byte slices copy directly into uninitialized arena
  /// storage without zero-filling, while builder closures receive a zeroed `VacantBuffer`.
  pub enum ValueInput<'a, F> {
    Slice(&'a [u8]),
    Builder { max_size: u32, fill: F },
  }

  pub(crate) type NoBuilderFn<E> = fn(&mut VacantBuffer<'_>) -> Result<usize, E>;

  #[inline]
  pub(crate) const fn slice_key<E>(bytes: &[u8]) -> KeyInput<'_, NoBuilderFn<E>> {
    KeyInput::Slice(bytes)
  }

  #[inline]
  pub(crate) const fn slice_value<E>(bytes: &[u8]) -> ValueInput<'_, NoBuilderFn<E>> {
    ValueInput::Slice(bytes)
  }

  #[inline]
  pub(crate) const fn no_value<E>() -> Option<ValueInput<'static, NoBuilderFn<E>>> {
    None
  }

  impl<F> KeyInput<'_, F> {
    #[inline]
    fn reserved_size(&self) -> u32 {
      match self {
        Self::Slice(bytes) => bytes.len() as u32,
        Self::Builder { max_size, .. } => *max_size,
      }
    }
  }

  impl<F> ValueInput<'_, F> {
    #[inline]
    fn reserved_size(&self) -> u32 {
      match self {
        Self::Slice(bytes) => bytes.len() as u32,
        Self::Builder { max_size, .. } => *max_size,
      }
    }
  }

  #[derive(Debug, Clone, Copy)]
  pub struct Pointer {
    pub(crate) offset: u32,
    pub(crate) size: u32,
  }

  impl Pointer {
    #[inline]
    pub(crate) const fn new(offset: u32, size: u32) -> Self {
      Self { offset, size }
    }
  }

  #[derive(Debug, Clone, Copy)]
  pub(crate) struct VacantKeySpan {
    pub(crate) offset: u32,
    pub(crate) len: u32,
    pub(crate) memory_offset: u32,
    pub(crate) memory_size: u32,
  }

  impl VacantKeySpan {
    #[inline]
    pub(crate) const fn empty(offset: u32) -> Self {
      Self {
        offset,
        len: 0,
        memory_offset: 0,
        memory_size: 0,
      }
    }

    #[inline]
    pub(crate) const fn from_published(span: PublishedSpan) -> Self {
      Self {
        offset: span.offset(),
        len: span.len(),
        memory_offset: span.memory_offset(),
        memory_size: span.memory_size(),
      }
    }

    #[inline]
    pub(crate) const fn into_separate_key(self) -> Option<SeparateKeySpan> {
      if self.memory_size > 0 {
        Some(SeparateKeySpan {
          memory_offset: self.memory_offset,
          memory_size: self.memory_size,
          slack: self.memory_size - self.len,
        })
      } else {
        None
      }
    }
  }

  /// RAII owner of a pre-allocated vacant key span until ownership transfers into `Deallocator`.
  ///
  /// Guarantees zero leaked bytes if a comparator panics during `find_splice`, if `find_splice`
  /// finds an existing key, or if node allocation or a value builder fails or unwinds.
  #[derive(Debug)]
  pub struct VacantKeyGuard<'a, A: Sealed> {
    arena: &'a A,
    span: VacantKeySpan,
    armed: bool,
  }

  impl<'a, A: Sealed> VacantKeyGuard<'a, A> {
    #[inline]
    pub(crate) const fn empty(arena: &'a A, data_offset: u32) -> Self {
      Self {
        arena,
        span: VacantKeySpan::empty(data_offset),
        armed: false,
      }
    }

    #[inline]
    pub(crate) const fn from_published(arena: &'a A, span: PublishedSpan) -> Self {
      let span = VacantKeySpan::from_published(span);
      let armed = span.memory_size > 0;
      Self { arena, span, armed }
    }

    #[inline]
    pub(crate) const fn span(&self) -> VacantKeySpan {
      self.span
    }

    #[inline]
    pub(crate) fn as_bytes(&self) -> &[u8] {
      // SAFETY: `span` was committed in `self.arena` and initialized over `[offset .. offset + len)`.
      unsafe {
        self
          .arena
          .get_bytes(self.span.offset as usize, self.span.len as usize)
      }
    }

    /// Returns the committed key bytes with the arena lifetime `'a`.
    ///
    /// # Safety
    /// The caller must not drop this guard (or otherwise deallocate `self.span`) while the
    /// returned slice is in use.
    #[inline]
    pub(crate) unsafe fn as_bytes_arena_lifetime(&self) -> &'a [u8] {
      self
        .arena
        .get_bytes(self.span.offset as usize, self.span.len as usize)
    }

    #[inline]
    pub(crate) fn disarm_into_separate_key(&mut self) -> Option<SeparateKeySpan> {
      self.armed = false;
      self.span.into_separate_key()
    }
  }

  impl<A: Sealed> Drop for VacantKeyGuard<'_, A> {
    #[inline]
    fn drop(&mut self) {
      if self.armed && self.span.memory_size > 0 {
        self.armed = false;
        // SAFETY: While armed, `span` is private and unpublished.
        unsafe {
          self
            .arena
            .dealloc(self.span.memory_offset, self.span.memory_size);
        }
      }
    }
  }

  #[derive(Debug, Clone, Copy)]
  pub(crate) struct OwnedSpan {
    pub(crate) memory_offset: u32,
    pub(crate) memory_size: u32,
  }

  #[derive(Debug, Clone, Copy)]
  pub(crate) struct SeparateKeySpan {
    pub(crate) memory_offset: u32,
    pub(crate) memory_size: u32,
    /// `memory_size - actual_key_len` (front alignment padding plus unreclaimed tail slack).
    pub(crate) slack: u32,
  }

  #[derive(Debug)]
  pub struct Deallocator {
    /// Primary contiguous block `[memory_offset .. memory_offset + memory_size)`.
    contig: OwnedSpan,
    /// Exact live skiplist payload inside `contig` (`Node::size(h) [+ actual_key_len] [+ actual_val_len]`).
    live_contig_bytes: u32,
    /// Separate pre-allocated key span only for non-empty `Key::Vacant` / `Key::RemoveVacant`.
    separate_key: Option<SeparateKeySpan>,
    /// Start offset of a non-empty inline key sitting at the tail of `contig` (tombstones with
    /// inline keys, or active entries whose reserved value size was 0).
    tail_inline_key_offset: Option<u32>,
    /// `(val_offset, actual_val_len)` for active entries with a non-empty inline value.
    inline_value: Option<(u32, u32)>,
  }

  impl Deallocator {
    #[inline]
    pub(crate) fn inline_value(&self) -> Option<(u32, u32)> {
      self.inline_value
    }

    #[inline]
    pub(crate) fn dealloc_all<A: Sealed>(self, arena: &A) {
      // SAFETY: All owned spans are private and unpublished when `dealloc_all` is called.
      unsafe {
        if self.contig.memory_size > 0 {
          arena.dealloc(self.contig.memory_offset, self.contig.memory_size);
        }
        if let Some(k) = self.separate_key {
          arena.dealloc(k.memory_offset, k.memory_size);
        }
      }
    }

    #[inline]
    pub(crate) fn charge_published_slack<A: Sealed>(&self, arena: &A) {
      let contig_slack = self.contig.memory_size - self.live_contig_bytes;
      let key_slack = self.separate_key.map_or(0, |k| k.slack);
      let total_slack = contig_slack + key_slack;
      if total_slack > 0 {
        arena.increase_discarded(total_slack);
      }
    }

    #[inline]
    pub(crate) fn dealloc_prefix_keep_value<A: Sealed>(self, arena: &A) -> (u32, u32) {
      let (val_off, actual_val_len) = self
        .inline_value
        .expect("dealloc_prefix_keep_value requires a non-empty inline value");
      let mem_off = self.contig.memory_offset;
      let mem_end = mem_off + self.contig.memory_size;
      let val_end = val_off + actual_val_len;

      // SAFETY: The contiguous block and any separate key are private and unpublished;
      // `[mem_off .. val_off)`, `[val_off .. val_end)`, and `[val_end .. mem_end)` are disjoint.
      unsafe {
        if let Some(k) = self.separate_key {
          arena.dealloc(k.memory_offset, k.memory_size);
        }
        let prefix_len = val_off - mem_off;
        if prefix_len > 0 {
          arena.dealloc(mem_off, prefix_len);
        }
        if mem_end > val_end {
          arena.dealloc(val_end, mem_end - val_end);
        }
      }

      (val_off, actual_val_len)
    }

    #[inline]
    pub(crate) fn reuse_key<A: Sealed>(
      &mut self,
      arena: &A,
      unlinked_node: &<A::Node as Node>::Pointer,
      reused: Pointer,
      height: u8,
    ) {
      let size_and_height = encode_key_size_and_height(reused.size, height);
      if let Some(k) = self.separate_key.take() {
        // SAFETY: `unlinked_node` is unpublished and `k` is privately owned.
        unsafe {
          unlinked_node.set_key(reused.offset, size_and_height);
          arena.dealloc(k.memory_offset, k.memory_size);
        }
      } else if let Some(k_off) = self.tail_inline_key_offset.take() {
        // SAFETY: `unlinked_node` is unpublished.
        unsafe {
          unlinked_node.set_key(reused.offset, size_and_height);
        }
        let mem_off = self.contig.memory_offset;
        let mem_end = mem_off + self.contig.memory_size;
        let tail_len = mem_end - k_off;
        if tail_len > 0 {
          // SAFETY: `[k_off .. mem_end)` is private, unpublished, and disjoint from the node prefix.
          unsafe {
            arena.dealloc(k_off, tail_len);
          }
        }
        self.contig.memory_size = k_off - mem_off;
        self.live_contig_bytes = <A::Node as Node>::size(height) as u32;
      }
    }
  }

  /// Unwind-safe drop guard for an allocated but not-yet-published skiplist node.
  ///
  /// While armed (before level-0 publication), dropping reclaims 100% of owned private spans.
  /// Immediately upon level-0 CAS success, [`disarm_published`](Self::disarm_published) accounts
  /// exact padding/tail slack to `discarded` and disarms the guard so higher-level linking panics
  /// never deallocate reachable bytes.
  #[derive(Debug)]
  pub(crate) struct UnlinkedNodeGuard<'a, A: Sealed> {
    arena: &'a A,
    deallocator: Option<Deallocator>,
  }

  impl<'a, A: Sealed> UnlinkedNodeGuard<'a, A> {
    #[inline]
    pub(crate) const fn new(arena: &'a A, deallocator: Deallocator) -> Self {
      Self {
        arena,
        deallocator: Some(deallocator),
      }
    }

    #[inline]
    pub(crate) fn inline_value(&self) -> Option<(u32, u32)> {
      self
        .deallocator
        .as_ref()
        .and_then(Deallocator::inline_value)
    }

    #[inline]
    pub(crate) fn disarm_published(&mut self) {
      if let Some(d) = self.deallocator.take() {
        d.charge_published_slack(self.arena);
      }
    }

    #[inline]
    pub(crate) fn dealloc_all(mut self) {
      if let Some(d) = self.deallocator.take() {
        d.dealloc_all(self.arena);
      }
    }

    #[inline]
    pub(crate) fn dealloc_prefix_keep_value(mut self) -> (u32, u32) {
      self
        .deallocator
        .take()
        .expect("UnlinkedNodeGuard already disarmed")
        .dealloc_prefix_keep_value(self.arena)
    }

    #[inline]
    pub(crate) fn reuse_key(
      &mut self,
      unlinked_node: &<A::Node as Node>::Pointer,
      reused: Pointer,
      height: u8,
    ) {
      if let Some(d) = self.deallocator.as_mut() {
        d.reuse_key(self.arena, unlinked_node, reused, height);
      }
    }
  }

  impl<A: Sealed> Drop for UnlinkedNodeGuard<'_, A> {
    #[inline]
    fn drop(&mut self) {
      if let Some(d) = self.deallocator.take() {
        d.dealloc_all(self.arena);
      }
    }
  }

  pub trait ValuePointer {
    /// The tombstone value.
    const REMOVE: u32;

    fn swap(&self, offset: u32, size: u32) -> (u32, u32);

    fn load(&self) -> (u32, u32);

    fn compare_remove(
      &self,
      success: Ordering,
      failure: Ordering,
    ) -> Result<(u32, u32), (u32, u32)>;

    /// Puts a value in the place of `old`. Fails with what is there instead.
    fn replace(&self, old: (u32, u32), offset: u32, size: u32) -> Result<(), (u32, u32)>;
  }

  /// The links of a node on one level. Loads acquire what the store of the offset released: the
  /// node that it leads to.
  pub trait Link {
    fn new(next_offset: u32, prev_offset: u32) -> Self;

    fn next_offset(&self) -> u32;

    fn prev_offset(&self) -> u32;

    fn store_next_offset(&self, offset: u32, ordering: Ordering);

    fn store_prev_offset(&self, offset: u32, ordering: Ordering);

    fn cas_next_offset(
      &self,
      current: u32,
      new: u32,
      success: Ordering,
      failure: Ordering,
    ) -> Result<u32, u32>;

    fn cas_prev_offset(
      &self,
      current: u32,
      new: u32,
      success: Ordering,
      failure: Ordering,
    ) -> Result<u32, u32>;
  }

  #[doc(hidden)]
  pub trait WithVersion: Node {}

  #[doc(hidden)]
  pub trait WithoutVersion: Node {}

  pub trait Node: Sized + core::fmt::Debug {
    type Link: Link;
    type ValuePointer: ValuePointer;
    type Pointer: NodePointer<Node = Self>;

    fn full(value_offset: u32, max_height: u8) -> Self;

    fn new_entry(
      value_offset: u32,
      value_size: u32,
      key_offset: u32,
      key_size_and_height: u32,
      version: Version,
    ) -> Self;

    fn flags() -> Flags;

    /// Whether a list of these nodes can hold several versions of a key, each in a node of its own.
    #[inline]
    fn versioned() -> bool {
      Self::flags().contains(Flags::MULTIPLE_VERSION)
    }

    fn value_pointer(&self) -> &Self::ValuePointer;

    fn key_offset(&self) -> u32;

    fn key_size_and_height(&self) -> u32;

    fn version(&self) -> Version;

    /// Lets the node refer to other key bytes. Only a node that no link leads to can change its key.
    fn set_key(&mut self, key_offset: u32, key_size_and_height: u32);

    #[inline]
    fn size(max_height: u8) -> usize {
      mem::size_of::<Self>() + (max_height as usize) * mem::size_of::<Self::Link>()
    }
  }

  /// Points to a node: its offset, which is what the links hold, and its address.
  ///
  /// Whoever makes one vouches for the node: it was written before, and the arena outlives every
  /// use of the pointer. The methods build on that. `unsafe` are those that need more.
  pub trait NodePointer: Copy + core::fmt::Debug {
    type Node: Node;

    /// # Safety
    /// `ptr` is the address of `offset` in an arena, derived from the arena's own pointer, and a
    /// node was written there.
    unsafe fn new(offset: u32, ptr: NonNull<u8>) -> Self;

    fn offset(&self) -> u32;

    fn as_ptr(&self) -> NonNull<Self::Node>;

    #[inline]
    fn node(&self) -> &Self::Node {
      // SAFETY: The node was written, and none of its fields but the atomic value changes any more
      // once a link leads to it.
      unsafe { self.as_ptr().as_ref() }
    }

    /// # Safety
    /// The tower of the node is higher than `level`.
    #[inline]
    unsafe fn link(&self, level: usize) -> &<Self::Node as Node>::Link {
      // The tower begins where the node ends: the alignment of a link divides that of a node.
      self
        .as_ptr()
        .add(1)
        .cast::<<Self::Node as Node>::Link>()
        .add(level)
        .as_ref()
    }

    #[inline]
    fn version(&self) -> Version {
      self.node().version()
    }

    #[inline]
    fn key_offset(&self) -> u32 {
      self.node().key_offset()
    }

    #[inline]
    fn key_size_and_height(&self) -> u32 {
      self.node().key_size_and_height()
    }

    #[inline]
    fn key_size(&self) -> u32 {
      decode_key_size_and_height(self.key_size_and_height()).0
    }

    /// # Safety
    /// No link leads to the node yet.
    #[inline]
    unsafe fn set_key(&self, key_offset: u32, key_size_and_height: u32) {
      self
        .as_ptr()
        .as_mut()
        .set_key(key_offset, key_size_and_height);
    }

    /// # Safety
    /// The node lies in `arena`.
    #[inline]
    unsafe fn get_key<'a, A: Allocator>(&self, arena: &'a A) -> &'a [u8] {
      arena.get_bytes(self.key_offset() as usize, self.key_size() as usize)
    }

    /// Where the value lies now. The bytes that it names can be read: the load acquires them.
    #[inline]
    fn get_value_pointer(&self) -> ValuePointerType {
      let (offset, len) = self.node().value_pointer().load();
      ValuePointerType::new(offset, len)
    }

    /// Lets the node refer to another value, and returns the one that it had.
    #[inline]
    fn update_value<A: Allocator>(
      &self,
      arena: &A,
      offset: u32,
      value_size: u32,
    ) -> ValuePointerType {
      let (old_offset, old_len) = self.node().value_pointer().swap(offset, value_size);
      if old_len != REMOVE && old_len != 0 {
        arena.increase_discarded(old_len);
      }
      ValuePointerType::new(old_offset, old_len)
    }

    /// Gives a removed entry a value. `removed` is what it had when it was found. Fails with the value
    /// that another thread has given it meanwhile.
    #[inline]
    fn insert_value(
      &self,
      removed: ValuePointerType,
      offset: u32,
      value_size: u32,
    ) -> Result<(), ValuePointerType> {
      self
        .node()
        .value_pointer()
        .replace(
          (removed.value_offset, removed.value_len),
          offset,
          value_size,
        )
        .map_err(|(offset, len)| ValuePointerType::new(offset, len))
    }

    /// Marks the entry as removed. Fails with the value that another thread has given it meanwhile.
    #[inline]
    fn clear_value<A: Allocator>(
      &self,
      arena: &A,
      success: Ordering,
      failure: Ordering,
    ) -> Result<(), ValuePointerType> {
      match self.node().value_pointer().compare_remove(success, failure) {
        Ok((_, old_len)) => {
          if old_len != REMOVE && old_len != 0 {
            arena.increase_discarded(old_len);
          }
          Ok(())
        }
        Err((offset, len)) => Err(ValuePointerType::new(offset, len)),
      }
    }
  }

  /// The [`NodePointer`] of every kind of node.
  pub struct NodePtr<N> {
    offset: u32,
    ptr: NonNull<N>,
  }

  impl<N> Clone for NodePtr<N> {
    #[inline]
    fn clone(&self) -> Self {
      *self
    }
  }

  impl<N> Copy for NodePtr<N> {}

  impl<N> core::fmt::Debug for NodePtr<N> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
      f.debug_struct("NodePtr")
        .field("offset", &self.offset)
        .field("ptr", &self.ptr)
        .finish()
    }
  }

  impl<N: Node> NodePointer for NodePtr<N> {
    type Node = N;

    #[inline]
    unsafe fn new(offset: u32, ptr: NonNull<u8>) -> Self {
      Self {
        offset,
        ptr: ptr.cast(),
      }
    }

    #[inline]
    fn offset(&self) -> u32 {
      self.offset
    }

    #[inline]
    fn as_ptr(&self) -> NonNull<N> {
      self.ptr
    }
  }

  /// Returns the bytes of the value at `pointer`, `None` for a removed entry.
  ///
  /// # Safety
  /// `pointer` was loaded from a node in `arena`.
  #[inline]
  pub(crate) unsafe fn value_bytes<A: Allocator>(
    arena: &A,
    pointer: ValuePointerType,
  ) -> Option<&[u8]> {
    if pointer.value_len == REMOVE {
      return None;
    }
    Some(arena.get_bytes(pointer.value_offset as usize, pointer.value_len as usize))
  }

  pub trait Meta: core::fmt::Debug {
    fn new(magic_version: u16) -> Self;

    fn magic_version(&self) -> u16;

    fn maximum_version(&self) -> u64;

    fn minimum_version(&self) -> u64;

    fn height(&self) -> u8;

    fn flags(&self) -> Flags;

    fn len(&self) -> u32;

    fn increase_len(&self);

    fn update_maximum_version(&self, version: u64);

    fn update_minimum_version(&self, version: u64);

    fn compare_exchange_height_weak(
      &self,
      current: u8,
      new: u8,
      success: Ordering,
      failure: Ordering,
    ) -> Result<u8, u8>;
  }

  #[inline]
  const fn align_offset_for_base(base_addr: usize, offset: usize, align: usize) -> Option<usize> {
    debug_assert!(align.is_power_of_two());
    if align <= 1 {
      return Some(offset);
    }
    let padding = base_addr.wrapping_add(offset).wrapping_neg() & (align - 1);
    offset.checked_add(padding)
  }

  impl<T: Allocator> AllocatorExt for T {}

  pub trait AllocatorExt: Allocator {
    /// Returns the header of the arena.
    #[inline]
    fn calculate_header(&self, max_height: u8, reopen: bool) -> Result<Header, Error> {
      let base_addr = self.raw_ptr().addr();
      let offset = self.data_offset();

      let meta_offset = align_offset_for_base(base_addr, offset, mem::align_of::<Self::Meta>())
        .ok_or(Error::ArenaTooSmall)?;
      let meta_end = meta_offset
        .checked_add(mem::size_of::<Self::Meta>())
        .ok_or(Error::ArenaTooSmall)?;

      let node_align = mem::align_of::<Self::Node>();
      let full_node_size = <Self::Node as Node>::size(max_height);

      let head_offset =
        align_offset_for_base(base_addr, meta_end, node_align).ok_or(Error::ArenaTooSmall)?;
      let head_end = head_offset
        .checked_add(full_node_size)
        .ok_or(Error::ArenaTooSmall)?;

      let tail_offset =
        align_offset_for_base(base_addr, head_end, node_align).ok_or(Error::ArenaTooSmall)?;
      let tail_end = tail_offset
        .checked_add(full_node_size)
        .ok_or(Error::ArenaTooSmall)?;

      let limit = if reopen {
        self.allocated()
      } else {
        self.capacity()
      };
      if tail_end > limit {
        return Err(Error::ArenaTooSmall);
      }

      let meta_offset = u32::try_from(meta_offset).map_err(|_| Error::ArenaTooSmall)?;
      let head_offset = u32::try_from(head_offset).map_err(|_| Error::ArenaTooSmall)?;
      let tail_offset = u32::try_from(tail_offset).map_err(|_| Error::ArenaTooSmall)?;

      Ok(Header::new(meta_offset, head_offset, tail_offset))
    }

    #[inline]
    fn get_pointers(
      &self,
      header: Header,
    ) -> (
      NonNull<Self::Meta>,
      <Self::Node as Node>::Pointer,
      <Self::Node as Node>::Pointer,
    ) {
      unsafe {
        let offset = header.meta_offset() as usize;
        let meta = self.get_aligned_pointer::<Self::Meta>(offset);

        let head_offset = header.head_node_offset() as usize;
        let head_ptr = self.get_aligned_pointer::<Self::Node>(head_offset);
        let head = <<Self::Node as Node>::Pointer as NodePointer>::new(
          head_offset as u32,
          NonNull::new_unchecked(head_ptr as _),
        );

        let tail_offset = header.tail_node_offset() as usize;
        let tail_ptr = self.get_aligned_pointer::<Self::Node>(tail_offset);
        let tail = <<Self::Node as Node>::Pointer as NodePointer>::new(
          tail_offset as u32,
          NonNull::new_unchecked(tail_ptr as _),
        );
        (NonNull::new_unchecked(meta as _), head, tail)
      }
    }
  }

  pub trait Sealed:
    Sized + Clone + core::fmt::Debug + core::ops::Deref<Target = Self::Allocator>
  {
    type Meta: Meta;

    type Node: Node;

    type Allocator: ArenaAllocator;

    fn options(&self) -> &Options;

    fn arena(&self) -> &Self::Allocator;

    #[inline]
    fn reserved_bytes(&self) -> usize {
      ArenaAllocator::reserved_bytes(Deref::deref(self))
    }

    #[inline]
    fn reserved_slice(&self) -> &[u8] {
      ArenaAllocator::reserved_slice(Deref::deref(self))
    }

    #[inline]
    unsafe fn reserved_slice_mut(&self) -> &mut [u8] {
      ArenaAllocator::reserved_slice_mut(Deref::deref(self))
    }

    #[inline]
    fn unify(&self) -> bool {
      ArenaAllocator::unify(Deref::deref(self))
    }

    fn new(arena: Self::Allocator, opts: Options) -> Self;

    /// Points to the node at `offset`.
    ///
    /// # Safety
    /// A node was written at `offset`.
    #[inline]
    unsafe fn node_at(&self, offset: u32) -> <Self::Node as Node>::Pointer {
      let ptr = self.arena().raw_mut_ptr().add(offset as usize);
      NodePointer::new(offset, NonNull::new_unchecked(ptr))
    }

    #[inline]
    unsafe fn encode_key_part<'a, E, F>(
      &'a self,
      res: &mut ContiguousReservation<'_, Self::Allocator>,
      part_idx: usize,
      input: KeyInput<'_, F>,
    ) -> Result<u32, E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        KeyInput::Slice(src) => {
          if !src.is_empty() {
            res
              .part_vacant(part_idx)
              .expect("contiguous key part in bounds")
              .put_slice(src)
              .expect("contiguous key part capacity matches slice length");
          }
          Ok(src.len() as u32)
        }
        KeyInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
            let _ = fill(&mut dbutils_buf)?;
            Ok(0)
          } else {
            let part_slice = res
              .part_as_uninit_bytes_mut(part_idx)
              .expect("contiguous key part in bounds");
            part_slice.fill(MaybeUninit::new(0));
            let part_ptr = part_slice.as_mut_ptr().cast::<u8>();
            let mut dbutils_buf =
              VacantBuffer::new(max_size as usize, NonNull::new_unchecked(part_ptr));
            let _ = fill(&mut dbutils_buf)?;
            Ok(dbutils_buf.len() as u32)
          }
        }
      }
    }

    #[inline]
    unsafe fn encode_value_part<'a, E, F>(
      &'a self,
      res: &mut ContiguousReservation<'_, Self::Allocator>,
      part_idx: usize,
      input: ValueInput<'_, F>,
    ) -> Result<u32, E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        ValueInput::Slice(src) => {
          if !src.is_empty() {
            res
              .part_vacant(part_idx)
              .expect("contiguous value part in bounds")
              .put_slice(src)
              .expect("contiguous value part capacity matches slice length");
          }
          Ok(src.len() as u32)
        }
        ValueInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
            let _ = fill(&mut dbutils_buf)?;
            Ok(0)
          } else {
            let part_slice = res
              .part_as_uninit_bytes_mut(part_idx)
              .expect("contiguous value part in bounds");
            part_slice.fill(MaybeUninit::new(0));
            let part_ptr = part_slice.as_mut_ptr().cast::<u8>();
            let mut dbutils_buf =
              VacantBuffer::new(max_size as usize, NonNull::new_unchecked(part_ptr));
            let _ = fill(&mut dbutils_buf)?;
            Ok(dbutils_buf.len() as u32)
          }
        }
      }
    }

    #[inline]
    unsafe fn run_zero_cap_key<'a, E, F>(&'a self, input: KeyInput<'_, F>) -> Result<(), E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        KeyInput::Slice(src) => {
          debug_assert!(src.is_empty());
          Ok(())
        }
        KeyInput::Builder { max_size, fill } => {
          debug_assert_eq!(max_size, 0);
          let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
          let _ = fill(&mut dbutils_buf)?;
          Ok(())
        }
      }
    }

    #[inline]
    unsafe fn run_zero_cap_value<'a, E, F>(&'a self, input: ValueInput<'_, F>) -> Result<(), E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        ValueInput::Slice(src) => {
          debug_assert!(src.is_empty());
          Ok(())
        }
        ValueInput::Builder { max_size, fill } => {
          debug_assert_eq!(max_size, 0);
          let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
          let _ = fill(&mut dbutils_buf)?;
          Ok(())
        }
      }
    }

    fn fetch_vacant_key<'a, E, S>(
      &'a self,
      src: &mut S,
      key_size: u32,
      key: impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    ) -> Result<VacantKeyGuard<'a, Self>, Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
    {
      let data_offset = self.data_offset() as u32;
      if key_size == 0 {
        let mut dbutils_vk = unsafe { VacantBuffer::new(0, NonNull::dangling()) };
        let _ = key(&mut dbutils_vk).map_err(Either::Left)?;
        return Ok(VacantKeyGuard::empty(self, data_offset));
      }

      let mut vb = src
        .alloc_uninit(key_size)
        .map_err(|e| Either::Right(e.into()))?;
      let spare = vb.spare_capacity_mut();
      spare[..key_size as usize].fill(MaybeUninit::new(0));
      let ptr = spare.as_mut_ptr().cast::<u8>();
      let mut dbutils_vk =
        unsafe { VacantBuffer::new(key_size as usize, NonNull::new_unchecked(ptr)) };
      let _ = key(&mut dbutils_vk).map_err(Either::Left)?;
      let actual_len = dbutils_vk.len();
      drop(dbutils_vk);

      if actual_len == 0 {
        drop(vb);
        return Ok(VacantKeyGuard::empty(self, data_offset));
      }

      // SAFETY: All `key_size >= actual_len` bytes in `spare` were zero-initialized above.
      unsafe {
        vb.advance_init(actual_len);
      }
      let span = vb.commit_and_trim();
      Ok(VacantKeyGuard::from_published(self, span))
    }

    #[inline]
    fn allocate_header(
      &self,
      magic_version: u16,
    ) -> Result<(usize, NonNull<Self::Meta>), ArenaError> {
      // Safety: meta does not need to be dropped, and it is recoverable.
      unsafe {
        let mut meta = self.alloc::<Self::Meta>()?;
        let buf_off = meta.buffer_offset();
        let ptr_off = meta.offset();
        meta.write(Self::Meta::new(magic_version));
        meta.detach();
        drop(meta);
        if ptr_off > buf_off {
          // Zero alignment padding between the allocation start and the aligned `Meta` slot
          // so every byte in `[data_offset .. tail_end)` is initialized on disk and under MSan/Miri.
          ptr::write_bytes(self.raw_mut_ptr().add(buf_off), 0, ptr_off - buf_off);
        }
        let ptr = NonNull::new_unchecked(self.raw_mut_ptr().add(ptr_off).cast::<Self::Meta>());
        Ok((ptr_off, ptr))
      }
    }

    /// Allocates `[Node | Tower | Key | Value]` (or `[Node | Tower | Key]` / `[Node | Tower]`
    /// when `val_cap == 0`) in one contiguous uninitialized allocation.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn allocate_entry_node<'a, KE, VE, S, KF, VF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_input: KeyInput<'_, KF>,
      value_input: ValueInput<'_, VF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Among<KE, VE, Error>>
    where
      S: AllocSource<Self::Allocator>,
      KF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, KE>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, VE>,
    {
      let key_cap = key_input.reserved_size();
      let val_cap = value_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Among::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Among::Right(e.into()))?;

      if val_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Among::Right(e.into()))?;
        let (layout, _) = layout
          .push_bytes(val_cap)
          .map_err(|e| Among::Right(e.into()))?;

        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");
        let val_part_offset = res.part_offset(3).expect("value part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Among::Left)?;
        let actual_val_len =
          unsafe { self.encode_value_part(&mut res, 3, value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        let node_val_offset = if actual_val_len == 0 {
          base_offset
        } else {
          val_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            node_val_offset,
            actual_val_len,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_val_len)
          .map_err(|e| Among::Right(e.into()))?;
        // SAFETY: The node was written before the reservation was committed.
        let node = unsafe { self.node_at(published.base_offset()) };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size + actual_key_len + actual_val_len,
          separate_key: None,
          tail_inline_key_offset: None,
          inline_value: (actual_val_len > 0).then_some((val_part_offset, actual_val_len)),
        };

        Ok((node, deallocator))
      } else if key_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Among::Right(e.into()))?;

        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Among::Left)?;
        unsafe { self.run_zero_cap_value(value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_key_len)
          .map_err(|e| Among::Right(e.into()))?;
        // SAFETY: The node was written before the reservation was committed.
        let node = unsafe { self.node_at(published.base_offset()) };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size + actual_key_len,
          separate_key: None,
          tail_inline_key_offset: (actual_key_len > 0).then_some(key_part_offset),
          inline_value: None,
        };

        Ok((node, deallocator))
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_key(key_input) }.map_err(Among::Left)?;
        unsafe { self.run_zero_cap_value(value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            base_offset,
            encode_key_size_and_height(0, height as u8),
            version,
          ));

        let published = res.commit();
        // SAFETY: The node was written before the reservation was committed.
        let node = unsafe { self.node_at(published.base_offset()) };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size,
          separate_key: None,
          tail_inline_key_offset: None,
          inline_value: None,
        };

        Ok((node, deallocator))
      }
    }

    /// Allocates `[Node | Tower | Value]` (or `[Node | Tower]` when `val_cap == 0`) referencing
    /// an already-allocated key (`Key::Pointer` or `Key::Vacant`).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn allocate_value_node<'a, E, S, VF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_offset: u32,
      key_len: u32,
      mut vacant_key: Option<VacantKeyGuard<'a, Self>>,
      value_input: ValueInput<'_, VF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      let val_cap = value_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Either::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Either::Right(e.into()))?;

      let (published, actual_val_len, val_part_offset) = if val_cap > 0 {
        let (layout, _) = layout
          .push_bytes(val_cap)
          .map_err(|e| Either::Right(e.into()))?;
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();
        let val_part_offset = res.part_offset(2).expect("value part offset");

        let actual_val_len =
          unsafe { self.encode_value_part(&mut res, 2, value_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_val_offset = if actual_val_len == 0 {
          base_offset
        } else {
          val_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            node_val_offset,
            actual_val_len,
            key_offset,
            encode_key_size_and_height(key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_val_len)
          .map_err(|e| Either::Right(e.into()))?;
        (published, actual_val_len, val_part_offset)
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_value(value_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            key_offset,
            encode_key_size_and_height(key_len, height as u8),
            version,
          ));

        (res.commit(), 0, base_offset)
      };

      let separate_key = vacant_key
        .as_mut()
        .and_then(VacantKeyGuard::disarm_into_separate_key);
      // SAFETY: The node was written before the reservation was committed.
      let node = unsafe { self.node_at(published.base_offset()) };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size + actual_val_len,
        separate_key,
        tail_inline_key_offset: None,
        inline_value: (actual_val_len > 0).then_some((val_part_offset, actual_val_len)),
      };

      Ok((node, deallocator))
    }

    /// Allocates `[Node | Tower | Key]` (or `[Node | Tower]` when `key_cap == 0`) for a tombstone
    /// node with an inline key.
    #[inline]
    fn allocate_tombstone_node_with_key<'a, E, S, KF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_input: KeyInput<'_, KF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      KF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      let key_cap = key_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Either::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Either::Right(e.into()))?;

      let (published, actual_key_len, tail_inline_key_offset) = if key_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Either::Right(e.into()))?;
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            <Self::Node as Node>::ValuePointer::REMOVE,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_key_len)
          .map_err(|e| Either::Right(e.into()))?;
        (
          published,
          actual_key_len,
          (actual_key_len > 0).then_some(key_part_offset),
        )
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_key(key_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            <Self::Node as Node>::ValuePointer::REMOVE,
            base_offset,
            encode_key_size_and_height(0, height as u8),
            version,
          ));

        (res.commit(), 0, None)
      };

      // SAFETY: The node was written before the reservation was committed.
      let node = unsafe { self.node_at(published.base_offset()) };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size + actual_key_len,
        separate_key: None,
        tail_inline_key_offset,
        inline_value: None,
      };

      Ok((node, deallocator))
    }

    /// Allocates `[Node | Tower]` for a tombstone referencing an external key (`Key::RemovePointer`
    /// or `Key::RemoveVacant`).
    #[inline]
    fn allocate_tombstone_node<'a, S>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_offset: u32,
      key_len: u32,
      mut vacant_key: Option<VacantKeyGuard<'a, Self>>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Error>
    where
      S: AllocSource<Self::Allocator>,
    {
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;
      let (layout, _) = ContiguousLayout::new().push_typed::<Self::Node>()?;
      let (layout, _) = layout.push_slice::<<Self::Node as Node>::Link>(height)?;

      let mut res = src.alloc_contiguous(&layout)?;
      let base_offset = res.base_offset();

      for slot in res.part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)? {
        slot.write(Link::new(0, 0));
      }

      res
        .part_as_uninit_mut::<Self::Node>(0)?
        .write(<Self::Node as Node>::new_entry(
          base_offset,
          <Self::Node as Node>::ValuePointer::REMOVE,
          key_offset,
          encode_key_size_and_height(key_len, height as u8),
          version,
        ));

      let published = res.commit();
      let separate_key = vacant_key
        .as_mut()
        .and_then(VacantKeyGuard::disarm_into_separate_key);
      // SAFETY: The node was written before the reservation was committed.
      let node = unsafe { self.node_at(published.base_offset()) };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size,
        separate_key,
        tail_inline_key_offset: None,
        inline_value: None,
      };

      Ok((node, deallocator))
    }

    fn allocate_full_node(&self, max_height: u8) -> Result<<Self::Node as Node>::Pointer, Error> {
      let (layout, _) = ContiguousLayout::new().push_typed::<Self::Node>()?;
      let (layout, _) = layout.push_slice::<<Self::Node as Node>::Link>(max_height as u32)?;

      let mut res = self.arena().alloc_contiguous(&layout)?;
      let base_offset = res.base_offset();

      for slot in res.part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)? {
        slot.write(Link::new(0, 0));
      }

      res
        .part_as_uninit_mut::<Self::Node>(0)?
        .write(<Self::Node as Node>::full(base_offset, max_height));

      let published = res.commit();
      let mem_off = published.memory_offset() as usize;
      let base_off = published.base_offset() as usize;
      if base_off > mem_off {
        unsafe {
          ptr::write_bytes(self.raw_mut_ptr().add(mem_off), 0, base_off - mem_off);
        }
      }
      // SAFETY: The node was written before the reservation was committed.
      Ok(unsafe { self.node_at(published.base_offset()) })
    }

    /// Writes a new value for `node` and returns where the old one lies.
    ///
    /// With `removed`, the value only takes the place of this tombstone. If another thread has put a
    /// value there meanwhile, that one stays and is returned.
    #[inline]
    fn allocate_and_update_value<'a, E, S, VF>(
      &'a self,
      src: &mut S,
      node: &<Self::Node as Node>::Pointer,
      value_input: ValueInput<'_, VF>,
      removed: Option<ValuePointerType>,
    ) -> Result<ValuePointerType, Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      // Returns what was there, and whether the new value is there now.
      let update = |offset, len| match removed {
        None => (node.update_value(self, offset, len), true),
        Some(removed) => match node.insert_value(removed, offset, len) {
          Ok(()) => (removed, true),
          Err(current) => (current, false),
        },
      };

      let vb = match value_input {
        ValueInput::Slice(bytes) => {
          if bytes.is_empty() {
            return Ok(update(node.offset(), 0).0);
          }
          let mut vb = src
            .alloc_uninit(bytes.len() as u32)
            .map_err(|e| Either::Right(e.into()))?;
          vb.put_slice(bytes)
            .expect("vacant buffer capacity matches slice length");
          vb
        }
        ValueInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_vb = unsafe { VacantBuffer::new(0, NonNull::dangling()) };
            let _ = fill(&mut dbutils_vb).map_err(Either::Left)?;
            return Ok(update(node.offset(), 0).0);
          }
          let mut vb = src
            .alloc_uninit(max_size)
            .map_err(|e| Either::Right(e.into()))?;
          let spare = vb.spare_capacity_mut();
          spare[..max_size as usize].fill(MaybeUninit::new(0));
          let ptr = spare.as_mut_ptr().cast::<u8>();
          let mut dbutils_vb =
            unsafe { VacantBuffer::new(max_size as usize, NonNull::new_unchecked(ptr)) };
          let _ = fill(&mut dbutils_vb).map_err(Either::Left)?;
          let actual_len = dbutils_vb.len();
          drop(dbutils_vb);

          if actual_len == 0 {
            drop(vb);
            return Ok(update(node.offset(), 0).0);
          }

          // SAFETY: All `max_size >= actual_len` bytes in `spare` were zero-initialized above.
          unsafe {
            vb.advance_init(actual_len);
          }
          vb
        }
      };

      let (value, updated) = update(vb.offset(), vb.len());
      if updated {
        // From here on, the bytes belong to the node. Otherwise dropping `vb` gives them back.
        let span = vb.commit_and_trim();
        let slack = span.memory_size() - span.len();
        if slack > 0 {
          self.increase_discarded(slack);
        }
      }
      Ok(value)
    }

    fn max_key_size(&self) -> usize;

    fn max_value_size(&self) -> usize;

    fn max_height(&self) -> Height;
  }
}

/// Generic ARENA allocator
#[derive(Debug)]
pub struct GenericAllocator<H, N, A> {
  arena: A,
  opts: Options,
  _m: PhantomData<(H, N)>,
}

impl<H, N, A: Clone> Clone for GenericAllocator<H, N, A> {
  fn clone(&self) -> Self {
    Self {
      arena: self.arena.clone(),
      opts: self.opts,
      _m: PhantomData,
    }
  }
}

impl<H, N, A> core::ops::Deref for GenericAllocator<H, N, A> {
  type Target = A;

  fn deref(&self) -> &A {
    &self.arena
  }
}

impl<H: Meta, N: Node, A: ArenaAllocator + core::fmt::Debug> Sealed for GenericAllocator<H, N, A> {
  type Meta = H;

  type Node = N;

  type Allocator = A;

  #[inline]
  fn options(&self) -> &Options {
    &self.opts
  }

  #[inline]
  fn new(arena: Self::Allocator, opts: Options) -> Self {
    Self {
      arena,
      opts,
      _m: PhantomData,
    }
  }

  #[inline]
  fn arena(&self) -> &Self::Allocator {
    &self.arena
  }

  #[inline]
  fn max_key_size(&self) -> usize {
    self.opts.max_key_size().into()
  }

  #[inline]
  fn max_value_size(&self) -> usize {
    self.opts.max_value_size() as usize
  }

  #[inline]
  fn max_height(&self) -> Height {
    self.opts.max_height()
  }
}
