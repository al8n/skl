//! Who can use a list at the same time, where its bytes come from, and its first block.

use core::{
  cell::Cell,
  mem::{align_of, offset_of, size_of},
  sync::atomic::{AtomicU32, AtomicU64, Ordering},
};

use rarena_allocator::segment::{
  AnySegment, Error as ArenaError, LocalSegment, Segment, SubBump, SubBumpOwned, VacantBuffer,
};

use super::{
  file::Format,
  node::{LINK, MAX_HEIGHT, VERSION},
};

/// Who can use a list at the same time, and so what its words are.
///
/// # Safety
/// - `U32` and `U64` have the size of their numbers and need no larger alignment than that. Any
///   bytes are one of them.
/// - If threads can share the arena, they can share these words.
pub(crate) unsafe trait Memory {
  type Arena: AnySegment;
  type U32: Word<u32>;
  type U64: Word<u64>;
}

/// Many threads.
pub(crate) struct Shared;

// SAFETY: Atomic numbers have the size of their numbers and are aligned to it.
unsafe impl Memory for Shared {
  type Arena = Segment<'static>;
  type U32 = AtomicU32;
  type U64 = AtomicU64;
}

/// One thread. It does without atomic operations.
///
/// An insert still looks whether a link is what it was: an order can use the list that asks it, and
/// a writer remembers its place while others insert.
pub(crate) struct Local;

// SAFETY: A `Cell` has the size and the alignment of what is in it, and threads cannot share this
// arena.
unsafe impl Memory for Local {
  type Arena = LocalSegment<'static>;
  type U32 = Cell<u32>;
  type U64 = Cell<u64>;
}

/// A number in the arena that changes while others read it.
pub(crate) trait Word<T> {
  fn new(value: T) -> Self;

  fn load(&self, ordering: Ordering) -> T;

  fn store(&self, value: T, ordering: Ordering);

  /// Returns the number that was here.
  fn swap(&self, value: T, ordering: Ordering) -> T;

  /// Puts `new` in the place of `old`. Fails with the number that is here instead.
  fn exchange(&self, old: T, new: T, success: Ordering, failure: Ordering) -> Result<T, T>;

  fn add(&self, value: T, ordering: Ordering);

  /// Makes a smaller number equal to `to`.
  fn raise(&self, to: T, ordering: Ordering);

  /// Makes a larger number equal to `to`.
  fn lower(&self, to: T, ordering: Ordering);
}

macro_rules! words {
  ($($number:ty: $atomic:ty),+ $(,)?) => {$(
    impl Word<$number> for $atomic {
      #[inline(always)]
      fn new(value: $number) -> Self {
        <$atomic>::new(value)
      }

      #[inline(always)]
      fn load(&self, ordering: Ordering) -> $number {
        <$atomic>::load(self, ordering)
      }

      #[inline(always)]
      fn store(&self, value: $number, ordering: Ordering) {
        <$atomic>::store(self, value, ordering);
      }

      #[inline(always)]
      fn swap(&self, value: $number, ordering: Ordering) -> $number {
        <$atomic>::swap(self, value, ordering)
      }

      #[inline(always)]
      fn exchange(
        &self,
        old: $number,
        new: $number,
        success: Ordering,
        failure: Ordering,
      ) -> Result<$number, $number> {
        self.compare_exchange(old, new, success, failure)
      }

      #[inline(always)]
      fn add(&self, value: $number, ordering: Ordering) {
        self.fetch_add(value, ordering);
      }

      #[inline]
      fn raise(&self, to: $number, ordering: Ordering) {
        // Mostly there is nothing to do, and then the cache line stays with everybody.
        if <$atomic>::load(self, Ordering::Relaxed) < to {
          self.fetch_max(to, ordering);
        }
      }

      #[inline]
      fn lower(&self, to: $number, ordering: Ordering) {
        if <$atomic>::load(self, Ordering::Relaxed) > to {
          self.fetch_min(to, ordering);
        }
      }
    }

    impl Word<$number> for Cell<$number> {
      #[inline(always)]
      fn new(value: $number) -> Self {
        Cell::new(value)
      }

      #[inline(always)]
      fn load(&self, _: Ordering) -> $number {
        self.get()
      }

      #[inline(always)]
      fn store(&self, value: $number, _: Ordering) {
        self.set(value);
      }

      #[inline(always)]
      fn swap(&self, value: $number, _: Ordering) -> $number {
        Cell::replace(self, value)
      }

      #[inline(always)]
      fn exchange(
        &self,
        old: $number,
        new: $number,
        _: Ordering,
        _: Ordering,
      ) -> Result<$number, $number> {
        let now = self.get();
        if now != old {
          return Err(now);
        }
        self.set(new);
        Ok(now)
      }

      #[inline(always)]
      fn add(&self, value: $number, _: Ordering) {
        self.set(self.get().wrapping_add(value));
      }

      #[inline(always)]
      fn raise(&self, to: $number, _: Ordering) {
        self.set(self.get().max(to));
      }

      #[inline(always)]
      fn lower(&self, to: $number, _: Ordering) {
        self.set(self.get().min(to));
      }
    }
  )+};
}

words!(u32: AtomicU32, u64: AtomicU64);

/// Where a new entry gets its bytes: the arena, or a chunk of it that a writer has for itself.
pub(crate) trait Space<A: AnySegment> {
  /// Reserves `size` bytes at an address that is a multiple of `align`. They go back when the
  /// reservation is dropped, unless it was committed.
  fn reserve(&mut self, size: u32, align: u32) -> Result<VacantBuffer<'_, A>, ArenaError>;

  /// Returns where in its chunk a writer is, and 0 if there is no chunk. Then the next bytes come
  /// from where the arena ends.
  #[inline(always)]
  fn cursor(&self) -> u32 {
    0
  }
}

impl<A: AnySegment> Space<A> for &A {
  #[inline(always)]
  fn reserve(&mut self, size: u32, align: u32) -> Result<VacantBuffer<'_, A>, ArenaError> {
    self.alloc_uninit_aligned(size, align)
  }
}

impl<A: AnySegment> Space<A> for SubBump<'_, A> {
  #[inline(always)]
  fn reserve(&mut self, size: u32, align: u32) -> Result<VacantBuffer<'_, A>, ArenaError> {
    self.alloc_uninit_aligned(size, align)
  }

  #[inline(always)]
  fn cursor(&self) -> u32 {
    self.stats().cursor()
  }
}

impl<A: AnySegment> Space<A> for SubBumpOwned<A> {
  #[inline(always)]
  fn reserve(&mut self, size: u32, align: u32) -> Result<VacantBuffer<'_, A>, ArenaError> {
    self.alloc_uninit_aligned(size, align)
  }

  #[inline(always)]
  fn cursor(&self) -> u32 {
    self.stats().cursor()
  }
}

/// What a list knows of itself.
///
/// Every search reads the first half, and every insert writes the second. So they do not share a
/// cache line, nor the pair of lines that some processors fetch together.
#[repr(C, align(128))]
pub(super) struct Header<M: Memory> {
  /// No entry is older; can be wider than what is in the list.
  pub(super) oldest: M::U64,
  /// Where a search begins. 0: no list is here. A higher node is still being linked.
  pub(super) height: M::U32,
  /// Whether the file has everything: see [`file`](super::file). An insert looks at it, and its search
  /// has just read this cache line.
  pub(super) mark: M::U32,
  /// What kind of list this is, for whoever opens its file. It does not change.
  pub(super) format: Format,
  pub(super) counts: Counts<M>,
}

#[repr(C, align(128))]
pub(super) struct Counts<M: Memory> {
  /// No entry is newer; can be wider than what is in the list.
  pub(super) newest: M::U64,
  /// The number of entries, the removed ones too.
  pub(super) len: M::U32,
  pub(super) user: User<M>,
}

/// Two numbers that belong to whoever uses the map. They have a cache line of their own, so that no
/// insert waits for it.
#[repr(C, align(64))]
pub(super) struct User<M: Memory>(pub(super) [M::U64; 2]);

const HEADER: usize = size_of::<Header<Shared>>();
/// From the start of the first block to the head: a node that has all links and nothing else.
pub(super) const HEAD: usize = HEADER + LINK * (MAX_HEIGHT - 1);
/// From the start of the first block to the tail: a node that has nothing but the way back.
pub(super) const TAIL: usize = HEADER + LINK * MAX_HEIGHT;
/// The size of the first block of a list, and what it is aligned to.
pub(crate) const BLOCK: usize = TAIL + VERSION;
pub(super) const BLOCK_ALIGN: usize = align_of::<Header<Shared>>();

const _: () = {
  assert!(HEADER == 256 && BLOCK_ALIGN == 128);
  assert!(HEAD.is_multiple_of(LINK) && TAIL.is_multiple_of(LINK));
};

/// The header is the same for both kinds of memory, on every target.
macro_rules! same_header {
  ($($memory:ty),+) => {$(
    const _: () = {
      assert!(size_of::<Header<$memory>>() == HEADER);
      assert!(align_of::<Header<$memory>>() == BLOCK_ALIGN);
      assert!(offset_of!(Header<$memory>, oldest) == 0);
      assert!(offset_of!(Header<$memory>, height) == 8);
      assert!(offset_of!(Header<$memory>, mark) == 12);
      assert!(offset_of!(Header<$memory>, format) == 16);
      assert!(offset_of!(Header<$memory>, counts) == 128);
      assert!(offset_of!(Counts<$memory>, newest) == 0);
      assert!(offset_of!(Counts<$memory>, len) == 8);
      assert!(offset_of!(Counts<$memory>, user) == 64);
      assert!(size_of::<<$memory as Memory>::U32>() == 4);
      assert!(align_of::<<$memory as Memory>::U32>() == 4);
      assert!(size_of::<<$memory as Memory>::U64>() == 8);
      assert!(align_of::<<$memory as Memory>::U64>() <= LINK);
    };
  )+};
}

same_header!(Shared, Local);
