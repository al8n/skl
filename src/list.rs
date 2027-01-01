//! One list over bytes: a lock-free skip list in an arena.
//!
//! It knows nothing of the types of keys and values. The order of the keys, whether other threads
//! are there, and whether an entry has a version are parameters.
//!
//! Entries are never unlinked, and their bytes never move. A removed entry stays and has no value.
//! So a node that a link has led to is a node for as long as the arena lives.

use core::{
  marker::PhantomData,
  mem::offset_of,
  ptr::NonNull,
  slice,
  sync::atomic::Ordering::{Acquire, Relaxed, Release},
};

use rarena_allocator::segment::{AnySegment, Error as ArenaError, Freelist};

#[doc(hidden)]
pub mod bench;

mod check;
mod file;
mod finger;
mod many;
mod memory;
mod node;
mod order;
mod search;
mod trailer;
mod walk;
mod write;
mod writer;

pub(crate) use node::Direction;
pub(crate) use order::{Ascend, Descend, Order};

pub use check::{Damage, State};
pub use file::Found;
pub(crate) use memory::{Local, Memory, Shared, Space, BLOCK};
pub(crate) use node::{Code, MAX_HEIGHT, MAX_KEY};
pub(crate) use order::{Key, Policy, Probe};
pub(crate) use search::Stand;
#[cfg(test)]
pub(crate) use tests::{at, forget, AtHeight, Moment};
pub use trailer::Trailer;
pub(crate) use walk::{Edge, Walk};
pub(crate) use write::{Existing, Fill, Known, Put, PutError, Source, Write};
pub(crate) use writer::{Borrowed, Owned, Way};

use file::Format;
use memory::{Header, Word, BLOCK_ALIGN, HEAD, TAIL};
use node::{key_at, Link, Node, Shape, Value, BACK, LINK, SHAPE, VALUE, VERSION};

/// A list of entries in an arena.
///
/// `O` orders the keys, and `M` says who can use the list at the same time. With `VERSIONS`, several
/// entries can have the same key, each with a version of its own. The newest stands first.
pub(crate) struct List<O, M: Memory, const VERSIONS: bool, T: Trailer = ()> {
  arena: M::Arena,
  /// Where the arena begins. It does not move while there is a handle to it.
  base: NonNull<u8>,
  /// Where the first block of the list begins.
  start: u32,
  /// As soon as the arena ends behind this byte, an entry can get bytes that were given back before.
  /// No arena ends behind `u32::MAX`, so that stands for never.
  reuses_from: u32,
  seed: u64,
  order: O,
  // All handles must agree on the size of a trailer, even across subtype coercions.
  trailer: PhantomData<fn(T) -> T>,
}

// SAFETY: What changes in a list are its words, and those of `Shared` are atomic. All other bytes of
// an entry were written before a link led to it.
unsafe impl<O: Send, const VERSIONS: bool, T: Trailer + Send> Send
  for List<O, Shared, VERSIONS, T>
{
}
// SAFETY: As above.
unsafe impl<O: Sync, const VERSIONS: bool, T: Trailer + Sync> Sync
  for List<O, Shared, VERSIONS, T>
{
}

impl<O: Clone, M: Memory, const VERSIONS: bool, T: Trailer> Clone for List<O, M, VERSIONS, T> {
  /// Makes another handle to the same list.
  fn clone(&self) -> Self {
    Self {
      arena: self.arena.clone(),
      base: self.base,
      start: self.start,
      reuses_from: self.reuses_from,
      seed: self.seed,
      order: self.order.clone(),
      trailer: PhantomData,
    }
  }
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Makes an empty list in `arena`.
  pub(crate) fn new_in(arena: M::Arena, order: O, seed: u64) -> Result<Self, ArenaError> {
    let format = Format::new::<O, T>(&order, VERSIONS, 0);
    Self::new_with(arena, order, seed, format)
  }

  fn new_with(arena: M::Arena, order: O, seed: u64, format: Format) -> Result<Self, ArenaError> {
    let mut block = arena.alloc_uninit_aligned(BLOCK as u32, BLOCK_ALIGN as u32)?;
    let start = block.offset();
    block
      .fill_zero(BLOCK)
      .expect("the reservation has this size");
    block.commit();

    let list = Self::over(arena, start, order, seed);
    // SAFETY: The block was given to nobody else, and all of it was written.
    unsafe { list.begin(format) };
    Ok(list)
  }

  /// Makes an empty list in the block of this handle. Where nothing is written here, the block has to
  /// have zeros.
  ///
  /// # Safety
  /// The block lies in the arena, and nobody else uses it.
  unsafe fn begin(&self, is: Format) {
    // This part of the header is no word, so it is written before there is a reference to it.
    self
      .base
      .add(self.start as usize + offset_of!(Header<M>, format))
      .cast::<Format>()
      .write(is);
    // `Relaxed`, because nobody else has the list yet. Whoever gets it synchronizes with this thread.
    let header = self.header();
    header.oldest.store(u64::MAX, Relaxed);
    let (head, tail) = (self.head(), self.tail());
    let end = Link::new(tail, Code::END);
    for level in 0..MAX_HEIGHT {
      // The head has a link on every level, and the tail a way back.
      self.link(head, level).store(end.0, Relaxed);
    }
    self.back(tail).store(head.0, Relaxed);
    // Stored last so that a non-zero height marks an initialized list.
    header.height.store(1, Release);
  }
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// A handle to the list whose block begins at `start`.
  fn over(arena: M::Arena, start: u32, order: O, seed: u64) -> Self {
    let base = NonNull::new(arena.raw_mut_ptr()).expect("an arena that has bytes has a start");
    Self {
      arena,
      base,
      start,
      reuses_from: u32::MAX,
      seed,
      order,
      trailer: PhantomData,
    }
  }

  /// Says what the arena does with bytes that are given back. Without this, it keeps none of them.
  ///
  /// An arena that keeps them still takes the bytes for an entry from its end, as long as the entry
  /// fits there. If one does not fit although a sixteenth of the arena is left, it is larger than
  /// that, and the arena has room for no more than sixteen of its kind. So it is enough to expect
  /// entries in such bytes when the last sixteenth has begun.
  pub(crate) fn with_freelist(mut self, freelist: Freelist) -> Self {
    let capacity = self.arena.capacity();
    self.reuses_from = match freelist {
      Freelist::None | Freelist::Discard => u32::MAX,
      _ => (capacity - capacity / 16) as u32,
    };
    self
  }

  #[inline]
  pub(crate) const fn arena(&self) -> &M::Arena {
    &self.arena
  }

  #[inline]
  pub(crate) const fn order(&self) -> &O {
    &self.order
  }

  /// The height of the next entry: each one half as often as the one below it.
  ///
  /// It follows from the seed and from the inserts before. So the same inserts give the same list, and
  /// nobody who does not know the seed can say how high an entry will be.
  #[inline]
  pub(crate) fn height(&self) -> usize {
    self.height_in(&self.arena())
  }

  /// The height of the next entry that gets its bytes from `space`.
  ///
  /// It is made from a number that has to be another one for each entry. If the number stood still,
  /// all entries would have the same height, and a search would go from one to the next. Which number
  /// moves depends on where the bytes come from:
  ///
  /// - From the end of the arena: that moves.
  /// - From the chunk of a writer: then the arena ends where it did, but the place in the chunk moves.
  /// - From bytes that were given back before: then neither moves, but there is one entry more. Every
  ///   insert writes that count, so the threads would wait for each other if all of them read it here
  ///   too. An insert does so only when such bytes can be next.
  #[inline]
  pub(crate) fn height_in(&self, space: &impl Space<M::Arena>) -> usize {
    let end = self.arena().allocated() as u64;
    let mut taken = end | (space.cursor() as u64) << 32;
    if end > u64::from(self.reuses_from) {
      taken = taken.wrapping_add((self.len() as u64) << 32);
    }
    height_from(self.number(taken))
  }

  /// The heights of the entries of a batch. They do not depend on where each of them will lie: how
  /// much memory an entry needs depends on its height, and that is asked first.
  ///
  /// The batch is one piece from the end of the arena, so the next one begins with another number.
  #[inline]
  pub(crate) fn heights(&self) -> Heights {
    Heights(self.number(self.arena().allocated() as u64))
  }

  /// A number that follows from `from`, if one knows the seed.
  #[inline(always)]
  fn number(&self, from: u64) -> u64 {
    crate::splitmix64(self.seed ^ from.wrapping_mul(STEP))
  }

  /// Returns the number of entries, the removed ones too.
  #[inline]
  pub(crate) fn len(&self) -> usize {
    self.header().counts.len.load(Acquire) as usize
  }

  /// Returns a lower bound on entry versions (`u64::MAX` if none): no entry is older, though the
  /// bound can be wider than what is in the list.
  #[inline]
  pub(crate) fn oldest(&self) -> u64 {
    self.header().oldest.load(Acquire)
  }

  /// Returns an upper bound on entry versions (0 if none): no entry is newer, though the bound can
  /// be wider than what is in the list.
  #[inline]
  pub(crate) fn newest(&self) -> u64 {
    self.header().counts.newest.load(Acquire)
  }

  #[inline(always)]
  fn header(&self) -> &Header<M> {
    // SAFETY: A header lies at the start of the block. It has zeros where it has no words.
    unsafe { self.at(self.start as usize) }
  }

  /// The node before the first entry.
  #[inline(always)]
  const fn head(&self) -> Node {
    Node(self.start + HEAD as u32)
  }

  /// The node behind the last entry.
  #[inline(always)]
  const fn tail(&self) -> Node {
    Node(self.start + TAIL as u32)
  }

  /// # Safety
  /// A `U` lies at `offset`, and it does not change but through a word.
  #[inline(always)]
  unsafe fn at<U>(&self, offset: usize) -> &U {
    self.base.add(offset).cast::<U>().as_ref()
  }

  /// The link of a node on one level.
  ///
  /// # Safety
  /// `node` is a node of this list other than the tail, and it is higher than `level`.
  #[inline(always)]
  unsafe fn link(&self, node: Node, level: usize) -> &M::U64 {
    self.at(node.0 as usize - LINK * level)
  }

  /// Reads a link. What it leads to can be read as well: whoever put the link there had written the
  /// node, or had found it behind another link.
  ///
  /// # Safety
  /// As for [`link`](Self::link).
  #[inline(always)]
  unsafe fn next(&self, node: Node, level: usize) -> Link {
    Link(self.link(node, level).load(Acquire))
  }

  /// The word that says where the value of an entry lies.
  ///
  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  unsafe fn value(&self, node: Node) -> &M::U64 {
    self.at(node.0 as usize + VALUE)
  }

  /// The way back: the node that stands before this one on the lowest level.
  ///
  /// # Safety
  /// `node` is a node of this list other than the head.
  #[inline(always)]
  unsafe fn back(&self, node: Node) -> &M::U32 {
    self.at(node.0 as usize + BACK)
  }

  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  unsafe fn shape(&self, node: Node) -> Shape {
    Shape(*self.at(node.0 as usize + SHAPE))
  }

  /// The version of an entry, 0 if entries have none.
  ///
  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  unsafe fn version(&self, node: Node) -> u64 {
    if VERSIONS {
      *self.at(node.0 as usize + VERSION)
    } else {
      0
    }
  }

  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  unsafe fn key(&self, node: Node) -> &[u8] {
    let len = self.shape(node).key_len();
    self.bytes(node.0 as usize + key_at(VERSIONS), len)
  }

  /// The bytes of a value, `None` if the entry is removed.
  ///
  /// # Safety
  /// `value` was loaded from an entry of this list.
  #[inline(always)]
  unsafe fn value_bytes(&self, value: Value) -> Option<&[u8]> {
    if value.is_removed() {
      return None;
    }
    Some(self.bytes(value.offset() as usize + T::SIZE, value.len() - T::SIZE))
  }

  /// # Safety
  /// These bytes lie in the arena, were written, and do not change any more.
  #[inline(always)]
  unsafe fn bytes(&self, offset: usize, len: usize) -> &[u8] {
    slice::from_raw_parts(self.base.as_ptr().add(offset), len)
  }

  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  unsafe fn entry(&self, node: Node) -> Entry<'_, O, M, VERSIONS, T> {
    // `Acquire`, because the value can be younger than the link that led here.
    let value = Value(self.value(node).load(Acquire));
    Entry {
      list: self,
      node,
      value,
    }
  }
}

/// An odd number without a pattern in its bits, so that its multiples have none either.
const STEP: u64 = 0x9e37_79b9_7f4a_7c15;

/// Every height is half as often as the one below it: so are the zeros at the end of a number.
#[inline(always)]
const fn height_from(number: u64) -> usize {
  let height = number.trailing_zeros() as usize + 1;
  if height < MAX_HEIGHT {
    height
  } else {
    MAX_HEIGHT
  }
}

/// The heights of the entries of a batch, one after the other.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Heights(u64);

impl Heights {
  /// Returns the height of the entry with this index, always the same.
  #[inline]
  pub(crate) const fn at(self, index: usize) -> usize {
    let number = self.0.wrapping_add((index as u64).wrapping_mul(STEP));
    height_from(crate::splitmix64(number))
  }
}

/// An entry of a list, with the value that it had when it was found.
pub(crate) struct Entry<'a, O, M: Memory, const VERSIONS: bool, T: Trailer = ()> {
  list: &'a List<O, M, VERSIONS, T>,
  node: Node,
  value: Value,
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> Clone for Entry<'_, O, M, VERSIONS, T> {
  #[inline(always)]
  fn clone(&self) -> Self {
    *self
  }
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> Copy for Entry<'_, O, M, VERSIONS, T> {}

impl<'a, O, M: Memory, const VERSIONS: bool, T: Trailer> Entry<'a, O, M, VERSIONS, T> {
  #[inline]
  pub(crate) const fn list(&self) -> &'a List<O, M, VERSIONS, T> {
    self.list
  }

  #[inline]
  pub(crate) fn key(&self) -> &'a [u8] {
    // SAFETY: `node` is an entry of the list.
    unsafe { self.list.key(self.node) }
  }

  /// Returns the value, `None` if the entry was removed when it was found.
  #[inline]
  pub(crate) fn value(&self) -> Option<&'a [u8]> {
    // SAFETY: `value` was loaded from an entry of the list.
    unsafe { self.list.value_bytes(self.value) }
  }

  /// A removal keeps its trailer. The value and trailer always come from the same word.
  #[inline]
  pub(crate) fn trailer(&self) -> T {
    // SAFETY: Every published word, including a removal, has T::SIZE initialized bytes there.
    let bytes = unsafe { self.list.bytes(self.value.offset() as usize, T::SIZE) };
    T::decode(bytes)
  }

  #[inline(always)]
  pub(crate) fn is_valid(&self, now: T::Now) -> bool {
    self.trailer().is_valid(now)
  }

  #[inline(always)]
  fn is_there(&self, now: T::Now) -> bool {
    !self.value.is_removed() && self.is_valid(now)
  }

  /// Returns the version, 0 if entries have none.
  #[inline]
  pub(crate) fn version(&self) -> u64 {
    // SAFETY: `node` is an entry of the list.
    unsafe { self.list.version(self.node) }
  }
}

#[cfg(test)]
mod tests;
