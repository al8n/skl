//! The words of a list, where its bytes come from, and its first block.

use core::{num::NonZeroU32, sync::atomic::Ordering::Relaxed};

use rarena_allocator::segment::AnySegment;

use crate::list::{
  memory::{Word, BLOCK, BLOCK_ALIGN},
  node::{Code, Link},
  Ascend, List, Local, Memory, Shared, Space, MAX_HEIGHT,
};

use super::{arena, list};

fn word<W: Word<u64>>() {
  let word = W::new(5);
  assert_eq!(word.swap(7, Relaxed), 5);
  assert_eq!(word.exchange(5, 9, Relaxed, Relaxed), Err(7));
  assert_eq!(word.exchange(7, 9, Relaxed, Relaxed), Ok(7));
  word.raise(8, Relaxed);
  assert_eq!(word.load(Relaxed), 9);
  word.raise(12, Relaxed);
  assert_eq!(word.load(Relaxed), 12);
  word.lower(13, Relaxed);
  assert_eq!(word.load(Relaxed), 12);
  word.lower(3, Relaxed);
  assert_eq!(word.load(Relaxed), 3);
  word.add(4, Relaxed);
  assert_eq!(word.load(Relaxed), 7);
  word.store(1, Relaxed);
  assert_eq!(word.load(Relaxed), 1);
}

#[test]
fn a_cell_does_what_an_atomic_number_does() {
  word::<<Shared as Memory>::U64>();
  word::<<Local as Memory>::U64>();
}

fn takes_back<A: AnySegment>(arena: &A, mut space: impl Space<A>, left: impl Fn() -> usize) {
  let before = left();
  for (size, align) in [(24, 8), (7, 1), (100, 8)] {
    let reserved = space.reserve(size, align).unwrap();
    assert!(reserved.capacity() >= size);
    let address = arena.raw_ptr().addr() + reserved.offset() as usize;
    assert_eq!(address % align as usize, 0);
    drop(reserved);
    assert_eq!(left(), before);
  }
}

fn space<M: Memory>() {
  let arena = arena::<M>(4096);
  takes_back(&arena, &arena, || arena.remaining());
  let chunk = NonZeroU32::new(512).unwrap();
  let mut sub_bump = arena.sub_bump(chunk).unwrap();
  // The first reservation takes the chunk.
  drop(Space::reserve(&mut sub_bump, 1, 1).unwrap());
  takes_back(&arena, sub_bump, || arena.remaining());
  takes_back(&arena, arena.sub_bump_owned(chunk).unwrap(), || 0);
}

#[test]
fn a_reservation_goes_back() {
  space::<Shared>();
  space::<Local>();
}

fn empty<M: Memory>() {
  let arena = arena::<M>(4096);
  // Two lists in one arena, behind something else.
  arena.alloc_uninit(3).unwrap().commit();
  let first: List<_, M, false> = List::new_in(arena.clone(), Ascend, 0).unwrap();
  let second: List<_, M, true> = List::new_in(arena.clone(), Ascend, 0).unwrap();
  assert!(first.start as usize + BLOCK <= second.start as usize);
  assert_eq!(
    (first.base.addr().get() + first.start as usize) % BLOCK_ALIGN,
    0
  );

  assert_eq!(
    (second.len(), second.oldest(), second.newest()),
    (0, u64::MAX, 0)
  );
  let end = Link::new(second.tail(), Code::END);
  for level in 0..MAX_HEIGHT {
    // SAFETY: The head has all links.
    assert_eq!(unsafe { second.next(second.head(), level) }, end);
  }
  // SAFETY: The tail has a way back.
  let back = unsafe { second.back(second.tail()).load(Relaxed) };
  assert_eq!(back, second.head().0);
  first.check().unwrap();
  second.check().unwrap();
}

#[test]
fn a_new_list_is_empty() {
  empty::<Shared>();
  empty::<Local>();
  let list: List<_, Shared, true> = list(4096, Ascend);
  let other = list.clone();
  assert_eq!((list.start, list.base), (other.start, other.base));
}

#[test]
fn an_arena_can_be_too_small() {
  let list: Result<List<_, Shared, true>, _> = List::new_in(arena::<Shared>(500), Ascend, 0);
  assert!(list.is_err());
}
