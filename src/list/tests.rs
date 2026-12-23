//! Tests of the list. Each part has its own.

use rarena_allocator::offset::{Freelist, Options};

use super::{List, Memory};

mod build;
mod check;
mod codes;
mod memory;
mod search;

fn arena<M: Memory>(capacity: u32) -> M::Arena {
  Options::new()
    .with_capacity(capacity)
    .with_maximum_alignment(128)
    .with_freelist(Freelist::None)
    .alloc()
    .unwrap()
}

fn list<O, M: Memory, const VERSIONS: bool>(capacity: u32, order: O) -> List<O, M, VERSIONS> {
  List::new_in(arena::<M>(capacity), order).unwrap()
}
