//! Tests of the list. Each part has its own.

use core::cell::RefCell;
use std::boxed::Box;

use rarena_allocator::segment::{Freelist, SegmentOptions};

use super::{List, Memory, Policy};

/// These orders compare whole keys, so only identical bytes are equivalent.
macro_rules! byte_order {
  ($ty:ty $(, $summary:item)?) => {
    impl keyway::Equivalentor<&[u8]> for $ty {
      fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
        a == b
      }
    }

    impl keyway::Order for $ty {
      fn name(&self) -> &str {
        stringify!($ty)
      }

      $($summary)?
    }
  };
}

mod build;
mod check;
mod codes;
mod file;
mod many;
mod memory;
mod model;
mod search;
mod threads;
mod trailer;
mod walk;
mod write;
mod writer;

pub(crate) use writer::AtHeight;

fn arena<M: Memory>(capacity: u32) -> M::Arena {
  SegmentOptions::new()
    .with_capacity(capacity)
    .with_maximum_alignment(128)
    .with_freelist(Freelist::None)
    .alloc()
    .unwrap()
}

fn list<O: Policy, M: Memory, const VERSIONS: bool>(
  capacity: u32,
  order: O,
) -> List<O, M, VERSIONS> {
  List::new_in(arena::<M>(capacity), order, 0).unwrap()
}

/// A moment at which it matters what others do.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Moment {
  /// The arena has room for a batch, and the batch does not have it yet.
  Room,
  /// There is such an entry, its value was read, and the new one is not there yet.
  Found,
  /// The place is found, and the entry is written.
  Placed,
  /// The entry is linked on the lowest level, and the way back does not lead to it yet.
  Linked,
  /// The entry is linked on all levels below this one.
  Below(usize),
  /// An entry that was there has another value, or none.
  Changed,
  /// A flush has written the whole file, and the file does not say so yet.
  #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
  Written,
}

type Action = Box<dyn FnOnce()>;

std::thread_local! {
  static NEXT: RefCell<Option<(Moment, Action)>> = const { RefCell::new(None) };
}

/// Does something the next time that this thread comes to `moment`: what another thread could do
/// then.
pub(crate) fn at(moment: Moment, action: impl FnOnce() + 'static) {
  NEXT.with_borrow_mut(|next| *next = Some((moment, Box::new(action))));
}

/// Does nothing any more at that moment.
pub(crate) fn forget() {
  NEXT.set(None);
}

/// Is called at every such moment.
pub(super) fn meanwhile(moment: Moment) {
  let action = NEXT.with_borrow_mut(|next| next.take_if(|(when, _)| *when == moment));
  if let Some((_, action)) = action {
    action();
  }
}
