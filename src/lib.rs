#![doc = include_str!("../README.md")]
#![cfg_attr(not(all(feature = "std", test)), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]
#![allow(unexpected_cfgs, clippy::type_complexity, rustdoc::bare_urls)]

#[cfg(not(feature = "std"))]
extern crate alloc as std;

#[cfg(feature = "std")]
extern crate std;

/// The arena-backed skip list core.
#[allow(dead_code, unused_imports)]
mod list;

#[doc(hidden)]
pub use list::bench as __list;

pub use list::Trailer;

#[cfg(feature = "std")]
mod trailer;
#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
pub use trailer::Expires;

mod builder;
mod entries;
/// Error types for skip map operations.
pub mod error;
mod map;
/// Configuration options for skip maps.
pub mod options;
mod typed;
/// Versioned (MVCC) concurrent skip maps.
pub mod versioned;
mod views;

/// Single-threaded skip maps.
pub mod unsync {
  pub use crate::map::unsync::{Entry, Iter, Range, RangeBy, SkipMap, View};

  /// Single-threaded versioned (MVCC) skip maps.
  pub mod versioned {
    pub use crate::versioned::unsync::{Entry, Iter, Range, RangeBy, SkipMap, View};
  }
}

pub use builder::{Build, Builder};
pub use error::Error;
pub use keyway::{
  self, Ascend, Comparable, Comparator, Direction, Equivalent, Equivalentor, Invalid, Natural,
  Order, Out, Stored,
};
pub use map::{Entry, Iter, Range, RangeBy, SkipMap, View};
pub use options::{Freelist, Options};
pub use typed::{By, KeyOrder, With};

#[inline]
pub(crate) const fn splitmix64(mut x: u64) -> u64 {
  x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  x ^ (x >> 31)
}

#[cfg(feature = "std")]
#[inline]
fn next_random_u32() -> u32 {
  use core::{
    cell::Cell,
    sync::atomic::{AtomicU64, Ordering},
  };

  // Monotonic per-thread seed avoids OS syscalls and pointer-to-integer casts
  // while assigning each thread an independent xorshift64* stream.
  static SEED_SEQ: AtomicU64 = AtomicU64::new(1);

  std::thread_local! {
    static STATE: Cell<u64> = Cell::new({
      let seq = SEED_SEQ.fetch_add(1, Ordering::Relaxed);
      let mixed = splitmix64(seq.wrapping_mul(0x9e37_79b9_7f4a_7c15));
      if mixed == 0 {
        0x9e37_79b9_7f4a_7c15
      } else {
        mixed
      }
    });
  }

  STATE.with(|cell| {
    let mut x = cell.get();
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    cell.set(x);
    (x.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as u32
  })
}

#[cfg(not(feature = "std"))]
#[inline]
fn next_random_u32() -> u32 {
  use core::sync::atomic::{AtomicU64, Ordering};

  // Wait-free Weyl counter fed through SplitMix64 for allocation-free no_std height sampling.
  static STATE: AtomicU64 = AtomicU64::new(0x9e37_79b9_7f4a_7c15);

  let s = STATE.fetch_add(0x9e37_79b9_7f4a_7c15, Ordering::Relaxed);
  (splitmix64(s) >> 32) as u32
}

#[cfg(all(test, skl_msan_neg))]
mod tests {
  #[test]
  fn msan_negative_control_reads_uninit_arena_byte() {
    use rarena_allocator::offset::{
      sync::Arena as OffsetSyncArena, Allocator as _, Options as OffsetOptions,
    };

    let arena = OffsetOptions::new()
      .with_capacity(4096)
      .with_zeroed(false)
      .alloc::<OffsetSyncArena>()
      .unwrap();
    let mut vb = arena.alloc_uninit(64).unwrap();
    let raw_ptr = core::hint::black_box(vb.spare_capacity_mut().as_ptr().cast::<u8>());
    let uninit_byte = unsafe { core::ptr::read_volatile(raw_ptr) };
    if uninit_byte == 0xa5 {
      core::hint::black_box(1u8);
    } else {
      core::hint::black_box(2u8);
    }
    drop(vb);
  }
}
