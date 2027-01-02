#![doc = include_str!("../README.md")]
#![cfg_attr(not(all(feature = "std", test)), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]
#![allow(unexpected_cfgs, clippy::type_complexity, rustdoc::bare_urls)]
// Without files, the documentation still names what is only there for them.
#![cfg_attr(not(feature = "memmap"), allow(rustdoc::broken_intra_doc_links))]

#[cfg(not(feature = "std"))]
extern crate alloc as std;

#[cfg(feature = "std")]
extern crate std;

/// The arena-backed skip list core.
#[allow(dead_code, unused_imports)]
mod list;

#[doc(hidden)]
pub use list::bench as __list;

pub use list::{Found, State, Trailer};

#[cfg(feature = "std")]
mod trailer;
#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
pub use trailer::Expires;

mod builder;
mod entries;
/// Error types for skip map operations.
pub mod error;
mod file;
mod map;
/// Configuration options for skip maps.
pub mod options;
mod typed;
/// Versioned (MVCC) concurrent skip maps.
pub mod versioned;
mod views;
mod writer;

/// Single-threaded skip maps.
pub mod unsync {
  pub use crate::map::unsync::{
    Entry, Iter, Range, RangeBy, Reserved, SkipMap, View, Writer, WriterOwned,
  };

  /// Single-threaded versioned (MVCC) skip maps.
  pub mod versioned {
    pub use crate::versioned::unsync::{
      Entry, Iter, Range, RangeBy, Reserved, SkipMap, View, Writer, WriterOwned,
    };
  }
}

pub use builder::{Build, Builder};
pub use error::{Damage, Error, Mismatch};
pub use keyway::{
  self, Ascend, Comparable, Comparator, Descend, Direction, Equivalent, Equivalentor, Invalid,
  Natural, Order, Out, Stored,
};
pub use map::{Entry, Iter, Range, RangeBy, Reserved, SkipMap, View, Writer, WriterOwned};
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
pub(crate) fn default_seed() -> u64 {
  use core::hash::BuildHasher;
  std::collections::hash_map::RandomState::new().hash_one(0u64)
}

#[cfg(not(feature = "std"))]
#[inline]
pub(crate) fn default_seed() -> u64 {
  use core::sync::atomic::{AtomicU64, Ordering};

  static SEED: AtomicU64 = AtomicU64::new(0x9e37_79b9_7f4a_7c15);

  splitmix64(SEED.fetch_add(0x9e37_79b9_7f4a_7c15, Ordering::Relaxed))
}

#[cfg(all(test, not(feature = "std")))]
mod no_std_seed_tests {
  #[test]
  fn no_std_default_seed_produces_distinct_values() {
    let mut seeds = [0u64; 8];
    for slot in &mut seeds {
      *slot = crate::default_seed();
    }
    for i in 0..seeds.len() {
      for j in (i + 1)..seeds.len() {
        assert_ne!(seeds[i], seeds[j]);
      }
    }
  }
}

#[cfg(all(test, skl_msan_neg))]
mod tests {
  #[test]
  fn msan_negative_control_reads_uninit_arena_byte() {
    use rarena_allocator::segment::{
      AnySegment as _, Segment as OffsetSyncArena, SegmentOptions as OffsetOptions,
    };

    let arena = OffsetOptions::new()
      .with_capacity(4096)
      .with_zeroed(false)
      .alloc::<OffsetSyncArena<'static>>()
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
