#![doc = include_str!("../README.md")]
#![cfg_attr(not(all(feature = "std", test)), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]
#![allow(
  unexpected_cfgs,
  clippy::type_complexity,
  clippy::mut_from_ref,
  rustdoc::bare_urls
)]

#[cfg(not(feature = "std"))]
extern crate alloc as std;

#[cfg(feature = "std")]
extern crate std;

mod allocator;

pub use allocator::GenericAllocator;

#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
mod memmap;

/// The list that all maps will stand on. None does yet.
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

mod entries;
mod map;
mod typed;
/// Versioned (MVCC) concurrent skip maps.
pub mod versioned;
mod views;

pub use keyway::{
  self, Ascend, Comparable, Comparator, Direction, Equivalent, Equivalentor, Invalid, Natural,
  Order, Out, Stored,
};
pub use map::{Entry, Iter, Range, RangeBy, SkipMap, View};
pub use typed::{By, KeyOrder, With};

#[macro_use]
mod writer;

/// The dynamic key-value type `SkipMap`s.
pub mod dynamic;

/// The generic key-value type `SkipMap`s.
pub mod generic;

/// Error types for the `SkipMap`s.
pub mod error;

/// Options for the `SkipMap`s.
#[macro_use]
pub mod options;
pub use options::Options;

mod traits;
pub use traits::Arena;

mod types;
pub use types::*;

#[cfg(any(
  all(test, not(miri)),
  all_skl_tests,
  skl_msan_neg,
  test_generic_unsync_map,
  test_generic_unsync_versioned,
  test_generic_sync_map,
  test_generic_sync_versioned,
  test_generic_sync_map_concurrent,
  test_generic_sync_multiple_version_concurrent,
  test_generic_sync_map_concurrent_with_optimistic_freelist,
  test_generic_sync_multiple_version_concurrent_with_optimistic_freelist,
  test_generic_sync_map_concurrent_with_pessimistic_freelist,
  test_generic_sync_multiple_version_concurrent_with_pessimistic_freelist,
  test_dynamic_unsync_map,
  test_dynamic_unsync_versioned,
  test_dynamic_sync_map,
  test_dynamic_sync_versioned,
  test_dynamic_sync_map_concurrent,
  test_dynamic_sync_multiple_version_concurrent,
  test_dynamic_sync_map_concurrent_with_optimistic_freelist,
  test_dynamic_sync_multiple_version_concurrent_with_optimistic_freelist,
  test_dynamic_sync_map_concurrent_with_pessimistic_freelist,
  test_dynamic_sync_multiple_version_concurrent_with_pessimistic_freelist,
))]
mod tests;

pub use among;
pub use either;
pub use rarena_allocator::offset::{Allocator, OffsetStats, ReadOnlyView, SubBumpStats};

const MAX_HEIGHT: usize = 1 << 5;
const MIN_VERSION: Version = Version::MIN;
/// The tombstone value size, if a node's value size is equal to this value, then it is a tombstone.
const REMOVE: u32 = u32::MAX;

#[derive(Debug, Clone, Copy)]
pub(crate) struct OffsetSplice {
  pub(crate) prev: u32,
  pub(crate) next: u32,
}

/// A helper struct for caching splice information.
pub struct Inserter<'a, P> {
  spl: [core::mem::MaybeUninit<OffsetSplice>; crate::MAX_HEIGHT],
  // Strictly initialized, monotonically nested prefix: `spl[0..height as usize]` are valid.
  height: u32,
  _m: core::marker::PhantomData<(&'a (), fn() -> P)>,
}

impl<P> Default for Inserter<'_, P> {
  #[inline]
  fn default() -> Self {
    Self {
      spl: [const { core::mem::MaybeUninit::uninit() }; crate::MAX_HEIGHT],
      height: 0,
      _m: core::marker::PhantomData,
    }
  }
}

impl<P> Inserter<'_, P> {
  #[inline]
  pub(crate) const fn height(&self) -> u32 {
    self.height
  }

  #[inline]
  pub(crate) fn reset(&mut self) {
    self.height = 0;
  }
}

#[derive(Debug, Clone, Copy)]
struct Splice<P> {
  prev: P,
  next: P,
}

struct FindResult<P> {
  // both key and version are equal.
  found: bool,
  // only key is equal.
  found_key: Option<allocator::Pointer>,
  splice: Splice<P>,
  curr: Option<P>,
}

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

/// Utility function to generate a random height for a new node.
#[inline]
pub fn random_height(max_height: Height) -> Height {
  let rnd = next_random_u32();
  let mut h = 1;
  let max_height = max_height.to_usize();

  while h < max_height && rnd <= PROBABILITIES[h] {
    h += 1;
  }
  Height::from_u8_unchecked(h as u8)
}

/// Precompute the skiplist probabilities so that only a single random number
/// needs to be generated and so that the optimal pvalue can be used (inverse
/// of Euler's number).
const PROBABILITIES: [u32; MAX_HEIGHT] = {
  const P: f64 = 1.0 / core::f64::consts::E;

  let mut probabilities = [0; MAX_HEIGHT];
  let mut p = 1f64;

  let mut i = 0;
  while i < MAX_HEIGHT {
    probabilities[i] = ((u32::MAX as f64) * p) as u32;
    p *= P;
    i += 1;
  }

  probabilities
};

#[inline]
const fn encode_value_pointer(offset: u32, val_size: u32) -> u64 {
  (val_size as u64) << 32 | offset as u64
}

#[inline]
const fn decode_value_pointer(value: u64) -> (u32, u32) {
  let offset = value as u32;
  let val_size = (value >> 32) as u32;
  (offset, val_size)
}

#[inline]
const fn encode_key_size_and_height(key_size: u32, height: u8) -> u32 {
  // first 27 bits for key_size, last 5 bits for height.
  key_size << 5 | height as u32
}

#[inline]
const fn decode_key_size_and_height(size: u32) -> (u32, u8) {
  let key_size = size >> 5;
  let height = (size & 0b11111) as u8;
  (key_size, height)
}

mod common {
  #[cfg(not(feature = "loom"))]
  pub(crate) use core::sync::atomic::*;

  #[cfg(feature = "loom")]
  pub(crate) use loom::sync::atomic::*;
}

macro_rules! node {
  (
    $(#[$meta:meta])*
    struct $name:ident {
      flags = $flags:expr;

      $($field:ident:$field_ty:ty = $default:expr;)*

      {
        type Link = $link:ty;

        type ValuePointer = $value_pointer:ty;

        type Pointer = $pointer:ty;

        $($tt:tt)*
      }
    }
  ) => {
    $(#[$meta])*
    #[repr(C)]
    pub struct $name {
      // A byte slice is 24 bytes. We are trying to save space here.
      /// Multiple parts of the value are encoded as a single u64 so that it
      /// can be atomically loaded and stored:
      ///   value offset: u32 (bits 0-31)
      ///   value size  : u32 (bits 32-63)
      value: $value_pointer,
      // Immutable. No need to lock to access key.
      key_offset: u32,
      // Immutable. No need to lock to access key.
      key_size_and_height: u32,

      $($field: $field_ty,)*

      // ** DO NOT REMOVE BELOW COMMENT**
      // The below field will be attached after the node, have to comment out
      // this field, because each node will not use the full height, the code will
      // not allocate the full size of the tower.
      //
      // Most nodes do not need to use the full height of the tower, since the
      // probability of each successive level decreases exponentially. Because
      // these elements are never accessed, they do not need to be allocated.
      // Therefore, when a node is allocated in the arena, its memory footprint
      // is deliberately truncated to not include unneeded tower elements.
      //
      // All accesses to elements should use CAS operations, with no need to lock.
      // pub(super) tower: [Link; self.opts.max_height],
    }

    impl ::core::fmt::Debug for $name {
      fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        let (key_size, height) = $crate::decode_key_size_and_height(self.key_size_and_height);
        let (value_offset, value_size) = self.value.load();
        f.debug_struct(stringify!($name))
          .field("value_offset", &value_offset)
          .field("value_size", &value_size)
          .field("key_offset", &self.key_offset)
          .field("key_size", &key_size)
          .field("height", &height)
          $(.field(stringify!($field), &self.$field))*
          .finish()
      }
    }

    impl $crate::allocator::Node for $name {
      type Link = $link;

      type ValuePointer = $value_pointer;

      type Pointer = NodePointer;

      #[inline]
      fn full(value_offset: u32, max_height: u8) -> Self {
        Self {
          value: <$value_pointer>::new(value_offset, 0),
          key_offset: 0,
          key_size_and_height: $crate::encode_key_size_and_height(0, max_height),
          $($field: $default,)*
        }
      }

      #[inline]
      fn new_entry(
        value_offset: u32,
        value_size: u32,
        key_offset: u32,
        key_size_and_height: u32,
        _version: Version,
      ) -> Self {
        Self {
          value: <$value_pointer>::new(value_offset, value_size),
          key_offset,
          key_size_and_height,
          $($field: {
            let _ = $default;
            _version
          },)*
        }
      }

      #[inline]
      fn flags() -> crate::types::internal::Flags {
        $flags
      }
    }

    $($tt)*
  };
}

/// Implementations for concurrent environments.
mod sync;

/// Implementations for single-threaded environments.
#[path = "unsync.rs"]
mod legacy_unsync;

/// Single-threaded skip maps.
pub mod unsync {
  pub use crate::map::unsync::{Entry, Iter, Range, RangeBy, SkipMap, View};

  /// Single-threaded versioned (MVCC) skip maps.
  pub mod versioned {
    pub use crate::versioned::unsync::{Entry, Iter, Range, RangeBy, SkipMap, View};
  }

  pub(crate) use crate::legacy_unsync::{map, multiple_version, RefCounter};
}

mod ref_counter;

#[inline]
fn ty_ref<'a, T: dbutils::types::Type + ?Sized>(src: &'a [u8]) -> T::Ref<'a> {
  unsafe { <T::Ref<'a> as dbutils::types::TypeRef<'a>>::from_slice(src) }
}

pub use dbutils::state::{Active, MaybeTombstone, State};

/// Transfer trait for converting between different states.
pub trait Transfer<'a, D>: sealed::Sealed<'a, D> {}

impl<'a, D, T> Transfer<'a, D> for T where T: sealed::Sealed<'a, D> {}

mod sealed {
  use dbutils::{
    state::State,
    types::{LazyRef, Type},
  };

  pub trait Sealed<'a, I>: State {
    type To;

    /// Returns the input state.
    fn input(data: &Self::Data<'a, I>) -> Self::Data<'a, &'a [u8]>;

    /// Converts the input state to the state.
    fn from_input(input: Option<&'a [u8]>) -> Self::Data<'a, I>
    where
      Self: Sized;

    fn transfer(data: &Self::Data<'a, I>) -> Self::Data<'a, Self::To>;
  }

  impl<'a, I> Sealed<'a, LazyRef<'a, I>> for dbutils::state::Active
  where
    I: Type + ?Sized,
  {
    type To = I::Ref<'a>;

    #[inline]
    fn input(data: &Self::Data<'a, LazyRef<'a, I>>) -> Self::Data<'a, &'a [u8]> {
      data.raw().expect("entry in Active state must have value")
    }

    #[inline]
    fn from_input(input: Option<&'a [u8]>) -> LazyRef<'a, I>
    where
      Self: Sized,
    {
      unsafe { LazyRef::from_raw(input.expect("entry in Active state must have value")) }
    }

    #[inline]
    fn transfer(data: &Self::Data<'a, LazyRef<'a, I>>) -> Self::Data<'a, I::Ref<'a>> {
      *data.get()
    }
  }

  impl<'a, I> Sealed<'a, LazyRef<'a, I>> for dbutils::state::MaybeTombstone
  where
    I: Type + ?Sized,
  {
    type To = I::Ref<'a>;

    #[inline]
    fn input(data: &Self::Data<'a, LazyRef<'a, I>>) -> Option<&'a [u8]> {
      data
        .as_ref()
        .map(|v| v.raw().expect("entry in Active state must have value"))
    }

    #[inline]
    fn from_input(input: Option<&'a [u8]>) -> Option<LazyRef<'a, I>>
    where
      Self: Sized,
    {
      unsafe { input.map(|v| LazyRef::from_raw(v)) }
    }

    #[inline]
    fn transfer(data: &Self::Data<'a, LazyRef<'a, I>>) -> Self::Data<'a, I::Ref<'a>> {
      data.as_ref().map(|v| *v.get())
    }
  }

  impl<'a> Sealed<'a, &'a [u8]> for dbutils::state::Active {
    type To = &'a [u8];

    #[inline]
    fn input(data: &Self::Data<'a, &'a [u8]>) -> Self::Data<'a, &'a [u8]> {
      *data
    }

    #[inline]
    fn from_input(input: Option<&'a [u8]>) -> Self::Data<'a, &'a [u8]>
    where
      Self: Sized,
    {
      input.expect("entry in Active state must have value")
    }

    #[inline]
    fn transfer(data: &Self::Data<'a, &'a [u8]>) -> Self::Data<'a, Self::To> {
      *data
    }
  }

  impl<'a> Sealed<'a, &'a [u8]> for dbutils::state::MaybeTombstone {
    type To = &'a [u8];

    #[inline]
    fn input(data: &Self::Data<'a, &'a [u8]>) -> Option<&'a [u8]> {
      data.as_ref().copied()
    }

    #[inline]
    fn from_input(input: Option<&'a [u8]>) -> Self::Data<'a, &'a [u8]>
    where
      Self: Sized,
    {
      input
    }

    #[inline]
    fn transfer(data: &Self::Data<'a, &'a [u8]>) -> Self::Data<'a, Self::To> {
      data.as_ref().copied()
    }
  }
}
