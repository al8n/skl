pub use rarena_allocator::offset::sync::Arena;

use std::sync::Arc;

use crate::internal::Flags;

use super::{
  allocator::{Link as ContainerLink, *},
  common::*,
  decode_value_pointer, encode_value_pointer, Version, MIN_VERSION, REMOVE,
};

/// The reference counter type used in the `SkipMap`.
pub type RefCounter = Arc<AtomicUsize>;

#[derive(Debug)]
#[repr(C, align(128))]
struct VersionedMetaRead {
  /// The minimum MVCC version of the skiplist.
  minimum_version: AtomicU64,
  magic_version: u16,
  /// Current height. 1 <= height <= 31.
  height: AtomicU8,
  flags: Flags,
  _pad: [u8; 116],
}

#[derive(Debug)]
#[repr(C, align(128))]
struct VersionedMetaWrite {
  /// The maximum MVCC version of the skiplist.
  maximum_version: AtomicU64,
  len: AtomicU32,
  _pad: [u8; 116],
}

/// Versioned header of the skiplist.
#[derive(Debug)]
#[repr(C)]
pub struct VersionedMeta {
  // Read-mostly fields (`height`, `minimum_version`) sit on their own 128-byte cache line
  // with explicit zeroed padding so concurrent writers updating `len`/`maximum_version` do
  // not invalidate readers and no uninitialized struct padding is written to storage.
  read: VersionedMetaRead,
  write: VersionedMetaWrite,
}

impl crate::allocator::Meta for VersionedMeta {
  #[inline]
  fn new(version: u16) -> Self {
    Self {
      read: VersionedMetaRead {
        // No version yet. The first insert lowers it.
        minimum_version: AtomicU64::new(Version::MAX),
        magic_version: version,
        height: AtomicU8::new(1),
        flags: Flags::MULTIPLE_VERSION,
        _pad: [0; 116],
      },
      write: VersionedMetaWrite {
        maximum_version: AtomicU64::new(0),
        len: AtomicU32::new(0),
        _pad: [0; 116],
      },
    }
  }

  #[inline]
  fn magic_version(&self) -> u16 {
    self.read.magic_version
  }

  #[inline]
  fn maximum_version(&self) -> u64 {
    self.write.maximum_version.load(Ordering::Acquire)
  }

  #[inline]
  fn minimum_version(&self) -> u64 {
    self.read.minimum_version.load(Ordering::Acquire)
  }

  #[inline]
  fn height(&self) -> u8 {
    self.read.height.load(Ordering::Acquire)
  }

  #[inline]
  fn flags(&self) -> Flags {
    self.read.flags
  }

  #[inline]
  fn len(&self) -> u32 {
    self.write.len.load(Ordering::Acquire)
  }

  #[inline]
  fn increase_len(&self) {
    self.write.len.fetch_add(1, Ordering::Release);
  }

  fn update_maximum_version(&self, version: Version) {
    let mut current = self.write.maximum_version.load(Ordering::Relaxed);
    loop {
      if version <= current {
        return;
      }

      // Release publishes the linked node to readers calling `maximum_version()`
      // with Acquire; CAS failure only refreshes the scalar bound.
      match self.write.maximum_version.compare_exchange_weak(
        current,
        version,
        Ordering::Release,
        Ordering::Relaxed,
      ) {
        Ok(_) => break,
        Err(v) => current = v,
      }
    }
  }

  fn update_minimum_version(&self, version: Version) {
    let mut current = self.read.minimum_version.load(Ordering::Relaxed);
    loop {
      if version >= current {
        return;
      }

      // Release publishes the linked node to readers calling `minimum_version()`
      // with Acquire; CAS failure only refreshes the scalar bound.
      match self.read.minimum_version.compare_exchange_weak(
        current,
        version,
        Ordering::Release,
        Ordering::Relaxed,
      ) {
        Ok(_) => break,
        Err(v) => current = v,
      }
    }
  }

  #[inline]
  fn compare_exchange_height_weak(
    &self,
    current: u8,
    new: u8,
    success: Ordering,
    failure: Ordering,
  ) -> Result<u8, u8> {
    self
      .read
      .height
      .compare_exchange_weak(current, new, success, failure)
  }
}

#[derive(Debug)]
#[repr(C, align(128))]
struct MetaRead {
  magic_version: u16,
  /// Current height. 1 <= height <= 31.
  height: AtomicU8,
  flags: Flags,
  _pad: [u8; 124],
}

#[derive(Debug)]
#[repr(C, align(128))]
struct MetaWrite {
  len: AtomicU32,
  _pad: [u8; 124],
}

/// Meta of the skipmap.
#[derive(Debug)]
#[repr(C)]
pub struct Meta {
  // Isolate read-mostly `height` from writer-contended `len` with explicit zeroed padding.
  read: MetaRead,
  write: MetaWrite,
}

impl crate::allocator::Meta for Meta {
  #[inline]
  fn new(version: u16) -> Self {
    Self {
      read: MetaRead {
        magic_version: version,
        height: AtomicU8::new(1),
        flags: Flags::empty(),
        _pad: [0; 124],
      },
      write: MetaWrite {
        len: AtomicU32::new(0),
        _pad: [0; 124],
      },
    }
  }

  #[inline]
  fn magic_version(&self) -> u16 {
    self.read.magic_version
  }

  #[inline]
  fn maximum_version(&self) -> u64 {
    MIN_VERSION
  }

  #[inline]
  fn minimum_version(&self) -> u64 {
    MIN_VERSION
  }

  #[inline]
  fn height(&self) -> u8 {
    self.read.height.load(Ordering::Acquire)
  }

  #[inline]
  fn flags(&self) -> Flags {
    self.read.flags
  }

  #[inline]
  fn len(&self) -> u32 {
    self.write.len.load(Ordering::Acquire)
  }

  #[inline]
  fn increase_len(&self) {
    self.write.len.fetch_add(1, Ordering::Release);
  }

  fn update_maximum_version(&self, _: Version) {}

  fn update_minimum_version(&self, _: Version) {}

  #[inline]
  fn compare_exchange_height_weak(
    &self,
    current: u8,
    new: u8,
    success: Ordering,
    failure: Ordering,
  ) -> Result<u8, u8> {
    self
      .read
      .height
      .compare_exchange_weak(current, new, success, failure)
  }
}

/// Atomic value pointer.
#[repr(C, align(8))]
pub struct AtomicValuePointer(AtomicU64);

impl core::fmt::Debug for AtomicValuePointer {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let (offset, len) = decode_value_pointer(self.0.load(Ordering::Relaxed));
    f.debug_struct("AtomicValuePointer")
      .field("offset", &offset)
      .field("len", &len)
      .finish()
  }
}

impl AtomicValuePointer {
  #[inline]
  fn new(offset: u32, len: u32) -> Self {
    Self(AtomicU64::new(encode_value_pointer(offset, len)))
  }
}

impl ValuePointer for AtomicValuePointer {
  const REMOVE: u32 = REMOVE;

  #[inline]
  fn load(&self) -> (u32, u32) {
    decode_value_pointer(AtomicU64::load(&self.0, Ordering::Acquire))
  }

  #[inline]
  fn swap(&self, offset: u32, len: u32) -> (u32, u32) {
    decode_value_pointer(
      self
        .0
        .swap(encode_value_pointer(offset, len), Ordering::AcqRel),
    )
  }

  #[inline]
  fn compare_remove(&self, success: Ordering, failure: Ordering) -> Result<(u32, u32), (u32, u32)> {
    let old = self.0.load(Ordering::Acquire);
    let (offset, _) = decode_value_pointer(old);
    let new = encode_value_pointer(offset, Self::REMOVE);
    // A failure returns the value that another thread has just written, and the caller reads it.
    let failure = match failure {
      Ordering::Relaxed => Ordering::Acquire,
      stronger => stronger,
    };
    self
      .0
      .compare_exchange(old, new, success, failure)
      .map(decode_value_pointer)
      .map_err(decode_value_pointer)
  }

  #[inline]
  fn replace(&self, old: (u32, u32), offset: u32, len: u32) -> Result<(), (u32, u32)> {
    let old = encode_value_pointer(old.0, old.1);
    let new = encode_value_pointer(offset, len);
    // `Release` shows the bytes of the value to those who acquire it. A failure returns the value of
    // another thread, and the caller reads it.
    self
      .0
      .compare_exchange(old, new, Ordering::AcqRel, Ordering::Acquire)
      .map(|_| ())
      .map_err(decode_value_pointer)
  }
}

/// Link to the previous and next node.
#[derive(Debug)]
#[repr(C)]
pub struct Link {
  next_offset: AtomicU32,
  prev_offset: AtomicU32,
}

impl ContainerLink for Link {
  #[inline]
  fn new(next_offset: u32, prev_offset: u32) -> Self {
    Self {
      next_offset: AtomicU32::new(next_offset),
      prev_offset: AtomicU32::new(prev_offset),
    }
  }

  #[inline]
  fn next_offset(&self) -> u32 {
    self.next_offset.load(Ordering::Acquire)
  }

  #[inline]
  fn prev_offset(&self) -> u32 {
    self.prev_offset.load(Ordering::Acquire)
  }

  #[inline]
  fn store_next_offset(&self, offset: u32, ordering: Ordering) {
    self.next_offset.store(offset, ordering);
  }

  #[inline]
  fn store_prev_offset(&self, offset: u32, ordering: Ordering) {
    self.prev_offset.store(offset, ordering);
  }

  #[inline]
  fn cas_next_offset(
    &self,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
  ) -> Result<u32, u32> {
    self
      .next_offset
      .compare_exchange(current, new, success, failure)
  }

  #[inline]
  fn cas_prev_offset(
    &self,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
  ) -> Result<u32, u32> {
    self
      .prev_offset
      .compare_exchange(current, new, success, failure)
  }
}

/// A skipmap implementation with version support. See [`SkipMap`](multiple_version::SkipMap) for more information.
pub mod multiple_version;

/// A skipmap implementation without version support. See [`SkipMap`](map::SkipMap) for more information.
pub mod map;

const _: () = {
  use core::mem::{align_of, offset_of, size_of};

  assert!(size_of::<MetaRead>() == 128);
  assert!(align_of::<MetaRead>() == 128);
  assert!(offset_of!(MetaRead, magic_version) == 0);
  assert!(offset_of!(MetaRead, height) == 2);
  assert!(offset_of!(MetaRead, flags) == 3);
  assert!(offset_of!(MetaRead, _pad) == 4);

  assert!(size_of::<MetaWrite>() == 128);
  assert!(align_of::<MetaWrite>() == 128);
  assert!(offset_of!(MetaWrite, len) == 0);
  assert!(offset_of!(MetaWrite, _pad) == 4);

  assert!(size_of::<Meta>() == 256);
  assert!(align_of::<Meta>() == 128);
  assert!(offset_of!(Meta, read) == 0);
  assert!(offset_of!(Meta, write) == 128);

  assert!(size_of::<VersionedMetaRead>() == 128);
  assert!(align_of::<VersionedMetaRead>() == 128);
  assert!(offset_of!(VersionedMetaRead, minimum_version) == 0);
  assert!(offset_of!(VersionedMetaRead, magic_version) == 8);
  assert!(offset_of!(VersionedMetaRead, height) == 10);
  assert!(offset_of!(VersionedMetaRead, flags) == 11);
  assert!(offset_of!(VersionedMetaRead, _pad) == 12);

  assert!(size_of::<VersionedMetaWrite>() == 128);
  assert!(align_of::<VersionedMetaWrite>() == 128);
  assert!(offset_of!(VersionedMetaWrite, maximum_version) == 0);
  assert!(offset_of!(VersionedMetaWrite, len) == 8);
  assert!(offset_of!(VersionedMetaWrite, _pad) == 12);

  assert!(size_of::<VersionedMeta>() == 256);
  assert!(align_of::<VersionedMeta>() == 128);
  assert!(offset_of!(VersionedMeta, read) == 0);
  assert!(offset_of!(VersionedMeta, write) == 128);

  assert!(size_of::<Link>() == 8);
  assert!(align_of::<Link>() == 4);
  assert!(size_of::<AtomicValuePointer>() == 8);
  assert!(align_of::<AtomicValuePointer>() == 8);
};
