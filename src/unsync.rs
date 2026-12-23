pub use rarena_allocator::offset::unsync::Arena;

use core::cell::UnsafeCell;

use crate::internal::Flags;

use super::{
  allocator::{Link as ContainerLink, *},
  common::*,
  decode_value_pointer, encode_value_pointer, Version, MIN_VERSION, REMOVE,
};

/// The reference counter type used in the unsync `SkipMap`.
pub type RefCounter = std::rc::Rc<core::cell::Cell<usize>>;

#[derive(Debug)]
#[repr(C, align(128))]
struct VersionedMetaRead {
  /// The minimum MVCC version of the skiplist.
  minimum_version: UnsafeCell<u64>,
  magic_version: u16,
  /// Current height. 1 <= height <= 31.
  height: UnsafeCell<u8>,
  flags: Flags,
  _pad: [u8; 116],
}

#[derive(Debug)]
#[repr(C, align(128))]
struct VersionedMetaWrite {
  /// The maximum MVCC version of the skiplist.
  maximum_version: UnsafeCell<u64>,
  len: UnsafeCell<u32>,
  _pad: [u8; 116],
}

/// Versioned header of the skipmap.
#[derive(Debug)]
#[repr(C)]
pub struct VersionedMeta {
  // Mirrors `sync::VersionedMeta` layout with explicit zeroed padding so file-backed
  // arenas remain interchangeable without writing uninitialized struct padding.
  read: VersionedMetaRead,
  write: VersionedMetaWrite,
}

impl crate::allocator::Meta for VersionedMeta {
  #[inline]
  fn new(version: u16) -> Self {
    Self {
      read: VersionedMetaRead {
        // No version yet. The first insert lowers it.
        minimum_version: UnsafeCell::new(Version::MAX),
        magic_version: version,
        height: UnsafeCell::new(1),
        flags: Flags::MULTIPLE_VERSION,
        _pad: [0; 116],
      },
      write: VersionedMetaWrite {
        maximum_version: UnsafeCell::new(0),
        len: UnsafeCell::new(0),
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
    unsafe { *self.write.maximum_version.get() }
  }

  #[inline]
  fn minimum_version(&self) -> u64 {
    unsafe { *self.read.minimum_version.get() }
  }

  #[inline]
  fn height(&self) -> u8 {
    unsafe { *self.read.height.get() }
  }

  #[inline]
  fn flags(&self) -> Flags {
    self.read.flags
  }

  #[inline]
  fn len(&self) -> u32 {
    unsafe { *self.write.len.get() }
  }

  #[inline]
  fn increase_len(&self) {
    unsafe {
      *self.write.len.get() += 1;
    }
  }

  fn update_maximum_version(&self, version: Version) {
    unsafe {
      let current = *self.write.maximum_version.get();
      if version > current {
        *self.write.maximum_version.get() = version;
      }
    }
  }

  fn update_minimum_version(&self, version: Version) {
    unsafe {
      let current = *self.read.minimum_version.get();
      if version < current {
        *self.read.minimum_version.get() = version;
      }
    }
  }

  #[inline]
  fn compare_exchange_height_weak(
    &self,
    current: u8,
    new: u8,
    _: Ordering,
    _: Ordering,
  ) -> Result<u8, u8> {
    unsafe {
      let height = self.read.height.get();
      assert_eq!(
        current, *height,
        "current height is not equal to the actual height in unsync version `VersionedMeta`"
      );
      *height = new;
      Ok(current)
    }
  }
}

#[derive(Debug)]
#[repr(C, align(128))]
struct MetaRead {
  magic_version: u16,
  /// Current height. 1 <= height <= 31.
  height: UnsafeCell<u8>,
  flags: Flags,
  _pad: [u8; 124],
}

#[derive(Debug)]
#[repr(C, align(128))]
struct MetaWrite {
  len: UnsafeCell<u32>,
  _pad: [u8; 124],
}

/// Meta of the skipmap.
#[derive(Debug)]
#[repr(C)]
pub struct Meta {
  // Mirrors `sync::Meta` layout with explicit zeroed padding so file-backed arenas remain interchangeable.
  read: MetaRead,
  write: MetaWrite,
}

impl crate::allocator::Meta for Meta {
  #[inline]
  fn new(version: u16) -> Self {
    Self {
      read: MetaRead {
        magic_version: version,
        height: UnsafeCell::new(1),
        flags: Flags::empty(),
        _pad: [0; 124],
      },
      write: MetaWrite {
        len: UnsafeCell::new(0),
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
    unsafe { *self.read.height.get() }
  }

  #[inline]
  fn flags(&self) -> Flags {
    self.read.flags
  }

  #[inline]
  fn len(&self) -> u32 {
    unsafe { *self.write.len.get() }
  }

  #[inline]
  fn increase_len(&self) {
    unsafe {
      *self.write.len.get() += 1;
    }
  }

  fn update_maximum_version(&self, _: Version) {}

  fn update_minimum_version(&self, _: Version) {}

  #[inline]
  fn compare_exchange_height_weak(
    &self,
    current: u8,
    new: u8,
    _: Ordering,
    _: Ordering,
  ) -> Result<u8, u8> {
    unsafe {
      let height = self.read.height.get();
      assert_eq!(
        current, *height,
        "current height is not equal to the actual height in unsync version `Meta`"
      );
      *height = new;
      Ok(current)
    }
  }
}

/// Atomic value pointer.
#[repr(C, align(8))]
pub struct UnsyncValuePointer(UnsafeCell<u64>);

impl core::fmt::Debug for UnsyncValuePointer {
  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
    let (offset, len) = decode_value_pointer(unsafe { *self.0.get() });
    f.debug_struct("UnsyncValuePointer")
      .field("offset", &offset)
      .field("len", &len)
      .finish()
  }
}

impl UnsyncValuePointer {
  #[inline]
  fn new(offset: u32, len: u32) -> Self {
    Self(UnsafeCell::new(encode_value_pointer(offset, len)))
  }
}

impl ValuePointer for UnsyncValuePointer {
  const REMOVE: u32 = REMOVE;

  #[inline]
  fn load(&self) -> (u32, u32) {
    decode_value_pointer(unsafe { *self.0.get() })
  }

  #[inline]
  fn swap(&self, offset: u32, len: u32) -> (u32, u32) {
    let new = encode_value_pointer(offset, len);
    unsafe {
      let old = *self.0.get();
      *self.0.get() = new;
      decode_value_pointer(old)
    }
  }

  #[inline]
  fn compare_remove(&self, _: Ordering, _: Ordering) -> Result<(u32, u32), (u32, u32)> {
    unsafe {
      let ptr = self.0.get();
      let old = *ptr;

      let (offset, size) = decode_value_pointer(old);
      *ptr = encode_value_pointer(offset, Self::REMOVE);

      Ok((offset, size))
    }
  }

  #[inline]
  fn replace(&self, old: (u32, u32), offset: u32, len: u32) -> Result<(), (u32, u32)> {
    let now = self.load();
    if now != old {
      return Err(now);
    }
    self.swap(offset, len);
    Ok(())
  }
}

/// Link to the previous and next node.
#[derive(Debug)]
#[repr(C)]
pub struct Link {
  next_offset: UnsafeCell<u32>,
  prev_offset: UnsafeCell<u32>,
}

impl ContainerLink for Link {
  #[inline]
  fn new(next_offset: u32, prev_offset: u32) -> Self {
    Self {
      next_offset: UnsafeCell::new(next_offset),
      prev_offset: UnsafeCell::new(prev_offset),
    }
  }

  #[inline]
  fn next_offset(&self) -> u32 {
    unsafe { *self.next_offset.get() }
  }

  #[inline]
  fn prev_offset(&self) -> u32 {
    unsafe { *self.prev_offset.get() }
  }

  #[inline]
  fn store_next_offset(&self, offset: u32, _: Ordering) {
    unsafe {
      *self.next_offset.get() = offset;
    }
  }

  #[inline]
  fn store_prev_offset(&self, offset: u32, _: Ordering) {
    unsafe {
      *self.prev_offset.get() = offset;
    }
  }

  #[inline]
  fn cas_next_offset(&self, current: u32, new: u32, _: Ordering, _: Ordering) -> Result<u32, u32> {
    replace_link(&self.next_offset, current, new)
  }

  #[inline]
  fn cas_prev_offset(&self, current: u32, new: u32, _: Ordering, _: Ordering) -> Result<u32, u32> {
    replace_link(&self.prev_offset, current, new)
  }
}

/// Repoints a link from `current` to `new`, or returns where it leads instead.
///
/// It can lead elsewhere on one thread too: a writer remembers its place, and other inserts go on
/// around it.
#[inline]
fn replace_link(link: &UnsafeCell<u32>, current: u32, new: u32) -> Result<u32, u32> {
  // SAFETY: The list is not `Sync`, and no reference into the cell is ever handed out.
  unsafe {
    let old = *link.get();
    if old != current {
      return Err(old);
    }
    *link.get() = new;
    Ok(old)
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
  assert!(size_of::<UnsyncValuePointer>() == 8);
  assert!(align_of::<UnsyncValuePointer>() == 8);
};
