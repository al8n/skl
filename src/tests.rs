#![allow(dead_code)]

// #[cfg(any(
//   all(test, not(miri)),
//   all_skl_tests,
//   test_generic_unsync_map,
//   test_generic_unsync_versioned,
//   test_generic_sync_map,
//   test_generic_sync_versioned,
//   test_generic_sync_map_concurrent,
//   test_generic_sync_multiple_version_concurrent,
//   test_generic_sync_map_concurrent_with_optimistic_freelist,
//   test_generic_sync_multiple_version_concurrent_with_optimistic_freelist,
//   test_generic_sync_map_concurrent_with_pessimistic_freelist,
//   test_generic_sync_multiple_version_concurrent_with_pessimistic_freelist,
// ))]
#[cfg(test)]
pub mod generic;

#[cfg(test)]
mod falsifiers;

#[cfg(all(test, feature = "memmap", not(target_family = "wasm"), not(miri)))]
mod file_open;

#[cfg(any(
  all(test, not(miri)),
  all_skl_tests,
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
pub mod dynamic;

pub(crate) const KB: usize = 1 << 10;
const ARENA_SIZE: usize = 1 << 20;

/// Only used for testing
pub fn key(i: usize) -> std::vec::Vec<u8> {
  ::std::format!("{:05}", i).into_bytes()
}

/// Only used for testing
pub fn int_key(i: usize) -> std::vec::Vec<u8> {
  ::std::format!("{i}").into_bytes()
}

/// Only used for testing
#[cfg(all(feature = "std", not(miri)))]
pub fn big_value(i: usize) -> std::vec::Vec<u8> {
  let digits = ::std::format!("{i}");
  let mut buf = ::std::vec![b'0'; 1_048_576usize.max(digits.len())];
  let start = buf.len() - digits.len();
  buf[start..].copy_from_slice(digits.as_bytes());
  buf
}

/// Only used for testing
pub fn new_value(i: usize) -> std::vec::Vec<u8> {
  ::std::format!("{:05}", i).into_bytes()
}

fn make_int_key(i: usize) -> std::vec::Vec<u8> {
  ::std::format!("{:05}", i).into_bytes()
}

fn make_value(i: usize) -> std::vec::Vec<u8> {
  ::std::format!("v{:05}", i).into_bytes()
}

pub(crate) fn shuffle<T>(slice: &mut [T], mut state: u64) {
  let len = slice.len();
  for i in (1..len).rev() {
    state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let j = (crate::splitmix64(state) as usize) % (i + 1);
    slice.swap(i, j);
  }
}

#[test]
fn random_height_bounds_and_distribution() {
  use crate::{random_height, Height};

  for _ in 0..128 {
    assert_eq!(random_height(Height::MIN), 1);
  }

  let max_h = Height::new();
  #[cfg(miri)]
  const SAMPLES: usize = 256;
  #[cfg(not(miri))]
  const SAMPLES: usize = 10_000;

  let mut sum = 0usize;
  let mut saw_gt_one = false;
  for _ in 0..SAMPLES {
    let h = random_height(max_h).to_usize();
    assert!((1..=max_h.to_usize()).contains(&h));
    if h > 1 {
      saw_gt_one = true;
    }
    sum += h;
  }
  assert!(saw_gt_one);
  assert!(sum >= SAMPLES);

  #[cfg(not(miri))]
  {
    // Geometric(1 - 1/e) expected height is 1 / (1 - 1/e) ~= 1.582.
    let mean = sum as f64 / SAMPLES as f64;
    assert!(
      (1.3..=1.9).contains(&mean),
      "unexpected random_height mean: {mean}"
    );
  }

  #[cfg(feature = "std")]
  {
    let t1 = std::thread::spawn(move || {
      (0..64)
        .map(|_| random_height(max_h).to_u8())
        .collect::<std::vec::Vec<_>>()
    });
    let t2 = std::thread::spawn(move || {
      (0..64)
        .map(|_| random_height(max_h).to_u8())
        .collect::<std::vec::Vec<_>>()
    });
    assert_ne!(t1.join().unwrap(), t2.join().unwrap());
  }
}

#[test]
fn fast_compression_reuses_exact_mvcc_key_without_prefix_scan() {
  use crate::{
    dynamic::{
      multiple_version::{sync::SkipMap as DynamicMvcc, Map as DynamicMvccMap},
      Builder as DynamicBuilder,
    },
    generic::{
      multiple_version::{sync::SkipMap as GenericMvcc, Map as GenericMvccMap},
      Ascend, Builder as GenericBuilder,
    },
    options::CompressionPolicy,
    Arena as _, Height,
  };

  let long_key = [b'k'; 256];
  let prefix_key = &long_key[..128];
  let h1 = Height::MIN;

  // Generic MVCC: exact-equal key reuse saves key bytes; prefix key allocates independently.
  let gen_none = GenericBuilder::<Ascend>::new()
    .with_capacity(64 * 1024)
    .with_compression_policy(CompressionPolicy::None)
    .alloc::<GenericMvcc<[u8], [u8]>>()
    .unwrap();
  let gen_fast = GenericBuilder::<Ascend>::new()
    .with_capacity(64 * 1024)
    .with_compression_policy(CompressionPolicy::Fast)
    .alloc::<GenericMvcc<[u8], [u8]>>()
    .unwrap();

  gen_none
    .insert_at_height(1, h1, long_key.as_slice(), b"v1".as_slice())
    .unwrap();
  gen_none
    .insert_at_height(2, h1, long_key.as_slice(), b"v2".as_slice())
    .unwrap();
  gen_fast
    .insert_at_height(1, h1, long_key.as_slice(), b"v1".as_slice())
    .unwrap();
  gen_fast
    .insert_at_height(2, h1, long_key.as_slice(), b"v2".as_slice())
    .unwrap();

  assert!(
    gen_fast.allocated() + 200 <= gen_none.allocated(),
    "exact-equal MVCC key must be reused under CompressionPolicy::Fast"
  );
  assert_eq!(
    gen_fast.get(1, long_key.as_slice()).unwrap().raw_value(),
    b"v1"
  );
  assert_eq!(
    gen_fast.get(2, long_key.as_slice()).unwrap().raw_value(),
    b"v2"
  );

  // Prefix key is NOT scanned/aliased to `long_key`'s buffer.
  let before_prefix_none = gen_none.allocated();
  let before_prefix_fast = gen_fast.allocated();
  gen_none
    .insert_at_height(1, h1, prefix_key, b"vp".as_slice())
    .unwrap();
  gen_fast
    .insert_at_height(1, h1, prefix_key, b"vp".as_slice())
    .unwrap();
  assert_eq!(
    gen_fast.allocated() - before_prefix_fast,
    gen_none.allocated() - before_prefix_none,
    "prefix keys must not be scanned or aliased"
  );
  assert_eq!(gen_fast.get(1, prefix_key).unwrap().raw_value(), b"vp");

  // Dynamic MVCC: identical contract.
  let dyn_none = DynamicBuilder::new()
    .with_capacity(64 * 1024)
    .with_compression_policy(CompressionPolicy::None)
    .alloc::<DynamicMvcc>()
    .unwrap();
  let dyn_fast = DynamicBuilder::new()
    .with_capacity(64 * 1024)
    .with_compression_policy(CompressionPolicy::Fast)
    .alloc::<DynamicMvcc>()
    .unwrap();

  dyn_none
    .insert_at_height(1, h1, long_key.as_slice(), b"v1")
    .unwrap();
  dyn_none
    .insert_at_height(2, h1, long_key.as_slice(), b"v2")
    .unwrap();
  dyn_fast
    .insert_at_height(1, h1, long_key.as_slice(), b"v1")
    .unwrap();
  dyn_fast
    .insert_at_height(2, h1, long_key.as_slice(), b"v2")
    .unwrap();

  assert!(dyn_fast.allocated() + 200 <= dyn_none.allocated());
  assert_eq!(dyn_fast.get(1, long_key.as_slice()).unwrap().value(), b"v1");
  assert_eq!(dyn_fast.get(2, long_key.as_slice()).unwrap().value(), b"v2");

  let dyn_before_none = dyn_none.allocated();
  let dyn_before_fast = dyn_fast.allocated();
  dyn_none.insert_at_height(1, h1, prefix_key, b"vp").unwrap();
  dyn_fast.insert_at_height(1, h1, prefix_key, b"vp").unwrap();
  assert_eq!(
    dyn_fast.allocated() - dyn_before_fast,
    dyn_none.allocated() - dyn_before_none
  );
  assert_eq!(dyn_fast.get(1, prefix_key).unwrap().value(), b"vp");
}

#[test]
fn meta_cache_line_layout() {
  use core::mem::{align_of, size_of};

  use crate::{
    generic::{
      multiple_version::{sync::SkipMap as MvccSkipMap, Map as MvccMap},
      unique::{sync::SkipMap as UniqueSkipMap, Map as UniqueMap},
      Ascend, Builder,
    },
    legacy_unsync as unsync, sync,
  };

  assert_eq!(align_of::<sync::VersionedMeta>(), 128);
  assert_eq!(size_of::<sync::VersionedMeta>(), 256);
  assert_eq!(align_of::<sync::Meta>(), 128);
  assert_eq!(size_of::<sync::Meta>(), 256);

  assert_eq!(
    align_of::<sync::VersionedMeta>(),
    align_of::<unsync::VersionedMeta>()
  );
  assert_eq!(
    size_of::<sync::VersionedMeta>(),
    size_of::<unsync::VersionedMeta>()
  );
  assert_eq!(align_of::<sync::Meta>(), align_of::<unsync::Meta>());
  assert_eq!(size_of::<sync::Meta>(), size_of::<unsync::Meta>());

  // Verify 128-byte aligned unified arenas fit cleanly in a 1024-byte capacity.
  let u = Builder::<Ascend>::new()
    .with_capacity(1024)
    .with_unify(true)
    .alloc::<UniqueSkipMap<[u8], [u8]>>()
    .unwrap();
  u.insert(b"k".as_slice(), b"v".as_slice()).unwrap();
  assert_eq!(u.get(b"k".as_slice()).unwrap().raw_value(), b"v");

  let m = Builder::<Ascend>::new()
    .with_capacity(1024)
    .with_unify(true)
    .alloc::<MvccSkipMap<[u8], [u8]>>()
    .unwrap();
  m.insert(1, b"k".as_slice(), b"v".as_slice()).unwrap();
  assert_eq!(m.get(1, b"k".as_slice()).unwrap().raw_value(), b"v");
}

#[test]
#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
#[cfg_attr(miri, ignore)]
fn rejects_legacy_v0_mmap_before_construct() {
  use rarena_allocator::offset::{
    sync::Arena as OffsetSyncArena, Allocator as _, FormatVersion, Freelist as OffsetFreelist,
    Options as OffsetOptions,
  };

  use crate::{
    dynamic::{
      multiple_version::sync::SkipMap as DynamicMvcc, unique::sync::SkipMap as DynamicUnique,
      Builder as DynamicBuilder,
    },
    generic::{
      multiple_version::sync::SkipMap as GenericMvcc, unique::sync::SkipMap as GenericUnique,
      Ascend, Builder as GenericBuilder,
    },
  };

  fn assert_version_rejected<T>(cap: u32, expected: &str, res: std::io::Result<T>) {
    let err = match res {
      Ok(_) => panic!("expected legacy v0 mmap (cap={cap}) to be rejected"),
      Err(err) => err,
    };
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert_eq!(err.to_string(), expected, "legacy v0 mmap (cap={cap})");
  }

  let dir = ::tempfile::tempdir().unwrap();
  for (cap, magic) in [512u32, 4096u32]
    .into_iter()
    .flat_map(|cap| [(cap, 0), (cap, crate::options::CURRENT_VERSION)])
  {
    let path = dir
      .path()
      .join(::std::format!("legacy_v0_{cap}_{magic}.skl"));
    {
      // SAFETY: The test owns the file and closes the arena before reopening it.
      let arena = unsafe {
        OffsetOptions::new()
          .with_format_version(FormatVersion::V0)
          .with_capacity(cap)
          .with_unify(true)
          .with_freelist(OffsetFreelist::None)
          .with_magic_version(magic)
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<OffsetSyncArena, _>(&path)
          .unwrap()
      };
      arena.flush().unwrap();
    }

    // With the current skl version, the allocator must still reject its own old format.
    let expected = if magic == 0 {
      "arena magic version mismatch: expected version 2, found version 0"
    } else {
      "arena format version mismatch: expected version 1, found version 0"
    };
    // SAFETY: No other handle accesses the file. Both preamble checks precede map construction.
    unsafe {
      assert_version_rejected(
        cap,
        expected,
        DynamicBuilder::new().map::<DynamicUnique, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        DynamicBuilder::new()
          .with_read(true)
          .with_write(true)
          .map_mut::<DynamicUnique, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        DynamicBuilder::new().map::<DynamicMvcc, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        DynamicBuilder::new()
          .with_read(true)
          .with_write(true)
          .map_mut::<DynamicMvcc, _>(&path),
      );

      assert_version_rejected(
        cap,
        expected,
        GenericBuilder::<Ascend>::new().map::<GenericUnique<[u8], [u8]>, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        GenericBuilder::<Ascend>::new()
          .with_read(true)
          .with_write(true)
          .map_mut::<GenericUnique<[u8], [u8]>, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        GenericBuilder::<Ascend>::new().map::<GenericMvcc<[u8], [u8]>, _>(&path),
      );
      assert_version_rejected(
        cap,
        expected,
        GenericBuilder::<Ascend>::new()
          .with_read(true)
          .with_write(true)
          .map_mut::<GenericMvcc<[u8], [u8]>, _>(&path),
      );
    }
  }
}

#[test]
#[cfg(all(test, skl_msan_neg))]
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

#[macro_export]
#[doc(hidden)]
macro_rules! __unit_tests {
  ($mod:path |$prefix:literal, $ty:ty, $opts:path| {
    $(
      $(#[cfg($cfg:meta)])?
      $name:ident,
    )*
  }) => {
    $(
      $crate::__unit_test_expand!(
        $(#[cfg($cfg)])?
        $mod |$prefix, $name, $ty, $opts|
      );
    )*
  };
}

#[macro_export]
#[doc(hidden)]
macro_rules! __unit_test_expand {
  (
    $(#[cfg($cfg:meta)])?
    $fn:path |$prefix:literal, $name:ident, $ty:ty, $opts: path|
  ) => {
    paste::paste! {
      #[test]
      $(#[cfg($cfg)])?
      fn [< test_ $name >]() {
        $fn::$name(
          $opts
            .alloc::<$ty>()
            .unwrap(),
        );
      }

      #[test]
      $(#[cfg($cfg)])?
      fn [< test_ $name _unify >]() {
        $fn::$name(
          $opts
            .with_unify(true)
            .alloc::<$ty>()
            .unwrap(),
        );
      }

      #[test]
      $(#[cfg($cfg)])?
      #[cfg(feature = "memmap")]
      #[cfg_attr(miri, ignore)]
      #[allow(clippy::macro_metavars_in_unsafe)]
      fn [< test_ $name _map_mut >]() {
        unsafe {
          let dir = ::tempfile::tempdir().unwrap();
          let p = dir
            .path()
            .join(::std::format!("test_{}_skipmap_{}_map_mut", $prefix, stringify!($name)));
          $fn::$name(
            $opts
              .with_create_new(true)
              .with_read(true)
              .with_write(true)
              .map_mut::<$ty, _>(p)
              .unwrap(),
          );
        }
      }

      #[test]
      $(#[cfg($cfg)])?
      #[cfg(feature = "memmap")]
      fn [< test_ $name _map_anon >] () {
        $fn::$name(
          $opts
            .map_anon::<$ty>()
            .unwrap(),
        );
      }

      #[test]
      $(#[cfg($cfg)])?
      #[cfg(feature = "memmap")]
      fn [< test_ $name _map_anon_unify >]() {
        $fn::$name(
          $opts
            .with_unify(true)
            .map_anon::<$ty>()
            .unwrap(),
        );
      }
    }
  };
}
