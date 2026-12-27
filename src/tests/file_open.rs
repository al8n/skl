//! The effects of opening a map, including one that is refused.

use std::{fs, io::ErrorKind, path::Path};

use rarena_allocator::offset::{
  sync::Arena as RawArena, Allocator as _, FormatVersion, Options as RawOptions,
};

use crate::{
  dynamic::{self, unique::Map as _},
  generic::{self, unique::Map as _},
  options::{Freelist, RecoveryMode},
  Arena as _, Header, Height, Options,
};

type Generic = generic::unique::sync::SkipMap<[u8], [u8]>;
type Dynamic = dynamic::unique::sync::SkipMap;
type Builder = generic::Builder<generic::Ascend>;

const CAPACITY: u32 = 16 * 1024;
const KEY: &[u8] = b"key";
const VALUE: &[u8] = b"value";

fn writable() -> Options {
  Options::new()
    .with_read(true)
    .with_write(true)
    .with_capacity(CAPACITY)
}

/// Leaves a real free span in front of a live entry, so discarding the list changes the file.
fn populated(path: &Path) -> (Options, Header) {
  let options = writable()
    .with_freelist(Freelist::Optimistic)
    .with_magic_version(42);
  // SAFETY: The test has exclusive access to this new file.
  let map = unsafe {
    Builder::from(options)
      .with_create_new(true)
      .map_mut::<Generic, _>(path)
      .unwrap()
  };
  let span = map.allocator().alloc_uninit(512).unwrap();
  map.insert(KEY, VALUE).unwrap();
  drop(span);
  assert!(map.offset_stats().freelist_bytes() > 0);
  map.flush().unwrap();
  (options, *map.header().unwrap())
}

fn refused(path: &Path, options: Options, kind: ErrorKind) {
  let before = fs::read(path).unwrap();
  // SAFETY: Both maps use the byte order and byte types of the fixture. Each handle is dropped
  // before the test reads the file or attempts another open.
  let error = unsafe { Builder::from(options).map_mut::<Generic, _>(path) }.err();
  assert!(
    fs::read(path).unwrap() == before,
    "generic open changed the file"
  );
  assert_eq!(error.expect("generic open accepted").kind(), kind);

  // SAFETY: The same file and access conditions hold for the dynamic builder.
  let error = unsafe {
    dynamic::Builder::new()
      .with_options(options)
      .map_mut::<Dynamic, _>(path)
  }
  .err();
  assert!(
    fs::read(path).unwrap() == before,
    "dynamic open changed the file"
  );
  assert_eq!(error.expect("dynamic open accepted").kind(), kind);
}

#[test]
fn rejects_previous_format() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("previous");
  let (options, _) = populated(&path);
  let mut bytes = fs::read(&path).unwrap();
  // Bytes 4..6 hold skl's version, 6..8 the allocator's. The rest is a valid, populated map.
  let written = u16::from_le_bytes(bytes[4..6].try_into().unwrap());
  assert_eq!(&bytes[6..8], &1u16.to_le_bytes());
  bytes[4..6].copy_from_slice(&1u16.to_le_bytes());
  fs::write(&path, &bytes).unwrap();

  // SAFETY: Only the version changed, while unmapped. The test owns this file throughout.
  let error = unsafe { Builder::from(options).map::<Generic, _>(&path) }
    .err()
    .expect("previous version accepted");
  assert_eq!(error.kind(), ErrorKind::InvalidData);
  assert!(error
    .to_string()
    .contains("expected version 2, found version 1"));
  assert_eq!(written, 2);
  // SAFETY: The dynamic builder uses the same byte types and order, with no other users.
  let error = unsafe {
    dynamic::Builder::new()
      .with_options(options)
      .map::<Dynamic, _>(&path)
  }
  .err()
  .expect("previous version accepted");
  assert_eq!(error.kind(), ErrorKind::InvalidData);
  refused(
    &path,
    options
      .with_create(true)
      .with_recovery_mode(RecoveryMode::DiscardFreelist),
    ErrorKind::InvalidData,
  );
}

#[test]
fn creates_on_a_blank_file() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("blank");
  let create = writable().with_create(true);
  for dynamic in [false, true] {
    for size in [0, CAPACITY as usize] {
      fs::write(&path, vec![0; size]).unwrap();
      // SAFETY: The test owns the blank file, and drops each map before opening another.
      unsafe {
        if dynamic {
          let map = dynamic::Builder::new()
            .with_options(create)
            .map_mut::<Dynamic, _>(&path)
            .unwrap();
          map.insert(KEY, VALUE).unwrap();
          map.flush().unwrap();
        } else {
          let map = Builder::from(create).map_mut::<Generic, _>(&path).unwrap();
          map.insert(KEY, VALUE).unwrap();
          map.flush().unwrap();
        }
        let map = Builder::from(create).map_mut::<Generic, _>(&path).unwrap();
        assert_eq!(map.get(KEY).unwrap().raw_value(), VALUE);
      }
    }
  }

  // An interrupted creation can also leave a current arena header and no map.
  // SAFETY: The test owns the file and closes the bare arena before opening the map.
  let bare = unsafe {
    RawOptions::new()
      .with_format_version(FormatVersion::V1)
      .with_magic_version(2)
      .with_freelist(Freelist::None)
      .with_capacity(CAPACITY)
      .with_truncate(true)
      .with_read(true)
      .with_write(true)
      .map_mut::<RawArena, _>(&path)
      .unwrap()
  };
  assert_eq!(bare.allocated(), bare.data_offset());
  bare.flush().unwrap();
  drop(bare);
  refused(&path, writable(), ErrorKind::InvalidData);
  // SAFETY: There are no live objects in the exclusively owned arena.
  let map = unsafe { Builder::from(create).map_mut::<Generic, _>(&path) }.unwrap();
  assert!(map.is_empty());
}

#[test]
fn requires_write_access() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("protected");
  let (options, _) = populated(&path);
  let options = options.with_recovery_mode(RecoveryMode::DiscardFreelist);
  for options in [
    options,
    options.with_append(true),
    options.with_truncate(true),
  ] {
    let denied = options.with_write(false);
    refused(&path, denied, ErrorKind::InvalidInput);
    assert!(!denied.to_arena_options().write());
  }
  let missing = dir.path().join("missing");
  // SAFETY: The path belongs to this test, and no file is mapped there.
  let result = unsafe {
    Builder::from(options)
      .with_create(true)
      .with_write(false)
      .map_mut::<Generic, _>(&missing)
  };
  assert_eq!(result.err().unwrap().kind(), ErrorKind::InvalidInput);
  assert!(!missing.exists());
}

#[test]
fn validates_before_recovery() {
  let dir = tempfile::tempdir().unwrap();
  let path = dir.path().join("recovery");
  let (options, header) = populated(&path);
  let healthy = fs::read(&path).unwrap();
  let discard = options.with_recovery_mode(RecoveryMode::DiscardFreelist);
  refused(
    &path,
    discard.with_magic_version(43),
    ErrorKind::InvalidData,
  );
  refused(
    &path,
    discard
      .with_max_height(Height::MIN)
      .with_capacity(2 * CAPACITY),
    ErrorKind::InvalidData,
  );

  // The unique map has its height and flags at offsets 2 and 3 within its metadata.
  for (field, bad) in [(2, 0), (3, 1)] {
    let mut bytes = healthy.clone();
    bytes[header.meta_offset() as usize + field] = bad;
    fs::write(&path, bytes).unwrap();
    refused(&path, discard.with_create(true), ErrorKind::InvalidData);
  }

  // The v1 arena header starts at 8 and its free-list dirty bit is in state_flags at 24.
  let mut dirty = healthy;
  dirty[32..36].copy_from_slice(&1u32.to_ne_bytes());
  fs::write(&path, dirty).unwrap();
  let repair = options.with_recovery_mode(RecoveryMode::DiscardCorruptFreelist);
  refused(&path, repair.with_magic_version(43), ErrorKind::InvalidData);
  // SAFETY: Only the free-list dirty flag changed while the map was closed. This test owns
  // the file, and the requested recovery mode ignores the dirty list.
  let map = unsafe { Builder::from(repair).map_mut::<Generic, _>(&path) }.unwrap();
  assert_eq!(map.offset_stats().freelist_bytes(), 0);
  assert_eq!(map.get(KEY).unwrap().raw_value(), VALUE);
}
