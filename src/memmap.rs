//! Opening a file-backed map.

use core::mem;
use std::{io, path::Path};

use rarena_allocator::offset::{Allocator, Options as ArenaOptions, RecoveryMode};

use crate::{
  allocator::Sealed,
  error::invalid_data,
  traits::{checked_header, Constructable, List},
  Arena, Options,
};

type Storage<T> = <<T as List>::Constructable as Constructable>::Allocator;
type Backend<T> = <Storage<T> as Sealed>::Allocator;
type Comparator<T> = <<T as List>::Constructable as Constructable>::Comparator;

fn config<T: Arena>(options: Options) -> ArenaOptions {
  let node = mem::align_of::<<Storage<T> as Sealed>::Node>();
  let meta = mem::align_of::<<Storage<T> as Sealed>::Meta>();
  options
    .to_arena_options()
    .with_maximum_alignment(node.max(meta))
    .with_unify(true)
}

fn read_only(options: ArenaOptions) -> ArenaOptions {
  options
    .with_read(true)
    .with_create(false)
    .with_create_new(false)
    .with_truncate(false)
    .with_append(false)
    .with_write(false)
}

/// # Safety
/// The file must contain a trusted map of the requested type and stay unchanged while mapped.
pub(crate) unsafe fn open<T: Arena>(
  options: Options,
  path: &Path,
  cmp: Comparator<T>,
) -> io::Result<T> {
  // SAFETY: The caller guarantees a stable file and the types of its contents.
  let arena = unsafe { read_only(config::<T>(options)).map::<Backend<T>, _>(path) }?;
  T::construct(arena, options, true, cmp).map_err(invalid_data)
}

/// # Safety
/// As for `open` on an existing map. The caller must have exclusive access and keep the path
/// bound to the same file throughout both opens.
pub(crate) unsafe fn open_mut<T: Arena>(
  options: Options,
  path: &Path,
  cmp: Comparator<T>,
) -> io::Result<T> {
  if !options.write() {
    return Err(io::Error::new(
      io::ErrorKind::InvalidInput,
      "a mutable map requires write access",
    ));
  }
  let mut config = config::<T>(options);
  if !options.create_new() && !options.truncate() {
    // A writable open can extend the file and rebuild or discard the free list. Check the
    // existing map first. A read-only arena can ignore a damaged free list without changing it.
    let probe = read_only(config).with_lock_meta(false).with_populate(false);
    // SAFETY: The caller keeps both the path and the file stable until the writable open.
    match unsafe { probe.map::<Backend<T>, _>(path) } {
      Ok(arena) => {
        if !options.create() || arena.allocated() != arena.data_offset() {
          checked_header(&Storage::<T>::new(arena, options)).map_err(invalid_data)?;
        }
      }
      Err(err)
        if options.create()
          && options.capacity() > 0
          && matches!(
            err.kind(),
            io::ErrorKind::NotFound | io::ErrorKind::InvalidInput | io::ErrorKind::InvalidData
          ) =>
      {
        // Only the allocator decides whether the file is missing or blank. For a nonblank
        // image it repeats the same arena checks before extending the file, without recovery.
        config = config.with_recovery_mode(RecoveryMode::Strict);
      }
      Err(err) => return Err(err),
    }
  }

  // SAFETY: The probe is gone. The caller has exclusive access to this file and its free list.
  let arena = unsafe { config.map_mut::<Backend<T>, _>(path) }?;
  // Creation can have stopped after the arena header reached disk, before any map was allocated.
  let creates = options.create_new() || options.truncate() || options.create();
  let reopen = !creates || arena.allocated() != arena.data_offset();
  T::construct(arena, options, reopen, cmp).map_err(invalid_data)
}
