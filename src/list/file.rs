//! A list in a file: what the file says of it, how it is opened, and when the disk has all of it.
//!
//! The arena is the file, mapped into memory. An insert writes into the file, and the system takes
//! that to the disk when it wants to. So what is in the file afterwards depends on what has ended:
//!
//! - **The process.** What it wrote is there, of each thread all up to some point. One write puts an
//!   entry into the list, and all its bytes were written before. Three things come after that write,
//!   so they can lag behind: the number of entries, the height of the list, and the way back to the
//!   entry from the one behind it. No reader needs them to be right, and a list that is opened for
//!   writing puts them right.
//! - **The system, or the power.** The pages reach the disk in any order. So there can be a link to an
//!   entry and not the entry, and nobody can tell for certain. Only a list that was
//!   [flushed](List::flush) and then left alone is whole.
//!
//! The mark in the header says whether the list has changed since its last flush. After the end of a
//! process it is right. After a loss of power it need not be: an entry can have reached the disk, and
//! the page of the mark not.

use core::sync::atomic::Ordering::{Acquire, Relaxed, Release};

use rarena_allocator::segment::{AnySegment, Error as ArenaError};

use crate::error::{Error, Mismatch};

use super::{
  memory::{BLOCK, BLOCK_ALIGN},
  node::{key_at, Direction},
  order::Policy,
  Damage, List, Memory, Trailer, Word, MAX_HEIGHT,
};

/// The first bytes of what a list says of itself.
const MAGIC: [u8; 8] = *b"skl list";
/// The number of this format. Version 0.22 of this crate had 0, and 1 was never released.
const NUMBER: u32 = 2;
/// The header has so much of the name of an order.
const NAME: usize = 80;

/// What kind of list this is. A file is opened as the same kind, or not at all.
///
/// Like all numbers of a list, these have their bytes in the order of the machine. A machine with the
/// other order does not come this far, since the arena refuses the file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub(super) struct Format {
  magic: [u8; 8],
  number: u32,
  /// The size of a trailer.
  trailer: u32,
  /// The user's own number for what is in the map.
  magic_version: u16,
  /// Where the codes of the links come from. 1: the bytes of the keys, which ascend. 2: the same,
  /// and they descend. 3: the order makes them.
  codes: u8,
  versions: u8,
  /// The length of the order's name. 0: it has none.
  name_len: u8,
  /// So that every byte of this has a value.
  zeros: [u8; 3],
  /// A sum of the whole name, since there is not always room for all of it.
  name_sum: u64,
  name: [u8; NAME],
}

const _: () = assert!(size_of::<Format>() == 112);

impl Format {
  pub(super) fn new<O: Policy, T: Trailer>(order: &O, versions: bool, magic_version: u16) -> Self {
    let all = order.named().unwrap_or("").as_bytes();
    let mut name = [0; NAME];
    for (to, from) in name.iter_mut().zip(all) {
      *to = *from;
    }
    Self {
      magic: MAGIC,
      number: NUMBER,
      // No value has a larger trailer than this, since it counts as a part of the value.
      trailer: u32::try_from(T::SIZE).unwrap_or(u32::MAX),
      magic_version,
      codes: match O::DIRECTION {
        Some(Direction::Up) => 1,
        Some(Direction::Down) => 2,
        None => 3,
      },
      versions: versions.into(),
      // A name has no more than 255 bytes.
      name_len: u8::try_from(all.len()).unwrap_or(u8::MAX),
      zeros: [0; 3],
      name_sum: sum(all),
      name,
    }
  }

  /// Fails with the first thing in which this is not what it has to be. The user's number comes first:
  /// whoever knows what it stands for can tell why the rest is different.
  fn require(&self, wanted: &Self) -> Result<(), Mismatch> {
    if (self.magic, self.number) != (MAGIC, NUMBER) {
      return Err(Mismatch::Format);
    }
    if self.magic_version != wanted.magic_version {
      return Err(Mismatch::MagicVersion(self.magic_version));
    }
    if self.versions != wanted.versions {
      return Err(Mismatch::Versions);
    }
    if self.trailer != wanted.trailer {
      return Err(Mismatch::Trailer(self.trailer));
    }
    if self != wanted {
      return Err(Mismatch::Order(self.name()));
    }
    Ok(())
  }

  /// The name of the order, or the first letters of a long one.
  fn name(&self) -> Option<std::boxed::Box<str>> {
    let len = NAME.min(self.name_len.into());
    Some(self.name[..len].utf8_chunks().next()?.valid().into())
  }
}

/// A number that two names hardly ever share: the FNV-1a of their bytes.
fn sum(name: &[u8]) -> u64 {
  name.iter().fold(0xcbf2_9ce4_8422_2325, |sum, byte| {
    (sum ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
  })
}

/// The mark of a list that has changed since its last flush, or never had one.
const CHANGED: u32 = 0;
/// The mark of a list that the disk has as it is. Every other number stands for a flush that has
/// begun and not ended.
const FLUSHED: u32 = 1;

/// What was in the file when a map was opened for writing.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Found {
  /// No map yet, so this one is empty. The file is new, or a program ended while it made the map.
  New,
  /// A map that has not changed since it was [flushed](crate::SkipMap::flush).
  Flushed,
  /// A map that has changed since it was [flushed](crate::SkipMap::flush), or never was.
  ///
  /// If a program has ended since and the system has not, the map is whole: it has every entry whose
  /// insert had returned. If the power was gone, nothing is certain.
  Unflushed,
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Takes the list that lies in `arena`. In one for writing, this makes the list if there is none,
  /// and puts right what the end of a process has left undone.
  ///
  /// # Errors
  /// If something else lies there, or if it is clear already that the list is damaged.
  ///
  /// # Safety
  /// - Nobody else writes to this arena, except through handles to the same list.
  /// - If a list lies there, one of the same type has written it, and its bytes are what they were when
  ///   the last process ended. Otherwise nothing may be done with this list before
  ///   [`inspect`](Self::inspect) has found no damage, and then it may be read.
  pub(crate) unsafe fn open_in(
    arena: M::Arena,
    order: O,
    seed: u64,
    magic_version: u16,
  ) -> Result<(Self, Found), Error> {
    let wanted = Format::new::<O, T>(&order, VERSIONS, magic_version);
    let writing = !arena.read_only();
    let (from, end) = (arena.data_offset(), arena.allocated());
    if end == from && writing {
      return match Self::new_with(arena, order, seed, wanted) {
        Ok(list) => Ok((list, Found::New)),
        Err(ArenaError::InsufficientSpace { .. }) => Err(Error::ArenaTooSmall),
        Err(other) => Err(other.into()),
      };
    }

    // `new_in` has asked for the block before anything else, so it begins at the first place that it
    // can have.
    let start = from.next_multiple_of(BLOCK_ALIGN);
    let aligned = arena.raw_ptr().addr().is_multiple_of(BLOCK_ALIGN);
    if !aligned || end < start + BLOCK {
      return Err(Mismatch::Format.into());
    }
    let list = Self::over(arena, start as u32, order, seed);
    let header = list.header();
    let found = header.format;
    let height = header.height.load(Acquire);
    // The arena has given the block away, and then the process ended. So far it has nothing but zeros
    // and some of what every new list has.
    let begun = found.magic == MAGIC || found.magic == [0; 8];
    if height == 0 && end == start + BLOCK && begun && writing {
      list.begin(wanted);
      return Ok((list, Found::New));
    }

    found.require(&wanted)?;
    let flushed = list.is_flushed();
    if writing && !flushed {
      list.repair()?;
    } else if !(1..=MAX_HEIGHT as u32).contains(&height) {
      // A search begins at this height, and the head has no more links than `MAX_HEIGHT`.
      return Err(Damage::header(list.tallest(), list.len()).into());
    }
    let found = if flushed {
      Found::Flushed
    } else {
      Found::Unflushed
    };
    Ok((list, found))
  }

  /// Puts right what the end of a process can leave undone: the ways back, the number of entries, and
  /// the height. It goes once along the lowest level.
  ///
  /// It writes only where something is wrong, so the disk need not take all other pages once more.
  fn repair(&self) -> Result<(), Damage> {
    let tail = self.tail();
    // There is no room for more, even if none of them has a key. If there were more, the links would
    // lead round and round.
    let most = self.arena.capacity() / key_at(VERSIONS);
    let (mut prev, mut len) = (self.head(), 0);
    while prev != tail {
      // SAFETY: The head has this level, and `checked` has looked at every other node.
      let node = unsafe { self.next(prev, 0) }.to();
      if node != tail {
        self.checked(0, node)?;
        len += 1;
        if len > most {
          let (level, node) = (0, node.0);
          return Err(Damage::Order { level, node });
        }
      }
      // SAFETY: As above, and the tail has a way back too.
      let back = unsafe { self.back(node) };
      if back.load(Relaxed) != prev.0 {
        back.store(prev.0, Relaxed);
      }
      prev = node;
    }
    let header = self.header();
    header.counts.len.store(len as u32, Relaxed);
    header.height.store(self.tallest() as u32, Relaxed);
    // There can be the number of a flush that has ended with its process.
    header.mark.store(CHANGED, Relaxed);
    Ok(())
  }

  /// Returns how many levels have an entry, and 1 if none has.
  pub(super) fn tallest(&self) -> usize {
    (1..MAX_HEIGHT)
      .rev()
      // SAFETY: The head has every level.
      .find(|&level| unsafe { self.next(self.head(), level) }.to() != self.tail())
      .map_or(1, |level| level + 1)
  }
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Takes the mark of the last flush away. Whoever changes the list calls this first.
  ///
  /// Mostly there is no mark, so this only reads a number, and the search has just read its cache
  /// line.
  ///
  /// **A gap stays.** A thread can look here, then wait as long as a whole flush takes, and only then
  /// change the list. The mark of that flush stays, and it is wrong. To close the gap, every insert
  /// would have to say when it begins and when it ends, in a word that all threads write to. So the
  /// documentation asks that nobody writes while a list is flushed.
  #[inline(always)]
  pub(super) fn touch(&self) {
    #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
    {
      let mark = &self.header().mark;
      // `Relaxed`, because each change that follows is a `Release` write, which stays behind this
      // one. So if a process ends in between, the file has the change only if it has this too.
      if mark.load(Relaxed) != CHANGED {
        mark.store(CHANGED, Relaxed);
      }
    }
  }

  /// Returns whether the list is as its last flush has left it.
  pub(crate) fn is_flushed(&self) -> bool {
    self.header().mark.load(Relaxed) == FLUSHED
  }

  /// Returns when the disk has the whole list, and marks it as flushed, unless somebody has written to
  /// it meanwhile. Does nothing for a list that no file has, or that was opened for reading.
  #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
  pub(crate) fn flush(&self) -> std::io::Result<()> {
    use core::sync::atomic::AtomicU32;

    // Each flush has a number of its own. If two had the same one, the first could take that of the
    // second for its own, and mark what was written after it had begun.
    static NEXT: AtomicU32 = AtomicU32::new(0);

    if !self.arena.is_ondisk() || self.arena.read_only() {
      return Ok(());
    }
    let mark = &self.header().mark;
    let number = 1 << 31 | NEXT.fetch_add(1, Relaxed);
    mark.store(number, Relaxed);
    // The system writes the pages in any order. So the mark goes to the disk when everything else is
    // there.
    //
    // The arena's own `flush` is not enough: after it, a drive can still have the bytes in a memory
    // that needs power, as on macOS. `close` waits for the disk, and it wants a handle to let go of.
    self.arena.clone().close()?;
    #[cfg(test)]
    super::tests::meanwhile(super::tests::Moment::Written);
    if mark.exchange(number, FLUSHED, Relaxed, Relaxed).is_err() {
      return Ok(());
    }
    let marked = self.arena.clone().close();
    if marked.is_err() {
      let _ = mark.exchange(FLUSHED, CHANGED, Relaxed, Relaxed);
    }
    marked
  }

  /// Returns one of the two words of the user.
  ///
  /// # Panics
  /// If there is no word with this index.
  pub(crate) fn user_word(&self, index: usize) -> u64 {
    // `Acquire` and, below, `Release`: who reads the number also sees what was done before it was set.
    self.header().counts.user.0[index].load(Acquire)
  }

  /// Sets one of the two words of the user. Fails if the list was opened for reading.
  ///
  /// # Panics
  /// If there is no word with this index.
  pub(crate) fn set_user_word(&self, index: usize, value: u64) -> Result<(), Error> {
    let word = &self.header().counts.user.0[index];
    if self.arena.read_only() {
      return Err(Error::read_only());
    }
    self.touch();
    word.store(value, Release);
    Ok(())
  }
}
