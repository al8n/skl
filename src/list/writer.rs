//! Many inserts by one thread: memory of its own, and the place of the last insert.

use core::num::NonZeroU32;

use rarena_allocator::segment::{
  AnySegment, Error as ArenaError, SubBump, SubBumpOwned, VacantBuffer,
};

use crate::error::Error;

use super::{
  finger::{Finger, Resting},
  node::LINK,
  order::Policy,
  write::{Existing, Put, PutError, Source},
  List, Memory, Space, Trailer,
};

/// A way for entries into a list: where they get their memory, how high they are, and where the
/// search for their place begins.
///
/// The list itself is one: each entry takes its bytes from the arena, and each search begins at the
/// head. A [`Writer`] has another one. Both link an entry in the same way, and that is where threads
/// meet. So any number of writers can be at work at the same time, and the list itself too.
pub(crate) trait Way<'a, O: 'a, M: Memory + 'a, const VERSIONS: bool, T: Trailer + 'a> {
  fn list(&self) -> &'a List<O, M, VERSIONS, T>;

  /// The height of the next entry that comes in this way.
  fn height(&self) -> usize;

  /// Gives the entry with this key and version a value, or takes it away if the payload has none.
  ///
  /// # Panics
  /// If `height` is not from 1 to [`MAX_HEIGHT`](super::MAX_HEIGHT).
  fn put<K: Source, V: Source>(
    &mut self,
    height: usize,
    version: u64,
    key: K,
    payload: (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'a, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>>;
}

impl<'a, O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> Way<'a, O, M, VERSIONS, T>
  for &'a List<O, M, VERSIONS, T>
{
  #[inline(always)]
  fn list(&self) -> &'a List<O, M, VERSIONS, T> {
    self
  }

  #[inline(always)]
  fn height(&self) -> usize {
    List::height(self)
  }

  #[inline(always)]
  fn put<K: Source, V: Source>(
    &mut self,
    height: usize,
    version: u64,
    key: K,
    payload: (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'a, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    let list = *self;
    list.put(height, version, key, payload, existing)
  }
}

/// A list, a part of its arena, and the place of the last insert.
///
/// The three belong together: only the functions below make one. So nobody can give a writer the
/// memory of another arena, or the place in another list.
pub(crate) struct Writer<L, S> {
  list: L,
  space: S,
  finger: Finger,
}

/// A writer that borrows its list.
pub(crate) type Borrowed<'a, O, M, const VERSIONS: bool, T> =
  Writer<&'a List<O, M, VERSIONS, T>, SubBump<'a, <M as Memory>::Arena>>;

/// A writer with a handle of its own to the list, for a thread that outlives the borrow.
pub(crate) type Owned<O, M, const VERSIONS: bool, T> =
  Writer<List<O, M, VERSIONS, T>, SubBumpOwned<<M as Memory>::Arena>>;

/// How much memory a writer takes at a time, if nobody says anything else.
///
/// The larger, the more seldom writers meet at the end of the arena, and the more each of them can
/// have left over when the arena is full. So a small arena gets smaller ones.
fn usual_chunk(arena: &impl AnySegment) -> NonZeroU32 {
  chunk_size((arena.capacity() / 16).min(65_536) as u32)
}

/// A chunk of no bytes is one of a single byte: every entry is larger and comes from the arena.
fn chunk_size(bytes: u32) -> NonZeroU32 {
  NonZeroU32::new(bytes).unwrap_or(NonZeroU32::MIN)
}

const WRITABLE: &str = "a map that was opened for reading has no writer";

impl<'a, O, M: Memory, const VERSIONS: bool, T: Trailer> Borrowed<'a, O, M, VERSIONS, T> {
  /// Makes a writer. It takes no memory before its first entry.
  ///
  /// # Panics
  /// If the list was opened for reading.
  pub(crate) fn new(list: &'a List<O, M, VERSIONS, T>) -> Self {
    let space = list.arena().sub_bump(usual_chunk(list.arena()));
    Self {
      list,
      space: space.expect(WRITABLE),
      finger: Finger::new(),
    }
  }

  /// Takes so many bytes at a time from now on.
  pub(crate) fn with_chunks(self, bytes: u32) -> Self {
    let space = self.list.arena().sub_bump(chunk_size(bytes));
    Self {
      space: space.expect(WRITABLE),
      ..self
    }
  }

  /// Makes a writer that has `size` bytes already, in one piece. Fails if the arena does not have
  /// them at its end, and then nothing has changed.
  ///
  /// The bytes are enough for any entries and values, one after the other, whose sizes are no more
  /// than `size` when each of them is rounded up to a whole link. An entry begins at a multiple of
  /// eight, and a value anywhere. So none of them begins later than the sum of those before it.
  pub(crate) fn with_room(list: &'a List<O, M, VERSIONS, T>, size: u64) -> Result<Self, Error> {
    const ALIGN: u64 = LINK as u64;
    if list.arena().read_only() {
      return Err(Error::read_only());
    }
    let writer = Self::new(list);
    if size == 0 {
      return Ok(writer);
    }
    let arena = list.arena();
    // The arena can end in the middle of a link. Then the piece begins behind that one.
    let most = size.saturating_add(ALIGN - 1);
    let full = || {
      Error::full(
        usize::try_from(most).unwrap_or(usize::MAX),
        arena.remaining(),
      )
    };
    // Asked before anything is taken. An arena that has too little at its end looks among the bytes
    // that were given back before, and for that it cuts pieces in two and joins others.
    let end = (arena.allocated() as u64).next_multiple_of(ALIGN);
    if end.saturating_add(size) > arena.capacity() as u64 {
      return Err(full());
    }
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Room);

    // A chunk can begin anywhere.
    let bytes = u32::try_from(most).map_err(|_| full())?;
    let mut writer = writer.with_chunks(bytes);
    // A writer fills its chunk when it first needs memory. What it gives back at once stays in the
    // chunk.
    match writer.space.reserve(size as u32, LINK as u32) {
      Ok(_) => {}
      Err(ArenaError::InsufficientSpace { .. }) => return Err(full()),
      Err(other) => return Err(other.into()),
    }
    // If others have taken the end of the arena just now, these can be bytes that were given back
    // before. They are no chunk, so the entries would have to ask the arena again.
    if (writer.space.remaining() as u64) < size {
      return Err(full());
    }
    Ok(writer)
  }

  /// Returns the list with this writer's memory and its last place.
  #[inline(always)]
  pub(crate) fn way(
    &mut self,
  ) -> Via<'a, '_, O, M, VERSIONS, T, SubBump<'a, <M as Memory>::Arena>> {
    Via {
      list: self.list,
      space: &mut self.space,
      finger: &mut self.finger,
    }
  }
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> Owned<O, M, VERSIONS, T> {
  /// Makes a writer. It takes no memory before its first entry.
  ///
  /// # Panics
  /// If the list was opened for reading.
  pub(crate) fn new(list: List<O, M, VERSIONS, T>) -> Self {
    let space = list.arena().sub_bump_owned(usual_chunk(list.arena()));
    Self {
      space: space.expect(WRITABLE),
      list,
      finger: Finger::new(),
    }
  }

  /// Takes so many bytes at a time from now on.
  pub(crate) fn with_chunks(self, bytes: u32) -> Self {
    let space = self.list.arena().sub_bump_owned(chunk_size(bytes));
    Self {
      space: space.expect(WRITABLE),
      ..self
    }
  }

  /// Returns the list with this writer's memory and its last place.
  #[inline(always)]
  pub(crate) fn way(
    &mut self,
  ) -> Via<'_, '_, O, M, VERSIONS, T, SubBumpOwned<<M as Memory>::Arena>> {
    Via {
      list: &self.list,
      space: &mut self.space,
      finger: &mut self.finger,
    }
  }
}

impl<L, S> Writer<L, S> {
  /// Returns `size` bytes of the writer's memory for something that does not stay.
  pub(crate) fn scratch<A: AnySegment>(
    &mut self,
    size: usize,
  ) -> Result<VacantBuffer<'_, A>, ArenaError>
  where
    S: Space<A>,
  {
    // No arena has more bytes than a `u32` can count, so it refuses this size as it does the real one.
    let size = u32::try_from(size).unwrap_or(u32::MAX);
    self.space.reserve(size, 1)
  }
}

/// The way through a [`Writer`].
pub(crate) struct Via<'a, 'w, O, M: Memory, const VERSIONS: bool, T: Trailer, S> {
  list: &'a List<O, M, VERSIONS, T>,
  space: &'w mut S,
  finger: &'w mut Finger,
}

/// Inserts as [`List::insert_from`] does, from a finger.
///
/// This stays a call of its own. If the compiler put it into the same function as the insert that
/// begins at the head, the two would share its registers, and the search is a loop that needs nearly
/// all of them. `cold` says for which of the two they are: keys in no order get nothing from a finger,
/// so they must not pay for it either. It does not make this one slower.
///
/// # Safety
/// As for [`List::insert_from`].
#[cold]
#[inline(never)]
#[allow(
  clippy::too_many_arguments,
  reason = "each of them goes in a register of its own, and one for all would lie in memory"
)]
unsafe fn insert_near<'a, O, M, const VERSIONS: bool, T, S, K, V>(
  list: &'a List<O, M, VERSIONS, T>,
  finger: &mut Finger,
  space: &mut S,
  height: usize,
  version: u64,
  key: K,
  payload: (T, Option<V>),
  existing: Existing,
) -> Result<Put<'a, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>>
where
  O: Policy,
  M: Memory,
  T: Trailer,
  S: Space<M::Arena>,
  K: Source,
  V: Source,
{
  list.insert_from(finger, space, height, version, key, payload, existing)
}

impl<'a, O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, S: Space<M::Arena>>
  Way<'a, O, M, VERSIONS, T> for Via<'a, '_, O, M, VERSIONS, T, S>
{
  #[inline(always)]
  fn list(&self) -> &'a List<O, M, VERSIONS, T> {
    self.list
  }

  #[inline(always)]
  fn height(&self) -> usize {
    self.list.height_in(&*self.space)
  }

  #[inline(always)]
  fn put<K: Source, V: Source>(
    &mut self,
    height: usize,
    version: u64,
    key: K,
    payload: (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'a, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    let (list, space, finger) = (self.list, &mut *self.space, &mut *self.finger);
    // SAFETY: A `Writer` has made this of its own parts: its space is a part of the arena of its
    // list, and its finger has been in no other one.
    unsafe {
      if finger.rests() {
        let begin = Resting(finger);
        return list.insert_from(begin, space, height, version, key, payload, existing);
      }
      let put = insert_near(list, finger, space, height, version, key, payload, existing)?;
      Ok(put)
    }
  }
}
