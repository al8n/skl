//! New entries, new values, and removals.

use core::{
  convert::Infallible,
  mem::MaybeUninit,
  slice,
  sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release},
};

use keyway::{fill, Invalid, Out};
use rarena_allocator::segment::{AnySegment, VacantBuffer};

use crate::error::Error;

use super::{
  finger::{Begin, Places},
  node::{key_at, Link, Node, Shape, Value, BACK, LINK, SHAPE, VALUE, VERSION},
  order::{Key, Policy, Probe},
  search::{Place, Stand},
  Entry, List, Memory, Space, Trailer, Word, MAX_HEIGHT, MAX_KEY,
};

/// The bytes of a key or of a value, on their way into the arena.
pub(crate) trait Source {
  type Error;

  /// Returns how many bytes there are, or how many there can be if only writing them tells.
  fn size(&self) -> usize;

  /// Returns the bytes if they are somewhere already. Then a key is looked for before its entry gets
  /// any memory.
  #[inline(always)]
  fn bytes(&self) -> Option<&[u8]> {
    None
  }

  /// Writes the bytes to `to` and returns how many there are, no more than [`size`](Self::size).
  ///
  /// # Safety
  /// `size` bytes at `to` can be written, and nobody else uses them.
  unsafe fn write(self, to: *mut u8) -> Result<usize, Self::Error>;
}

impl Source for &[u8] {
  type Error = Infallible;

  #[inline(always)]
  fn size(&self) -> usize {
    self.len()
  }

  #[inline(always)]
  fn bytes(&self) -> Option<&[u8]> {
    Some(*self)
  }

  #[inline(always)]
  unsafe fn write(self, to: *mut u8) -> Result<usize, Infallible> {
    to.copy_from_nonoverlapping(self.as_ptr(), self.len());
    Ok(self.len())
  }
}

/// Bytes that a function writes. It gets `size` zeros and returns how many of them it has used.
pub(crate) struct Fill<F> {
  pub(crate) size: usize,
  pub(crate) fill: F,
}

impl<F, E> Source for Fill<F>
where
  F: FnOnce(&mut [u8]) -> Result<usize, E>,
{
  type Error = E;

  #[inline(always)]
  fn size(&self) -> usize {
    self.size
  }

  #[inline]
  unsafe fn write(self, to: *mut u8) -> Result<usize, E> {
    // The function can read what it gets, so it has to be something.
    to.write_bytes(0, self.size);
    let len = (self.fill)(slice::from_raw_parts_mut(to, self.size))?;
    assert!(len <= self.size, "more bytes than there is room for");
    Ok(len)
  }
}

/// Bytes that a function writes where they stay.
pub(crate) struct Write<F> {
  /// No more than so many.
  pub(crate) size: usize,
  pub(crate) write: F,
}

impl<F: FnOnce(Out<'_>) -> Result<(), Invalid>> Source for Write<F> {
  type Error = Invalid;

  #[inline(always)]
  fn size(&self) -> usize {
    self.size
  }

  #[inline]
  unsafe fn write(self, to: *mut u8) -> Result<usize, Invalid> {
    // The caller has `size` bytes here for nobody else. Nothing stands there yet, so `MaybeUninit`.
    let room = slice::from_raw_parts_mut(to.cast::<MaybeUninit<u8>>(), self.size);
    fill(room, self.write).map(|written| written.len())
  }
}

/// Bytes that are somewhere already, or that a function writes.
pub(crate) enum Known<'a, F> {
  Bytes(&'a [u8]),
  Write(Write<F>),
}

impl<F: FnOnce(Out<'_>) -> Result<(), Invalid>> Source for Known<'_, F> {
  type Error = Invalid;

  #[inline(always)]
  fn size(&self) -> usize {
    match self {
      Self::Bytes(bytes) => bytes.len(),
      Self::Write(write) => write.size,
    }
  }

  #[inline(always)]
  fn bytes(&self) -> Option<&[u8]> {
    match self {
      Self::Bytes(bytes) => Some(bytes),
      Self::Write(_) => None,
    }
  }

  #[inline(always)]
  unsafe fn write(self, to: *mut u8) -> Result<usize, Invalid> {
    match self {
      Self::Bytes(bytes) => bytes.write(to).map_err(|never| match never {}),
      Self::Write(write) => write.write(to),
    }
  }
}

/// What an insert does if the list has an entry with the key and the version already.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Existing {
  /// Leaves it its value. A removed entry has none, so it gets the new one.
  Keep,
  /// Gives it the new value.
  Replace,
}

/// Why an insert failed: the key source, the value source, or the list itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PutError<K, V, L> {
  Key(K),
  Value(V),
  List(L),
}

/// What an insert did.
pub(crate) enum Put<'a, O, M: Memory, const VERSIONS: bool, T: Trailer = ()> {
  /// There was no such entry. This is the new one.
  New(Entry<'a, O, M, VERSIONS, T>),
  /// There was one. It had this value, and it has the new one now.
  Replaced(Entry<'a, O, M, VERSIONS, T>),
  /// There is one, and it has this value. Nothing was changed. If the clock has decided that, this is
  /// what it said.
  Kept(Entry<'a, O, M, VERSIONS, T>, Option<T::Now>),
}

/// The bytes covered by one value word.
struct Payload<T, V> {
  trailer: T,
  value: Option<V>,
}

impl<T: Trailer, V: Source> Payload<T, V> {
  #[inline(always)]
  fn size(&self) -> usize {
    // Even a saturated sum exceeds the largest live length and is rejected before allocation.
    T::SIZE.saturating_add(self.value.as_ref().map_or(0, V::size))
  }

  /// # Safety
  /// The reservation at `offset` has at least `self.size()` private bytes, and that size fits in a
  /// live value word.
  #[inline(always)]
  unsafe fn write(self, base: *mut u8, offset: usize) -> Result<Value, V::Error> {
    let to = base.add(offset);
    // A safe encoder may read the whole slice or leave bytes untouched.
    to.write_bytes(0, T::SIZE);
    self.trailer.encode(slice::from_raw_parts_mut(to, T::SIZE));
    match self.value {
      Some(value) => {
        let len = value.write(to.add(T::SIZE))?;
        Ok(Value::new(offset as u32, (T::SIZE + len) as u32))
      }
      None if T::SIZE == 0 => Ok(Value::REMOVED),
      None => Ok(Value::removed(offset as u32)),
    }
  }
}

impl<O: Policy, M: Memory, const VERSIONS: bool> List<O, M, VERSIONS> {
  /// Inserts a value or removes it without a trailer.
  ///
  /// # Safety
  /// `space` is the arena of this list or a part of it.
  #[inline(always)]
  pub(crate) unsafe fn insert<K: Source, V: Source>(
    &self,
    space: &mut impl Space<M::Arena>,
    height: usize,
    version: u64,
    key: K,
    value: Option<V>,
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS>, PutError<K::Error, V::Error, Error>> {
    self.insert_with_trailer(space, height, version, key, ((), value), existing)
  }
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Gives the entry with this key and version a value, or takes it away if `value` is `None`,
  /// using the arena of this list.
  ///
  /// # Panics
  /// If `height` is not from 1 to [`MAX_HEIGHT`].
  #[inline]
  pub(crate) fn put<K: Source, V: Source>(
    &self,
    height: usize,
    version: u64,
    key: K,
    (trailer, value): (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    // SAFETY: This is the arena of the list.
    unsafe {
      self.insert_with_trailer(
        &mut self.arena(),
        height,
        version,
        key,
        (trailer, value),
        existing,
      )
    }
  }

  /// Gives the entry with this key and version a value, or takes it away if `value` is `None`. If
  /// there is no such entry, there is one afterwards, a removed one in the second case.
  ///
  /// If this fails or panics, the list is what it was. Only a panic of the order while it links a new
  /// entry can leave that one lower than `height`.
  ///
  /// # Panics
  /// If `height` is not from 1 to [`MAX_HEIGHT`].
  ///
  /// # Safety
  /// `space` is the arena of this list or a part of it.
  #[inline(always)]
  pub(crate) unsafe fn insert_with_trailer<K: Source, V: Source>(
    &self,
    space: &mut impl Space<M::Arena>,
    height: usize,
    version: u64,
    key: K,
    payload: (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    self.insert_from((), space, height, version, key, payload, existing)
  }

  /// Does the same, and begins to look for the place where `begin` says.
  ///
  /// # Panics
  /// If `height` is not from 1 to [`MAX_HEIGHT`].
  ///
  /// # Safety
  /// - `space` is the arena of this list or a part of it.
  /// - If `begin` is a finger, it is used with this list only.
  #[inline]
  #[allow(
    clippy::too_many_arguments,
    reason = "two of them say how, the others are the insert"
  )]
  pub(super) unsafe fn insert_from<B: Begin, K: Source, V: Source>(
    &self,
    mut begin: B,
    space: &mut impl Space<M::Arena>,
    height: usize,
    version: u64,
    key: K,
    (trailer, value): (T, Option<V>),
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS, T>, PutError<K::Error, V::Error, Error>> {
    let payload = Payload { trailer, value };
    assert!((1..=MAX_HEIGHT).contains(&height), "no such height");
    let stand = Stand::At(version);
    let mut places: Places = [MaybeUninit::uninit(); MAX_HEIGHT];
    let mut found = None;
    if let Some(bytes) = key.bytes() {
      let probe = Key::new(bytes, &self.order);
      match begin.find(self, &probe, stand, height, &mut places) {
        Ok(place) => found = Some(place),
        Err(node) => return self.update(space, node, payload, existing),
      }
    }

    // The memory of the entry. Until a link leads there, dropping it gives it back.
    let links = LINK * (height - 1);
    let size = Self::entry_size(height, key.size(), payload.size()).map_err(PutError::List)?;
    let mut memory = space
      .reserve(size, LINK as u32)
      .map_err(|error| PutError::List(Error::from_arena(error, LINK)))?;
    let start = memory.offset() as usize;
    let node = Node((start + links) as u32);
    let base = self.base.as_ptr();

    let key_start = start + links + key_at(VERSIONS);
    let key_len = key.write(base.add(key_start)).map_err(PutError::Key)?;
    let probe = Key::new(self.bytes(key_start, key_len), &self.order);
    let found = match found {
      Some(place) => place,
      None => match begin.find(self, &probe, stand, height, &mut places) {
        Ok(place) => place,
        Err(node) => {
          drop(memory);
          return self.update(space, node, payload, existing);
        }
      },
    };

    let value_start = key_start + key_len;
    let word = payload.write(base, value_start).map_err(PutError::Value)?;
    let used = value_start - start + word.span(T::SIZE);

    let at = base.add(node.0 as usize);
    at.add(VALUE).cast::<M::U64>().write(Word::new(word.0));
    let shape = Shape::new(key_len, height);
    at.add(SHAPE).cast::<u32>().write(shape.0);
    if VERSIONS {
      at.add(VERSION).cast::<u64>().write(version);
    }
    for (level, place) in places.iter().enumerate().take(height) {
      let link = place.assume_init_ref().next;
      at.sub(LINK * level)
        .cast::<M::U64>()
        .write(Word::new(link.0));
    }

    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Placed);

    // The lowest level. The entry is in the list as soon as a link leads to it here.
    let mut place = places[0].assume_init();
    at.add(BACK).cast::<M::U32>().write(Word::new(place.prev.0));
    self.touch();
    // Before a link leads there: who finds the entry finds its version within the bounds.
    if VERSIONS {
      let header = self.header();
      header.oldest.lower(version, Release);
      header.counts.newest.raise(version, Release);
    }
    while !self.link_lowest(node, &place) {
      if let Some(other) = self.walk(0, &probe, stand, &mut place) {
        // Another thread has inserted the same key and version since the search.
        return Ok(self.update_from(memory, other, word, existing));
      }
      self.link(node, 0).store(place.next.0, Relaxed);
      self.back(node).store(place.prev.0, Relaxed);
    }
    // From here on the bytes are the list's. Neither call panics: `used` is no more than `size`.
    memory.advance_init(used);
    memory.commit_and_trim();
    self.count();

    let height = self.link_upper(node, height, &probe, stand, &places);
    begin.keep(found, node, height, &places);
    // `Relaxed`: whoever reads it only decides where to begin.
    self.header().height.raise(height as u32, Relaxed);
    Ok(Put::New(Entry {
      list: self,
      node,
      value: word,
    }))
  }

  /// The most bytes that a new entry takes: its links, its key, and what its value word covers.
  #[inline(always)]
  pub(crate) fn entry_size(height: usize, key: usize, payload: usize) -> Result<u32, Error> {
    node_size(LINK * (height - 1) + key_at(VERSIONS), key, payload)
  }

  /// Finds the place of `probe` on every level that a node of this height has, and on every other
  /// one of the list. Returns on how many that is. Fails with the entry that has its key and
  /// version.
  #[inline(always)]
  pub(super) fn places<P: Probe>(
    &self,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut Places,
  ) -> Result<usize, Node> {
    let levels = self.levels();
    // SAFETY: The list has these levels.
    unsafe { self.places_below(levels, probe, stand, places) }?;
    if height > levels {
      // As far as the search knows, there is nothing up there.
      let start = self.start(probe);
      for place in &mut places[levels..height] {
        place.write(start);
      }
    }
    Ok(levels.max(height))
  }

  /// Finds the place of `probe` on the lowest `levels` levels. Fails as [`places`](Self::places) does.
  ///
  /// This stays a call of its own. The search is a loop that needs nearly all registers, and here
  /// nothing else wants one, whatever an insert has to remember meanwhile.
  ///
  /// # Safety
  /// `levels` is no more than [`MAX_HEIGHT`].
  #[inline(never)]
  unsafe fn places_below<P: Probe>(
    &self,
    levels: usize,
    probe: &P,
    stand: Stand,
    places: &mut Places,
  ) -> Result<(), Node> {
    debug_assert!(levels <= MAX_HEIGHT);
    self.descend(self.start(probe), levels, probe, stand, |level, place| {
      // `level` is below `levels`, and there is a place for each that a list can have.
      places.get_unchecked_mut(level).write(*place);
    })?;
    Ok(())
  }

  /// Puts a new entry between the two nodes of a place on the lowest level, unless something else
  /// came between them.
  ///
  /// **The way back.** The nodes that have stood directly before `next` make a row: P, then an entry
  /// X behind P, then one behind X, and so on. `next.back` goes along this row and leaves out none.
  /// Whoever links X sees to it before that `back` leads to P, and moves it from P to X afterwards.
  /// So while X stands directly before `next`, `back` leads to P or to X, and the next one in the
  /// row, who finds P there, moves it to X in place of the thread that linked X. Without that help,
  /// `back` would lag behind; a walk would still find every entry by stepping forward along the
  /// links from wherever `back` stands, only in more steps.
  ///
  /// # Safety
  /// - `node` was written, with the links and the way back that belong to `place`, and no link leads
  ///   to it.
  /// - `place` is one on the lowest level of this list.
  #[inline(always)]
  unsafe fn link_lowest(&self, node: Node, place: &Place) -> bool {
    let back = self.back(place.next.to());
    // `Acquire`: if `back` is ahead of `prev`, then the link of `prev` has changed, and the load
    // below sees that. Whoever moved `back` on had seen it.
    let before = back.load(Acquire);
    if before != place.prev.0 && self.next(place.prev, 0) == place.old {
      // `Release`, for one who comes this way: `prev` was found behind a link that this thread has
      // acquired. A failure means that somebody else has done it.
      let _ = back.exchange(before, place.prev.0, Release, Relaxed);
    }

    // `Release` shows the entry to all who acquire this link, with everything that was written to
    // it. The search acquired what `prev` and `next` are.
    let link = Link::new(node, place.code);
    let linked = self
      .link(place.prev, 0)
      .exchange(place.old.0, link.0, Release, Relaxed)
      .is_ok();
    if linked {
      #[cfg(all(test, feature = "std"))]
      super::tests::meanwhile(super::tests::Moment::Linked);

      // `Release` shows the entry to those who come from behind.
      let _ = back.exchange(place.prev.0, node.0, Release, Relaxed);
    }
    linked
  }

  /// Links an entry on the other levels that it has, the lowest first: a search that comes down from
  /// one of them has to find it below. Returns how many levels it is on.
  ///
  /// # Safety
  /// - `node` is an entry on the lowest level of this list, with room for `height` links.
  /// - `places` are the places of `probe`, one for each of them.
  #[inline(always)]
  unsafe fn link_upper<P: Probe>(
    &self,
    node: Node,
    height: usize,
    probe: &P,
    stand: Stand,
    places: &Places,
  ) -> usize {
    for (level, place) in places.iter().enumerate().take(height).skip(1) {
      #[cfg(all(test, feature = "std"))]
      super::tests::meanwhile(super::tests::Moment::Below(level));

      let mut place = place.assume_init();
      // `Release`, as on the lowest level.
      while self
        .link(place.prev, level)
        .exchange(place.old.0, Link::new(node, place.code).0, Release, Relaxed)
        .is_err()
      {
        if self.walk(level, probe, stand, &mut place).is_some() {
          // The entry is in the list, so nobody can have added its equal. Only an order that
          // contradicts itself says so.
          return level;
        }
        self.link(node, level).store(place.next.0, Relaxed);
      }
    }
    height
  }

  /// Counts a new entry.
  #[inline(always)]
  fn count(&self) {
    // `Release`: who acquires the length finds the entry.
    self.header().counts.len.add(1, Release);
  }

  /// Does what [`insert_with_trailer`](Self::insert_with_trailer) does if there is such an entry.
  ///
  /// # Safety
  /// - `node` is an entry of this list.
  /// - `space` is the arena of this list or a part of it.
  #[inline]
  unsafe fn update<E, V: Source>(
    &self,
    space: &mut impl Space<M::Arena>,
    node: Node,
    payload: Payload<T, V>,
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS, T>, PutError<E, V::Error, Error>> {
    let entry = self.entry(node);
    let now = (existing == Existing::Keep).then(T::now);
    let removing = payload.value.is_none();
    if entry.keep(removing, now) {
      return Ok(Put::Kept(entry, now));
    }
    // An arena for reading refuses to give memory. But a removal needs none, nor does an empty value.
    if cfg!(feature = "memmap") && self.arena.read_only() {
      return Err(PutError::List(Error::read_only()));
    }
    if removing && T::SIZE == 0 {
      return Ok(self.remove(entry, None));
    }
    let size = node_size(0, 0, payload.size()).map_err(PutError::List)?;
    let mut bytes = space
      .reserve(size, 1)
      .map_err(|error| PutError::List(Error::from_arena(error, 1)))?;
    let word = payload
      .write(self.base.as_ptr(), bytes.offset() as usize)
      .map_err(PutError::Value)?;
    bytes.advance_init(word.span(T::SIZE));
    Ok(self.replace(entry, bytes, removing, now))
  }

  /// Does the same for a value that stands in a new entry already. That one is not needed any more,
  /// and no link leads to it.
  ///
  /// # Safety
  /// - `node` is an entry of this list.
  /// - `new` has the value `word`, and it is of the arena of this list.
  #[cold]
  unsafe fn update_from(
    &self,
    mut new: VacantBuffer<'_, M::Arena>,
    node: Node,
    word: Value,
    existing: Existing,
  ) -> Put<'_, O, M, VERSIONS, T> {
    let entry = self.entry(node);
    let now = (existing == Existing::Keep).then(T::now);
    if entry.keep(word.is_removed(), now) {
      return Put::Kept(entry, now);
    }
    if word.is_removed() && T::SIZE == 0 {
      return self.remove(entry, None);
    }
    // The whole payload, even a removal's trailer, moves to the front of this private reservation.
    // The ranges can overlap when the payload is larger than the key and node header together.
    let len = word.span(T::SIZE);
    let base = self.base.as_ptr();
    let start = base.add(new.offset() as usize);
    start.copy_from(base.add(word.offset() as usize), len);
    new.advance_init(len);
    self.replace(entry, new, word.is_removed(), now)
  }

  /// Gives an entry the value that stands in `bytes`.
  #[inline]
  fn replace<'a>(
    &'a self,
    mut entry: Entry<'a, O, M, VERSIONS, T>,
    bytes: VacantBuffer<'_, M::Arena>,
    removing: bool,
    now: Option<T::Now>,
  ) -> Put<'a, O, M, VERSIONS, T> {
    if removing {
      return self.remove(entry, Some(bytes));
    }
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Found);

    // SAFETY: An `Entry` has an entry of its list.
    let word = unsafe { self.value(entry.node) };
    // An arena can take a reservation back in which nothing stands. No word may name a place there.
    let new = match bytes.len() {
      0 => Value::new(0, 0),
      len => Value::new(bytes.offset(), len),
    };
    self.touch();
    // `Release` shows the bytes to those who acquire the word, and `Acquire` shows those of the old
    // value to the caller.
    let old = match now {
      None => Value(word.swap(new.0, AcqRel)),
      Some(now) => loop {
        // A missing value may be an expired one or any one of many removals. Compare the entire
        // observed word. On failure, acquire the winner's bytes before checking its trailer.
        match word.exchange(entry.value.0, new.0, AcqRel, Acquire) {
          Ok(_) => break entry.value,
          Err(current) => {
            entry.value = Value(current);
            if entry.is_there(now) {
              return Put::Kept(entry, Some(now));
            }
          }
        }
      },
    };
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Changed);

    if !bytes.is_empty() {
      bytes.commit_and_trim();
    }
    self.discard(old);
    Put::Replaced(Entry {
      value: old,
      ..entry
    })
  }

  /// Takes the value of an entry away, unless another thread has changed it since it was found.
  #[inline]
  fn remove<'a>(
    &'a self,
    entry: Entry<'a, O, M, VERSIONS, T>,
    bytes: Option<VacantBuffer<'_, M::Arena>>,
  ) -> Put<'a, O, M, VERSIONS, T> {
    let removed = Value::removed(bytes.as_ref().map_or(0, VacantBuffer::offset));
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Found);

    // SAFETY: An `Entry` has an entry of its list.
    let word = unsafe { self.value(entry.node) };
    self.touch();
    match word.exchange(entry.value.0, removed.0, AcqRel, Acquire) {
      Ok(_) => {
        #[cfg(all(test, feature = "std"))]
        super::tests::meanwhile(super::tests::Moment::Changed);

        if let Some(bytes) = bytes {
          bytes.commit_and_trim();
        }
        self.discard(entry.value);
        Put::Replaced(entry)
      }
      Err(other) => {
        let value = Value(other);
        Put::Kept(Entry { value, ..entry }, None)
      }
    }
  }

  /// Counts the bytes of a value that no entry has any more. They are not used again: somebody can
  /// still be reading them.
  #[inline]
  fn discard(&self, value: Value) {
    let len = value.span(T::SIZE);
    if len > 0 {
      self.arena.increase_discarded(len as u32);
    }
  }
}

impl<O, M: Memory, const VERSIONS: bool, T: Trailer> Entry<'_, O, M, VERSIONS, T> {
  /// `now` is present only for a conditional insert and stays fixed across retries.
  #[inline(always)]
  fn keep(&self, removing: bool, now: Option<T::Now>) -> bool {
    if removing {
      now.is_some() || self.value.is_removed()
    } else {
      now.is_some_and(|now| self.is_there(now))
    }
  }
}

/// The largest size that an entry can get.
#[inline(always)]
fn node_size(before: usize, key: usize, value: usize) -> Result<u32, Error> {
  if key > MAX_KEY {
    return Err(Error::invalid_key_size(key, MAX_KEY));
  }
  // The largest length says that an entry is removed.
  if value as u64 >= u32::MAX as u64 {
    return Err(Error::invalid_value_size(value, u32::MAX as usize - 1));
  }
  let size = before as u64 + key as u64 + value as u64;
  u32::try_from(size).map_err(|_| Error::invalid_entry_size(size, u32::MAX as u64))
}
