//! New entries, new values, and removals.

use core::{
  convert::Infallible,
  mem::MaybeUninit,
  slice,
  sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release},
};

use among::Among;
use rarena_allocator::offset::{Allocator, VacantBuffer};

use crate::error::Error;

use super::{
  node::{key_at, Link, Node, Shape, Value, BACK, LINK, SHAPE, VALUE, VERSION},
  order::{Key, Order, Probe},
  search::{Place, Stand},
  Entry, List, Memory, Space, Word, MAX_HEIGHT, MAX_KEY,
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

/// What an insert does if the list has an entry with the key and the version already.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Existing {
  /// Leaves it its value. A removed entry has none, so it gets the new one.
  Keep,
  /// Gives it the new value.
  Replace,
}

/// What an insert did.
pub(crate) enum Put<'a, O, M: Memory, const VERSIONS: bool> {
  /// There was no such entry. This is the new one.
  New(Entry<'a, O, M, VERSIONS>),
  /// There was one. It had this value, and it has the new one now.
  Replaced(Entry<'a, O, M, VERSIONS>),
  /// There is one, and it has this value. Nothing was changed.
  Kept(Entry<'a, O, M, VERSIONS>),
}

impl<O: Order, M: Memory, const VERSIONS: bool> List<O, M, VERSIONS> {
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
  #[inline]
  pub(crate) unsafe fn insert<K: Source, V: Source>(
    &self,
    space: &mut impl Space<M::Arena>,
    height: usize,
    version: u64,
    key: K,
    value: Option<V>,
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS>, Among<K::Error, V::Error, Error>> {
    assert!((1..=MAX_HEIGHT).contains(&height), "no such height");
    let stand = Stand::At(version);
    let mut places = [MaybeUninit::<Place>::uninit(); MAX_HEIGHT];
    let mut placed = false;
    if let Some(bytes) = key.bytes() {
      let probe = Key::new(bytes, &self.order);
      if let Err(node) = self.places(&probe, stand, height, &mut places) {
        return self.update(space, node, value, existing);
      }
      placed = true;
    }

    // The memory of the entry. Until a link leads there, dropping it gives it back.
    let links = LINK * (height - 1);
    let size = node_size(
      links + key_at(VERSIONS),
      key.size(),
      value.as_ref().map_or(0, V::size),
    )
    .map_err(Among::Right)?;
    let mut memory = space
      .reserve(size, LINK as u32)
      .map_err(|error| Among::Right(error.into()))?;
    let start = memory.offset() as usize;
    let node = Node((start + links) as u32);
    let base = self.base.as_ptr();

    let key_start = start + links + key_at(VERSIONS);
    let key_len = key.write(base.add(key_start)).map_err(Among::Left)?;
    let probe = Key::new(self.bytes(key_start, key_len), &self.order);
    if !placed {
      if let Err(node) = self.places(&probe, stand, height, &mut places) {
        drop(memory);
        return self.update(space, node, value, existing);
      }
    }

    let value_start = key_start + key_len;
    let word = match value {
      Some(value) => {
        let len = value.write(base.add(value_start)).map_err(Among::Middle)?;
        Value::new(value_start as u32, len as u32)
      }
      None => Value::REMOVED,
    };
    let used = value_start - start + word.len();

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
    self.count(version);

    let height = self.link_upper(node, height, &probe, stand, &places);
    // `Relaxed`: whoever reads it only decides where to begin.
    self.header().height.raise(height as u32, Relaxed);
    Ok(Put::New(Entry {
      list: self,
      node,
      value: word,
    }))
  }

  /// Finds the place of `probe` on every level that a node of this height has. Fails with the entry
  /// that has its key and version.
  #[inline(always)]
  fn places<P: Probe>(
    &self,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut [MaybeUninit<Place>; MAX_HEIGHT],
  ) -> Result<(), Node> {
    let mut searched = 0;
    self.search(probe, stand, |level, place| {
      places[level].write(*place);
      searched = searched.max(level + 1);
    })?;
    if height > searched {
      // As far as the search knows, there is nothing up there.
      let start = self.start(probe);
      for place in &mut places[searched..height] {
        place.write(start);
      }
    }
    Ok(())
  }

  /// Puts a new entry between the two nodes of a place on the lowest level, unless something else
  /// came between them.
  ///
  /// **The way back.** The nodes that have stood directly before `next` make a row: P, then an entry
  /// X behind P, then one behind X, and so on. `next.back` goes along this row and leaves out none.
  /// Whoever links X sees to it before that `back` leads to P, and moves it from P to X afterwards.
  /// So while X stands directly before `next`, `back` leads to P or to X, and the next one in the
  /// row, who finds P there, moves it to X in place of the thread that linked X. If it did not, that
  /// thread would do it later, and the entry behind X would never be found on the way back.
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
    places: &[MaybeUninit<Place>; MAX_HEIGHT],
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
  fn count(&self, version: u64) {
    let header = self.header();
    // `Release`: who acquires one of these numbers finds the entry.
    header.counts.len.add(1, Release);
    if VERSIONS {
      header.oldest.lower(version, Release);
      header.counts.newest.raise(version, Release);
    }
  }

  /// Does what [`insert`](Self::insert) does if there is such an entry.
  ///
  /// # Safety
  /// - `node` is an entry of this list.
  /// - `space` is the arena of this list or a part of it.
  #[inline]
  unsafe fn update<E, V: Source>(
    &self,
    space: &mut impl Space<M::Arena>,
    node: Node,
    value: Option<V>,
    existing: Existing,
  ) -> Result<Put<'_, O, M, VERSIONS>, Among<E, V::Error, Error>> {
    let entry = self.entry(node);
    if existing == Existing::Keep && !entry.value.is_removed() {
      return Ok(Put::Kept(entry));
    }
    let Some(value) = value else {
      return Ok(self.remove(entry));
    };
    let size = node_size(0, 0, value.size()).map_err(Among::Right)?;
    let mut bytes = space
      .reserve(size, 1)
      .map_err(|error| Among::Right(error.into()))?;
    let start = self.base.as_ptr().add(bytes.offset() as usize);
    let len = value.write(start).map_err(Among::Middle)?;
    bytes.advance_init(len);
    Ok(self.replace(entry, bytes, existing))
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
  ) -> Put<'_, O, M, VERSIONS> {
    let entry = self.entry(node);
    if existing == Existing::Keep && !entry.value.is_removed() {
      return Put::Kept(entry);
    }
    if word.is_removed() {
      return self.remove(entry);
    }
    // The value moves to the front, and everything behind it goes back.
    let base = self.base.as_ptr();
    let start = base.add(new.offset() as usize);
    start.copy_from(base.add(word.offset() as usize), word.len());
    new.advance_init(word.len());
    self.replace(entry, new, existing)
  }

  /// Gives an entry the value that stands in `bytes`.
  #[inline]
  fn replace<'a>(
    &'a self,
    entry: Entry<'a, O, M, VERSIONS>,
    bytes: VacantBuffer<'_, M::Arena>,
    existing: Existing,
  ) -> Put<'a, O, M, VERSIONS> {
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Found);

    // SAFETY: An `Entry` has an entry of its list.
    let word = unsafe { self.value(entry.node) };
    let new = Value::new(bytes.offset(), bytes.len());
    // `Release` shows the bytes to those who acquire the word, and `Acquire` shows those of the old
    // value to the caller.
    let old = match existing {
      Existing::Replace => Value(word.swap(new.0, AcqRel)),
      Existing::Keep => {
        match word.exchange(Value::REMOVED.0, new.0, AcqRel, Acquire) {
          Ok(_) => Value::REMOVED,
          Err(now) => {
            // Another thread was first. Its value stays.
            return Put::Kept(Entry {
              value: Value(now),
              ..entry
            });
          }
        }
      }
    };
    bytes.commit_and_trim();
    self.discard(old);
    Put::Replaced(Entry {
      value: old,
      ..entry
    })
  }

  /// Takes the value of an entry away, unless another thread has changed it since it was found.
  #[inline]
  fn remove<'a>(&'a self, entry: Entry<'a, O, M, VERSIONS>) -> Put<'a, O, M, VERSIONS> {
    if entry.value.is_removed() {
      return Put::Kept(entry);
    }
    #[cfg(all(test, feature = "std"))]
    super::tests::meanwhile(super::tests::Moment::Found);

    // SAFETY: An `Entry` has an entry of its list.
    let word = unsafe { self.value(entry.node) };
    match word.exchange(entry.value.0, Value::REMOVED.0, AcqRel, Acquire) {
      Ok(_) => {
        self.discard(entry.value);
        Put::Replaced(entry)
      }
      Err(now) => Put::Kept(Entry {
        value: Value(now),
        ..entry
      }),
    }
  }

  /// Counts the bytes of a value that no entry has any more. They are not used again: somebody can
  /// still be reading them.
  #[inline]
  fn discard(&self, value: Value) {
    if value.len() > 0 {
      self.arena.increase_discarded(value.len() as u32);
    }
  }
}

/// Returns the height of a new entry: each one half as often as the one below it.
#[inline]
pub(crate) fn random_height() -> usize {
  (crate::next_random_u32().trailing_zeros() as usize + 1).min(MAX_HEIGHT)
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
