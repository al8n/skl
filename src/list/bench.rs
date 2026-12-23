//! The list as `benches/memtable.rs` uses it, for as long as no map stands on it.

use core::{num::NonZeroU32, ops::Bound};

use rarena_allocator::offset::{Allocator, Freelist, Options};

use super::{
  key_at, random_height, Ascend, Edge, Existing, Key, List, Shared, Walk, LINK, MAX_HEIGHT,
};

/// A list in the order of the bytes.
pub struct Bytes<const VERSIONS: bool>(List<Ascend, Shared, VERSIONS>);

impl<const VERSIONS: bool> Bytes<VERSIONS> {
  /// Makes an empty list with an arena of its own.
  pub fn new(capacity: u32) -> Self {
    let arena = Options::new()
      .with_capacity(capacity)
      .with_maximum_alignment(128)
      .with_freelist(Freelist::None)
      .alloc()
      .unwrap();
    Self(List::new_in(arena, Ascend).unwrap())
  }

  /// Inserts one entry.
  #[inline]
  pub fn insert(&self, version: u64, key: &[u8], value: &[u8]) {
    let height = random_height();
    let replace = Existing::Replace;
    let space = &mut self.0.arena();
    // SAFETY: This is the arena of the list.
    let put = unsafe {
      self
        .0
        .insert(space, height, version, key, Some(value), replace)
    };
    assert!(put.is_ok(), "the arena is full");
  }

  /// Inserts many entries, with a chunk of the arena for this thread alone.
  #[inline]
  #[allow(
    single_use_lifetimes,
    reason = "`'_` is not accepted inside argument-position `impl Trait`"
  )]
  pub fn insert_all<'k, const N: usize>(
    &self,
    version: u64,
    entries: impl Iterator<Item = (&'k [u8], [u8; N])>,
  ) {
    self.insert_numbered(entries.map(|(key, value)| (version, key, value)));
  }

  /// [`insert_all`](Self::insert_all) with a version of its own for each entry, as the writes of a
  /// batch have one.
  #[inline]
  #[allow(
    single_use_lifetimes,
    reason = "`'_` is not accepted inside argument-position `impl Trait`"
  )]
  pub fn insert_numbered<'k, const N: usize>(
    &self,
    entries: impl Iterator<Item = (u64, &'k [u8], [u8; N])>,
  ) {
    let chunk = NonZeroU32::new(65_536).unwrap();
    let mut space = self.0.arena().sub_bump(chunk).unwrap();
    for (version, key, value) in entries {
      let (height, value) = (random_height(), Some(value.as_slice()));
      let replace = Existing::Replace;
      // SAFETY: This is a chunk of the arena of the list.
      let put = unsafe {
        self
          .0
          .insert(&mut space, height, version, key, value, replace)
      };
      assert!(put.is_ok(), "the arena is full");
    }
  }

  /// Returns every entry with each of its versions, the newest first, as a flush reads them.
  #[inline]
  pub fn all_versions(&self) -> impl Iterator<Item = (&[u8], u64, &[u8])> {
    let mut walk = Walk::<Ascend, Shared, VERSIONS, true>::new(&self.0, u64::MAX);
    core::iter::from_fn(move || loop {
      let entry = walk.next::<Key<'_, Ascend>>(None, None)?;
      if let Some(value) = entry.value() {
        return Some((entry.key(), entry.version(), value));
      }
    })
  }

  /// Returns the bytes of the arena that are taken.
  #[inline]
  pub fn allocated(&self) -> usize {
    self.0.arena().allocated()
  }

  /// Returns the most bytes that one insert of a key and a value of these lengths takes: a node of
  /// the greatest height, and the padding that aligns it.
  #[inline]
  pub const fn max_insert_bytes(key: usize, value: usize) -> usize {
    LINK * (MAX_HEIGHT - 1) + key_at(VERSIONS) + key + value + LINK - 1
  }

  /// Returns the key and the value of an entry.
  #[inline]
  pub fn get(&self, version: u64, key: &[u8]) -> Option<(&[u8], &[u8])> {
    let entry = self.0.get(&Key::new(key, &Ascend), version)?;
    Some((entry.key(), entry.value()?))
  }

  /// Returns the entries of a range.
  #[inline]
  pub fn range<'a>(
    &'a self,
    version: u64,
    start: Bound<&'a [u8]>,
    end: Bound<&'a [u8]>,
  ) -> Entries<'a, VERSIONS> {
    let probe = |key| Key::new(key, &Ascend);
    Entries {
      walk: Walk::new(&self.0, version),
      start: Edge::start(start.map(probe)),
      end: Edge::end(end.map(probe)),
    }
  }
}

/// The entries of a range.
pub struct Entries<'a, const VERSIONS: bool> {
  walk: Walk<'a, Ascend, Shared, VERSIONS, false>,
  start: Option<Edge<Key<'a, Ascend>>>,
  end: Option<Edge<Key<'a, Ascend>>>,
}

impl<'a, const VERSIONS: bool> Iterator for Entries<'a, VERSIONS> {
  type Item = (&'a [u8], &'a [u8]);

  #[inline]
  fn next(&mut self) -> Option<Self::Item> {
    let entry = self.walk.next(self.start.as_ref(), self.end.as_ref())?;
    Some((entry.key(), entry.value()?))
  }
}

impl<const VERSIONS: bool> DoubleEndedIterator for Entries<'_, VERSIONS> {
  #[inline]
  fn next_back(&mut self) -> Option<Self::Item> {
    let entry = self
      .walk
      .next_back(self.start.as_ref(), self.end.as_ref())?;
    Some((entry.key(), entry.value()?))
  }
}
