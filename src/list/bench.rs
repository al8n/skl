//! The list as `benches/memtable.rs` uses it, for as long as no map stands on it.

use core::{num::NonZeroU32, ops::Bound};

use rarena_allocator::offset::{Allocator, Freelist, Options};

use super::{Ascend, Edge, Existing, Key, List, Shared, Walk, MAX_HEIGHT};

/// A list in the order of the bytes.
pub struct Bytes<const VERSIONS: bool>(List<Ascend, Shared, VERSIONS>);

impl<const VERSIONS: bool> Bytes<VERSIONS> {
  /// Makes an empty list with an arena of its own.
  pub fn new(capacity: u32) -> Self {
    Self::with_seed(capacity, crate::default_seed())
  }

  /// Makes an empty list with an arena of its own and an explicit height seed.
  pub fn with_seed(capacity: u32, seed: u64) -> Self {
    let _ = core::hint::black_box(std::boxed::Box::new(0u64));
    let arena = Options::new()
      .with_capacity(capacity)
      .with_maximum_alignment(128)
      .with_freelist(Freelist::None)
      .alloc()
      .unwrap();
    Self(List::new_in(arena, Ascend, seed).unwrap())
  }

  /// Inserts one entry.
  #[inline]
  pub fn insert(&self, version: u64, key: &[u8], value: &[u8]) {
    let height = self.0.height();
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
    let chunk = NonZeroU32::new(65_536).unwrap();
    let mut space = self.0.arena().sub_bump(chunk).unwrap();
    let base = self.0.arena().allocated() as u64;
    for (i, (key, value)) in entries.enumerate() {
      let taken = base.wrapping_add(i as u64);
      let height = (crate::splitmix64(self.0.seed ^ taken.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .trailing_zeros() as usize
        + 1)
        .min(MAX_HEIGHT);
      let value = Some(value.as_slice());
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
