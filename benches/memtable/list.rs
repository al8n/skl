//! The list that the maps of `skl` are going to stand on.

use std::ops::{Bound, Range};

use skl::__list::Bytes;

use super::{add_back, arena_size, digest, value_of, Keys, Table};

/// Adds up the digests of the entries that an iterator returns.
fn sum<'a>(entries: impl Iterator<Item = (&'a [u8], &'a [u8])>) -> u64 {
  entries.fold(0, |sum: u64, (key, value)| {
    sum.wrapping_add(digest(key, value))
  })
}

/// The same from its back.
fn sum_back<'a>(entries: impl DoubleEndedIterator<Item = (&'a [u8], &'a [u8])>) -> u64 {
  entries
    .rev()
    .fold(0, |sum, (key, value)| add_back(sum, digest(key, value)))
}

/// `VERSIONS`: written at one version and read at a later one, as from a snapshot.
pub(super) struct SklList<const VERSIONS: bool>(Bytes<VERSIONS>);

impl<const VERSIONS: bool> Table for SklList<VERSIONS> {
  const NAME: &'static str = if VERSIONS {
    "skl_list_mvcc"
  } else {
    "skl_list"
  };

  fn new(entries: usize) -> Self {
    Self(Bytes::new(arena_size(entries)))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(1, key, value);
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let (key, value) = self.0.get(2, key)?;
    Some(digest(key, value))
  }

  fn scan(&self) -> u64 {
    sum(self.0.range(2, Bound::Unbounded, Bound::Unbounded))
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    sum(self.0.range(2, Bound::Included(from), Bound::Excluded(to)))
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    sum_back(self.0.range(2, Bound::Included(from), Bound::Excluded(to)))
  }
}

/// The same list. A thread has a chunk of the arena for itself.
pub(super) struct SklListWriter(SklList<false>);

impl Table for SklListWriter {
  const NAME: &'static str = "skl_list_writer";
  const ONLY_WRITES: bool = true;

  fn new(entries: usize) -> Self {
    Self(SklList::new(entries))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value);
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let entries = keys.part(part).map(|key| (key, value_of(key)));
    self.0 .0.insert_all(1, entries);
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get(key)
  }

  fn scan(&self) -> u64 {
    self.0.scan()
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range(from, to)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range_back(from, to)
  }
}
