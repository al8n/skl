#![deny(unsafe_code)]

//! Ordered maps by the authors of SurrealDB, each used the fastest way that it documents.
//!
//! None of them keeps the bytes of a key that it is lent: an insert first copies the key and the
//! value into types of the map's own, and that copy is a part of its inserts.

use std::{
  ops::{Bound, Range},
  sync::Arc,
};

use artmap::{arena::ArenaVersionedEntryRef, ArenaArtMap, ArenaVersionedArtMap};
use ferntree::Tree;
use vart::{art::Tree as VartTree, VariableSizeKey};

use super::{add_back, arena_size, digest, value_of, Keys, Table};

/// A B+ tree with 64 entries in a node. A node keeps each key and value in a box of its own. It
/// clones a key when it splits, and a lookup returns a clone of the value, so both are `Arc`s,
/// which clone without an allocation. An insert allocates twice for the key, the `Arc` and its box,
/// and twice for the value.
pub(super) struct Ferntree(Tree<Arc<[u8]>, Arc<[u8]>>);

impl Table for Ferntree {
  const NAME: &'static str = "ferntree";

  fn new(_entries: usize) -> Self {
    Self(Tree::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    // What the crate asks of every writer beside `lookup_optimistic`.
    self.0.insert_defer(key.into(), value.into());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    // Takes no lock on the leaf, unlike `lookup`, and checks afterwards that nobody wrote to it.
    self.0.lookup_optimistic(key, |value| digest(key, value))
  }

  fn scan(&self) -> u64 {
    let mut entries = self.0.raw_iter();
    entries.seek_to_first();
    let mut sum = 0u64;
    loop {
      // A leaf at a time: the crate has this as its faster way over many entries.
      let more = entries.for_each_in_leaf(|key, value| sum = sum.wrapping_add(digest(key, value)));
      if !more {
        return sum;
      }
      let Some((key, value)) = entries.next() else {
        return sum;
      };
      sum = sum.wrapping_add(digest(key, value));
    }
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    // A cursor goes down the tree once. `Tree::range` goes down three times and clones both
    // bounds.
    let mut entries = self.0.raw_iter();
    entries.seek(from);
    let mut sum = 0u64;
    while let Some((key, value)) = entries.next() {
      if &**key >= to {
        break;
      }
      sum = sum.wrapping_add(digest(key, value));
    }
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let mut entries = self.0.raw_iter();
    // After this, `prev` begins with the last key before `to`.
    entries.seek(to);
    let mut sum = 0u64;
    while let Some((key, value)) = entries.prev() {
      if &**key < from {
        break;
      }
      sum = add_back(sum, digest(key, value));
    }
    sum
  }
}

/// Dropping a `Tree` frees none of its nodes and nothing that they hold: its child pointers are
/// `crossbeam_epoch::Atomic`, which frees nothing. `clear` frees the root alone. Taking the entries
/// out first gives the other nodes back, as they merge.
impl Drop for Ferntree {
  fn drop(&mut self) {
    while self.0.pop_first().is_some() {}
    self.0.clear();
    crossbeam_epoch::pin().flush();
  }
}

/// An adaptive radix tree in an arena, which by the crate's own figures is the fastest of its maps.
/// Keys and values are `Vec`s, as in its example of a memtable, so an insert allocates for each and
/// copies it. The arena holds the nodes of the tree and the two `Vec`s, not their bytes.
pub(super) struct Artmap(ArenaArtMap<Vec<u8>, Vec<u8>>);

impl Table for Artmap {
  const NAME: &'static str = "artmap";

  fn new(entries: usize) -> Self {
    Self(ArenaArtMap::with_capacity(arena_size(entries) as usize))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key.to_vec(), value.to_vec());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    // `get` would clone the value.
    let ent = self.0.get_entry(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_all!(self.0.range::<_, [u8]>(range), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_back!(self.0.range::<_, [u8]>(range), key, value)
  }
}

/// The crate's map with versions, in an arena: written at one version and read at a later one, as
/// `skl_mvcc` is. Keys and values are copied as in `artmap`.
pub(super) struct ArtmapVersions(ArenaVersionedArtMap<Vec<u8>, Vec<u8>>);

/// The digest of what a reader at version 2 sees of an entry. The crate's iterators stand at the
/// newest version of a key, and the entry is asked for the one at version 2.
fn at_version_2(ent: ArenaVersionedEntryRef<'_, Vec<u8>, Vec<u8>>) -> Option<u64> {
  let (_, value) = ent.get_version_le(2)?;
  Some(digest(ent.key(), value))
}

impl Table for ArtmapVersions {
  const NAME: &'static str = "artmap_mvcc";

  fn new(entries: usize) -> Self {
    // An entry takes a leaf and a node for its version, so it gets twice the room. Pages that no
    // entry reaches are never touched.
    let capacity = arena_size(2 * entries) as usize;
    Self(ArenaVersionedArtMap::with_capacity(capacity))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key.to_vec(), 1, value.to_vec());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    // The map's own `get_version_le` would clone the value.
    at_version_2(self.0.get_entry(key)?)
  }

  fn scan(&self) -> u64 {
    let entries = self.0.iter().filter_map(at_version_2);
    entries.fold(0, u64::wrapping_add)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range::<_, [u8]>(range).filter_map(at_version_2);
    entries.fold(0, u64::wrapping_add)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range::<_, [u8]>(range).rev();
    entries.filter_map(at_version_2).fold(0, add_back)
  }
}

/// The same map as `artmap`. A thread inserts through an inserter, which remembers the node that
/// the last key went into. The crate has it for keys that come in order or close to each other.
pub(super) struct ArtmapInserter(Artmap);

impl Table for ArtmapInserter {
  const NAME: &'static str = "artmap_inserter";
  const ONLY_WRITES: bool = true;

  fn new(entries: usize) -> Self {
    Self(Artmap::new(entries))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value);
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let mut inserter = self.0 .0.inserter();
    for key in keys.part(part) {
      inserter.insert(key.to_vec(), value_of(key).to_vec());
    }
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

/// A radix tree whose nodes can be shared by copies of it. It is written through `&mut`, so it has
/// one writer, and every entry has a version, as in `skl_mvcc`. A key of up to 20 bytes lies in the
/// node and a longer one on the heap. The value is an `Arc` because a lookup returns a clone of it.
pub(super) struct Vart(VartTree<VariableSizeKey, Arc<[u8]>>);

impl Table for Vart {
  const NAME: &'static str = "vart";
  const ONE_WRITER: bool = true;

  fn new(_entries: usize) -> Self {
    Self(VartTree::new())
  }

  fn insert(&self, _key: &[u8], _value: &[u8]) {
    unreachable!("vart is filled by `load`, and has no row with threads that write");
  }

  fn load(&mut self, keys: &Keys, part: Range<usize>) {
    for key in keys.part(part) {
      let value = Arc::from(value_of(key).as_slice());
      // Changes the nodes where they are. `insert` would go the way that copies the nodes which a
      // copy of the tree shares, and there is no copy.
      self
        .0
        .insert_unchecked(&VariableSizeKey::from_slice(key), value, 1, 0)
        .unwrap();
    }
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let (value, _, _) = self.0.get_by_slice(key, 2)?;
    Some(digest(key, &value))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, (key, value, _, _)| {
      sum.wrapping_add(digest(key, value))
    })
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    // The crate takes its own keys as bounds.
    let range = VariableSizeKey::from_slice(from)..VariableSizeKey::from_slice(to);
    self.0.range(range).fold(0, |sum: u64, (key, value, _, _)| {
      sum.wrapping_add(digest(key, value))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = VariableSizeKey::from_slice(from)..VariableSizeKey::from_slice(to);
    let entries = self.0.range(range).rev();
    entries.fold(0, |sum, (key, value, _, _)| {
      add_back(sum, digest(key, value))
    })
  }
}
