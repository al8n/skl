//! Optional map features measured beside `skl`: custom equality (`With`), custom comparator (`By`),
//! and an 8-byte expiration trailer (`Expires`).

use std::{ops::Range, time::Duration};

use skl::{Ascend, By, Equivalentor, Expires, Natural, SkipMap, With};

use super::{add_back, arena_size, digest, value_of, Keys, Table};

#[derive(Clone, Copy, Default)]
struct FirstEight;

impl Equivalentor<&[u8]> for FirstEight {
  #[inline]
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a.get(..8) == b.get(..8)
  }
}

/// `With(Ascend, first 8 bytes)`: byte-ordered search with a coarser reader equality.
pub(super) struct SklWith(SkipMap<[u8], [u8], With<Ascend, FirstEight>>);

impl Table for SklWith {
  const NAME: &'static str = "skl_with";

  fn holds(key_len: usize) -> bool {
    // Only `random16` has unique 8-byte prefixes per key; `shared24` groups 1,000 keys together.
    key_len == 16
  }

  fn new(entries: usize) -> Self {
    Self(
      SkipMap::<[u8], [u8], _>::with_comparator(arena_size(entries), With(Ascend, FirstEight))
        .unwrap(),
    )
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range(from..to).fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    self
      .0
      .range(from..to)
      .rev()
      .fold(0, |sum, ent| add_back(sum, digest(ent.key(), ent.value())))
  }
}

/// `By(Natural)`: comparator evaluated at every step without byte codes.
pub(super) struct SklBy(SkipMap<[u8], [u8], By<Natural>>);

impl Table for SklBy {
  const NAME: &'static str = "skl_by";

  fn new(entries: usize) -> Self {
    Self(SkipMap::<[u8], [u8], _>::with_comparator(arena_size(entries), By(Natural)).unwrap())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range(from..to).fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    self
      .0
      .range(from..to)
      .rev()
      .fold(0, |sum, ent| add_back(sum, digest(ent.key(), ent.value())))
  }
}

/// `Expires`: 8-byte trailer in front of each value and clock observation on reads.
pub(super) struct SklTtl(SkipMap<[u8], [u8], Ascend, Expires>);

impl Table for SklTtl {
  const NAME: &'static str = "skl_ttl";

  fn new(entries: usize) -> Self {
    Self(SkipMap::new(arena_size(entries)).unwrap())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let expires = Expires::after(Duration::from_secs(3600));
    self.0.insert_with_trailer(key, value, expires).unwrap();
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let expires = Expires::after(Duration::from_secs(3600));
    for key in keys.part(part) {
      self
        .0
        .insert_with_trailer(key, &value_of(key), expires)
        .unwrap();
    }
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range(from..to).fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    self
      .0
      .range(from..to)
      .rev()
      .fold(0, |sum, ent| add_back(sum, digest(ent.key(), ent.value())))
  }
}
