include!("../../harness.rs");

use crossbeam_skiplist::SkipMap;

struct Map(SkipMap<Box<[u8]>, Box<[u8]>>);

impl Release for Map {
  const NAME: &'static str = "crossbeam, boxed";

  fn new(_bytes: usize) -> Self {
    Self(SkipMap::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key.into(), value.into());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get(key).map(|ent| digest(key, ent.value()))
  }

  fn scan(&self) -> u64 {
    self
      .0
      .iter()
      .fold(0, |sum: u64, ent| sum.wrapping_add(digest(ent.key(), ent.value())))
  }
}
