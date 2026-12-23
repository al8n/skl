include!("../../harness.rs");

use crossbeam_skiplist::SkipMap;

struct Map(SkipMap<[u8; 16], [u8; 16]>);

impl Release for Map {
  const NAME: &'static str = "crossbeam, arrays";

  fn new(_bytes: usize) -> Self {
    Self(SkipMap::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let (key, value) = (key.try_into().unwrap(), value.try_into().unwrap());
    self.0.insert(key, value);
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let key: &[u8; 16] = key.try_into().unwrap();
    self.0.get(key).map(|ent| digest(key, ent.value()))
  }

  fn scan(&self) -> u64 {
    self
      .0
      .iter()
      .fold(0, |sum: u64, ent| sum.wrapping_add(digest(ent.key(), ent.value())))
  }
}
