include!("../../harness.rs");

use arenaskiplist::{Arena, SkipList};

struct Map(SkipList);

impl Release for Map {
  const NAME: &'static str = "arenaskiplist 0.2";

  fn new(bytes: usize) -> Self {
    Self(SkipList::new(Arena::with_capacity(bytes)))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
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
