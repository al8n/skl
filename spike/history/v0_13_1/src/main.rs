include!("../../harness.rs");

use skl::{Options, SkipMap};

struct Map(SkipMap);

impl Release for Map {
  const NAME: &'static str = "0.13.1";

  fn new(bytes: usize) -> Self {
    Self(SkipMap::with_options(Options::new().with_capacity(bytes as u32)).unwrap())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(1, key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get(1, key).map(|ent| digest_of!(key, ent.value()))
  }

  fn scan(&self) -> u64 {
    self.0.iter(1).fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest_of!(ent.key(), ent.value()))
    })
  }
}
