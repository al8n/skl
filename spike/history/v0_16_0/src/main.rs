include!("../../harness.rs");

#[allow(unused_imports)]
use skl::{
  map::{sync::SkipMap, Map as _},
  Arena, Builder, Container,
};

struct Map(SkipMap);

impl Release for Map {
  const NAME: &'static str = "0.16.0";

  fn new(bytes: usize) -> Self {
    Self(
      Builder::new()
        .with_capacity(bytes as u32)
        .alloc::<SkipMap>()
        .unwrap(),
    )
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get(key).map(|ent| digest_of!(key, ent.value()))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest_of!(ent.key(), ent.value()))
    })
  }
}
