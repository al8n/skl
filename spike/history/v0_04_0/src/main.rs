include!("../../harness.rs");

use skl::{Key as OldKey, KeyRef, SkipMap, Value};

struct Map(SkipMap);

impl Release for Map {
  const NAME: &'static str = "0.4.0";

  fn new(bytes: usize) -> Self {
    Self(SkipMap::new(bytes))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(OldKey::from(key), Value::from(value));
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get(KeyRef::from(key)).map(|value| digest_of!(key, value))
  }

  fn scan(&self) -> u64 {
    let mut sum = 0u64;
    let mut it = self.0.iter();
    it.seek_to_first();
    while it.valid() {
      sum = sum.wrapping_add(digest_of!(it.key(), it.value()));
      it.next();
    }
    sum
  }
}
