// The harness. The `main.rs` of a release has the adapter and includes this file.

use std::{
  hint::black_box,
  time::{Duration, Instant},
};

trait Release: Sized {
  const NAME: &'static str;

  fn new(bytes: usize) -> Self;

  fn insert(&self, key: &[u8], value: &[u8]);

  fn get(&self, key: &[u8]) -> Option<u64>;

  /// Adds up the digests of all entries.
  fn scan(&self) -> u64;
}

#[inline]
fn digest(key: &[u8], value: &[u8]) -> u64 {
  u64::from(key[0]) + u64::from_le_bytes(value[..8].try_into().unwrap()) / 2
}

/// Takes what a release returns for a key and a value, whatever its type is.
#[allow(unused_macros)]
macro_rules! digest_of {
  ($key:expr, $value:expr) => {{
    let (key, value) = ($key, $value);
    digest(&key, &value)
  }};
}

fn splitmix64(mut x: u64) -> u64 {
  x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  x ^ (x >> 31)
}

type Key = [u8; 16];

fn key(i: u64) -> Key {
  let mut key = [0; 16];
  key[..8].copy_from_slice(&splitmix64(i + 1).to_be_bytes());
  key[8..].copy_from_slice(&splitmix64(i ^ 0x6a09_e667_f3bc_c908).to_be_bytes());
  key
}

fn value_of(key: &Key) -> [u8; 16] {
  let last = u64::from_be_bytes(key[8..].try_into().unwrap());
  let mut value = [0; 16];
  value[..8].copy_from_slice(&splitmix64(last).to_le_bytes());
  value[8..].copy_from_slice(&last.to_le_bytes());
  value
}

struct Data {
  /// Two random orders of the same keys.
  keys: Vec<Key>,
  hits: Vec<Key>,
  /// Keys that are next to those and in no map.
  misses: Vec<Key>,
  sorted: Vec<Key>,
  sum: u64,
}

impl Data {
  fn new(entries: usize) -> Self {
    let mut state = 0x6d65_6d74_6162_6c65_u64;
    let mut shuffled = || {
      let mut keys: Vec<Key> = (0..entries as u64).map(key).collect();
      for i in (1..entries).rev() {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        keys.swap(i, (splitmix64(state) % (i as u64 + 1)) as usize);
      }
      keys
    };
    let (keys, hits, mut misses, mut sorted) = (shuffled(), shuffled(), shuffled(), shuffled());
    misses.iter_mut().for_each(|key| key[15] ^= 1);
    sorted.sort_unstable();
    let sum = keys
      .iter()
      .map(|key| digest(key, &value_of(key)))
      .fold(0, u64::wrapping_add);
    Self {
      keys,
      hits,
      misses,
      sorted,
      sum,
    }
  }
}

fn fill<'k, M: Release>(entries: usize, keys: impl Iterator<Item = &'k Key>) -> M {
  let map = M::new(entries * 192 + (1 << 20));
  for key in keys {
    map.insert(key, &value_of(key));
  }
  map
}

/// Does one piece of work once and returns how long it took.
fn work<M: Release>(name: &str, data: &Data, map: &M) -> Duration {
  let entries = data.keys.len();
  let start = Instant::now();
  match name {
    "insert_random" | "insert_ordered" => {
      let keys = if name == "insert_random" {
        &data.keys
      } else {
        &data.sorted
      };
      let map: M = fill(entries, black_box(keys).iter());
      let took = start.elapsed();
      assert_eq!(map.scan(), data.sum);
      return took;
    }
    "get_hit" => {
      let sum = black_box(&data.hits)
        .iter()
        .map(|key| map.get(key).unwrap())
        .fold(0, u64::wrapping_add);
      assert_eq!(sum, data.sum);
    }
    "get_miss" => assert!(black_box(&data.misses).iter().all(|key| map.get(key).is_none())),
    "scan" => assert_eq!(black_box(map).scan(), data.sum),
    _ => panic!("no work {name}"),
  }
  start.elapsed()
}

const WORKS: [&str; 5] = ["insert_random", "insert_ordered", "get_hit", "get_miss", "scan"];

fn run<M: Release>() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  if let [name, entries, times] = &args[..] {
    // Under a counter of instructions. The map for the lookups is filled backwards, where the
    // releases that search the bottom level from its start are quick.
    let entries = entries.parse::<usize>().unwrap();
    let data = Data::new(entries);
    let map: M = fill(entries, data.sorted.iter().rev());
    for _ in 0..times.parse::<usize>().unwrap() {
      work(name, &data, &map);
    }
    return;
  }

  for entries in [2_048, 65_536] {
    let data = Data::new(entries);
    let map: M = fill(entries, data.keys.iter());
    for name in WORKS {
      let start = Instant::now();
      let mut took = Vec::new();
      while took.len() < 11 || start.elapsed() < Duration::from_millis(500) {
        took.push(work(name, &data, &map).as_nanos() as f64 / entries as f64);
        if start.elapsed() > Duration::from_secs(20) {
          break;
        }
      }
      took.sort_by(f64::total_cmp);
      println!(
        "{}\t{name}\t{entries}\t{:.1}\t{:.1}",
        M::NAME,
        took[took.len() / 2],
        took[0]
      );
    }
  }
}

fn main() {
  run::<Map>();
}
