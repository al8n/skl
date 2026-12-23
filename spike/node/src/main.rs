//! Measures the choices of `list.rs` beside each other and beside crossbeam-skiplist.
//!
//! `node [entries]...` prints a table of times, in nanoseconds for each entry: the keys, the entries,
//! the work, the list, the median and the least. `node count <list> <keys> <work> <entries> <times>`
//! does one piece of work for a program that counts instructions. `node names` lists the lists.

mod list;

use std::{
  hint::black_box,
  ops::Range,
  sync::Barrier,
  thread,
  time::{Duration, Instant},
};

use crossbeam_skiplist::SkipMap;
use list::{
  Hand, List, ALL_BACK, CODE, IN_NODE, NOTHING, NO_BACK, ONE_BACK, ONE_BACK_FETCHED, PREFIX,
};

const THREADS: usize = 4;
const THREAD_INSERTS: usize = 131_072;

fn splitmix64(mut x: u64) -> u64 {
  x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  x ^ (x >> 31)
}

/// Keys of one length, one behind the other.
struct Keys {
  bytes: Vec<u8>,
  key_len: usize,
}

impl Keys {
  fn new(keys: impl Iterator<Item = Vec<u8>>) -> Self {
    let mut bytes = Vec::new();
    let mut key_len = 0;
    for key in keys {
      key_len = key.len();
      bytes.extend_from_slice(&key);
    }
    Self { bytes, key_len }
  }

  fn count(&self) -> usize {
    self.bytes.len() / self.key_len
  }

  fn part(&self, part: Range<usize>) -> std::slice::ChunksExact<'_, u8> {
    self.bytes[part.start * self.key_len..part.end * self.key_len].chunks_exact(self.key_len)
  }

  fn iter(&self) -> std::slice::ChunksExact<'_, u8> {
    self.part(0..self.count())
  }

  fn digest(&self) -> u64 {
    self.iter().fold(0, |sum: u64, key| {
      sum.wrapping_add(digest(key, &value_of(key)))
    })
  }
}

#[inline(always)]
fn digest(key: &[u8], value: &[u8]) -> u64 {
  u64::from(key[0]) + u64::from_le_bytes(value[..8].try_into().unwrap()) / 2
}

#[inline(always)]
fn value_of(key: &[u8]) -> [u8; 16] {
  let last = u64::from_be_bytes(key[key.len() - 8..].try_into().unwrap());
  let mut value = [0; 16];
  value[..8].copy_from_slice(&splitmix64(last).to_le_bytes());
  value[8..].copy_from_slice(&last.to_le_bytes());
  value
}

fn random16(i: u64) -> Vec<u8> {
  [i + 1, i ^ 0x6a09_e667_f3bc_c908]
    .into_iter()
    .flat_map(|part| splitmix64(part).to_be_bytes())
    .collect()
}

/// A thousand keys in a row have the first 24 bytes in common.
fn shared24(i: u64) -> Vec<u8> {
  let group = i / 1_000;
  [3 * group + 1, 3 * group + 2, 3 * group + 3, i + 1]
    .into_iter()
    .flat_map(|part| splitmix64(part).to_be_bytes())
    .collect()
}

struct Data {
  name: &'static str,
  keys: Keys,
  sorted: Keys,
  hits: Keys,
  misses: Keys,
  more: Keys,
  sum: u64,
}

impl Data {
  fn new(name: &'static str, entries: usize, more: usize) -> Self {
    let make: fn(u64) -> Vec<u8> = match name {
      "random16" => random16,
      _ => shared24,
    };
    let mut state = 0x6d65_6d74_6162_6c65_u64;
    let mut shuffled = |numbers: Range<usize>| {
      let mut numbers: Vec<usize> = numbers.collect();
      for i in (1..numbers.len()).rev() {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        numbers.swap(i, (splitmix64(state) % (i as u64 + 1)) as usize);
      }
      numbers.into_iter().map(move |i| make(i as u64))
    };
    let mut sorted: Vec<_> = (0..entries as u64).map(make).collect();
    sorted.sort_unstable();
    let keys = Keys::new(shuffled(0..entries));
    Self {
      name,
      sum: keys.digest(),
      keys,
      sorted: Keys::new(sorted.into_iter()),
      hits: Keys::new(shuffled(0..entries)),
      misses: Keys::new(shuffled(0..entries).map(|mut key| {
        *key.last_mut().unwrap() ^= 1;
        key
      })),
      more: Keys::new(shuffled(entries..entries + more)),
    }
  }
}

/// What a writer does not share with the others.
#[derive(Clone, Copy, PartialEq)]
enum Own {
  Nothing,
  Memory,
  MemoryAndCount,
}

trait Map: Sync + Sized {
  /// How many ways to scan it has.
  const SCANS: usize = 1;
  /// Whether it can do several searches at a time.
  const MANY: bool = false;

  fn name() -> String;

  fn holds(_key_len: usize) -> bool {
    true
  }

  fn new(entries: usize) -> Self;

  /// The same with pages of 2 MiB.
  fn new_huge(_entries: usize) -> Option<Self> {
    None
  }

  fn fill(&self, keys: &Keys, part: Range<usize>, seed: u64, own: Own);

  fn find(&self, key: &[u8]) -> Option<u64>;

  fn sum(&self, way: usize) -> u64;

  fn fill_many(&self, _n: usize, _keys: &Keys) {}

  /// Adds up what `find` returns.
  fn find_many(&self, _n: usize, _keys: &Keys) -> u64 {
    0
  }

  fn check(&self, _data: &Data) {}
}

impl<const TAG: u8, const BACK: u8, const P: u8> Map for List<TAG, BACK, P> {
  const SCANS: usize = 3;
  const MANY: bool = true;

  fn name() -> String {
    let tag = [
      "nothing",
      "prefix in link",
      "code in link",
      "prefix in node",
    ][TAG as usize];
    let back = ["no back", "one back", "all back", "one back fetched"][BACK as usize];
    let p = match P {
      2 => "1/2",
      4 => "1/4",
      _ => "1/e",
    };
    format!("{tag}, {back}, {p}")
  }

  fn new(entries: usize) -> Self {
    List::new(entries * 112 + (1 << 20), false)
  }

  fn new_huge(entries: usize) -> Option<Self> {
    Some(List::new(entries * 112 + (1 << 20), true))
  }

  fn fill(&self, keys: &Keys, part: Range<usize>, seed: u64, own: Own) {
    let mut hand = Hand::new(seed, own != Own::Nothing, own == Own::MemoryAndCount);
    for key in keys.part(part) {
      self.insert(&mut hand, key, &value_of(key));
    }
    self.finish(hand);
  }

  fn find(&self, key: &[u8]) -> Option<u64> {
    self.get(key).map(|value| digest(key, value))
  }

  fn sum(&self, way: usize) -> u64 {
    let mut sum = 0u64;
    let add = |key: &[u8], value: &[u8]| sum = sum.wrapping_add(digest(key, value));
    match way {
      0 => self.scan::<0>(add),
      1 => self.scan::<1>(add),
      _ => self.scan::<2>(add),
    }
    sum
  }

  fn fill_many(&self, n: usize, keys: &Keys) {
    let mut hand = Hand::new(1, false, false);
    self.insert_many(n, &mut hand, keys.iter(), value_of);
  }

  fn find_many(&self, n: usize, keys: &Keys) -> u64 {
    let mut sum = 0u64;
    self.get_many(n, keys.iter(), |key, value| {
      sum = sum.wrapping_add(digest(key, value.unwrap()));
    });
    sum
  }

  fn check(&self, data: &Data) {
    List::check(self, data.sorted.iter());
  }
}

struct Arrays(SkipMap<[u8; 16], [u8; 16]>);

impl Map for Arrays {
  fn name() -> String {
    "crossbeam, arrays".into()
  }

  fn holds(key_len: usize) -> bool {
    key_len == 16
  }

  fn new(_entries: usize) -> Self {
    Self(SkipMap::new())
  }

  fn fill(&self, keys: &Keys, part: Range<usize>, _seed: u64, _own: Own) {
    for key in keys.part(part) {
      let array: [u8; 16] = key.try_into().unwrap();
      self.0.insert(array, value_of(key));
    }
  }

  fn find(&self, key: &[u8]) -> Option<u64> {
    let array: &[u8; 16] = key.try_into().unwrap();
    self.0.get(array).map(|ent| digest(key, ent.value()))
  }

  fn sum(&self, _way: usize) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }
}

struct Boxes(SkipMap<Box<[u8]>, Box<[u8]>>);

impl Map for Boxes {
  fn name() -> String {
    "crossbeam, boxes".into()
  }

  fn new(_entries: usize) -> Self {
    Self(SkipMap::new())
  }

  fn fill(&self, keys: &Keys, part: Range<usize>, _seed: u64, _own: Own) {
    for key in keys.part(part) {
      self.0.insert(key.into(), value_of(key).as_slice().into());
    }
  }

  fn find(&self, key: &[u8]) -> Option<u64> {
    self.0.get(key).map(|ent| digest(key, ent.value()))
  }

  fn sum(&self, _way: usize) -> u64 {
    self.0.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key(), ent.value()))
    })
  }
}

/// Runs a piece of work for a while and prints a row of the table.
fn row<M: Map>(data: &Data, work: &str, ops: usize, mut run: impl FnMut() -> Duration) {
  let start = Instant::now();
  let mut took = Vec::new();
  while took.len() < 5 || start.elapsed() < Duration::from_millis(400) {
    took.push(run().as_nanos() as f64 / ops as f64);
  }
  took.sort_by(f64::total_cmp);
  println!(
    "{}\t{}\t{work}\t{}\t{:.1}\t{:.1}",
    data.name,
    data.keys.count(),
    M::name(),
    took[took.len() / 2],
    took[0]
  );
}

fn timed(f: impl FnOnce()) -> Duration {
  let start = Instant::now();
  f();
  start.elapsed()
}

fn hits<M: Map>(map: &M, data: &Data) {
  let sum = black_box(&data.hits)
    .iter()
    .map(|key| map.find(key).unwrap())
    .fold(0, u64::wrapping_add);
  assert_eq!(sum, data.sum);
}

fn misses<M: Map>(map: &M, data: &Data) {
  assert!(black_box(&data.misses)
    .iter()
    .all(|key| map.find(key).is_none()));
}

fn insert<M: Map>(data: &Data, keys: &Keys) -> Duration {
  let entries = keys.count();
  let map = M::new(entries);
  let took = timed(|| map.fill(black_box(keys), 0..entries, 1, Own::Nothing));
  assert_eq!(map.sum(0), data.sum);
  took
}

fn alone<M: Map>(data: &Data) {
  if !M::holds(data.keys.key_len) {
    return;
  }
  let entries = data.keys.count();
  row::<M>(data, "insert random", entries, || {
    insert::<M>(data, &data.keys)
  });
  row::<M>(data, "insert ordered", entries, || {
    insert::<M>(data, &data.sorted)
  });

  if M::MANY {
    for (n, work) in [
      (8, "insert random, 8 at once"),
      (16, "insert random, 16 at once"),
    ] {
      row::<M>(data, work, entries, || {
        let map = M::new(entries);
        let took = timed(|| map.fill_many(n, black_box(&data.keys)));
        map.check(data);
        took
      });
    }
  }

  let map = M::new(entries);
  map.fill(&data.keys, 0..entries, 1, Own::Nothing);
  map.check(data);
  if M::MANY {
    for (n, work) in [(8, "get hit, 8 at once"), (16, "get hit, 16 at once")] {
      row::<M>(data, work, entries, || {
        timed(|| assert_eq!(map.find_many(n, black_box(&data.hits)), data.sum))
      });
    }
  }
  row::<M>(data, "get hit", entries, || timed(|| hits(&map, data)));
  row::<M>(data, "get miss", entries, || timed(|| misses(&map, data)));
  let scans = ["scan", "scan, next fetched", "scan, two fetched"];
  for (way, work) in scans.into_iter().enumerate().take(M::SCANS) {
    row::<M>(data, work, entries, || {
      timed(|| assert_eq!(black_box(&map).sum(way), data.sum))
    });
  }

  if M::new_huge(1).is_some() {
    let new = || {
      let map = M::new_huge(entries).unwrap();
      let took = timed(|| map.fill(black_box(&data.keys), 0..entries, 1, Own::Nothing));
      (map, took)
    };
    row::<M>(data, "insert random, huge pages", entries, || new().1);
    let (map, _) = new();
    row::<M>(data, "get hit, huge pages", entries, || {
      timed(|| hits(&map, data))
    });
    row::<M>(data, "get hit, 8 at once, huge pages", entries, || {
      timed(|| assert_eq!(map.find_many(8, black_box(&data.hits)), data.sum))
    });
    row::<M>(data, "scan, huge pages", entries, || {
      timed(|| assert_eq!(black_box(&map).sum(0), data.sum))
    });
  }
}

/// Four threads go on filling a map.
fn together<M: Map>(data: &Data, own: Own) {
  if !M::holds(data.keys.key_len) {
    return;
  }
  let entries = data.keys.count();
  let work = match own {
    Own::Nothing => "4 writers",
    Own::Memory => "4 writers, own memory",
    Own::MemoryAndCount => "4 writers, own memory and count",
  };
  let sum = data.sum.wrapping_add(data.more.digest());
  row::<M>(data, work, THREADS * THREAD_INSERTS, || {
    let map = M::new(entries + THREADS * THREAD_INSERTS);
    map.fill(&data.keys, 0..entries, 1, Own::Nothing);
    let ready = Barrier::new(THREADS + 1);
    let mut start = Instant::now();
    thread::scope(|s| {
      for t in 0..THREADS {
        let (map, ready) = (&map, &ready);
        s.spawn(move || {
          let part = t * THREAD_INSERTS..(t + 1) * THREAD_INSERTS;
          ready.wait();
          map.fill(black_box(&data.more), part, t as u64 + 2, own);
        });
      }
      ready.wait();
      start = Instant::now();
    });
    let took = start.elapsed();
    assert_eq!(map.sum(0), sum);
    took
  });
}

/// Does one piece of work if this is the list that is asked for.
fn count<M: Map>(name: &str, data: &Data, work: &str, times: usize) {
  if M::name() != name || !M::holds(data.keys.key_len) {
    return;
  }
  let entries = data.keys.count();
  let map = M::new(entries);
  map.fill(&data.keys, 0..entries, 1, Own::Nothing);
  for _ in 0..times {
    match work {
      "insert" => {
        insert::<M>(data, &data.keys);
      }
      "hit" => hits(&map, data),
      "miss" => misses(&map, data),
      _ => panic!("no work {work}"),
    }
  }
}

fn name<M: Map>() {
  println!("{}", M::name());
}

/// Calls a function for every list.
macro_rules! every {
  ($f:ident($($arg:expr),*)) => {
    // What skl has now.
    $f::<List<NOTHING, ALL_BACK, 0>>($($arg),*);
    $f::<List<NOTHING, ONE_BACK, 0>>($($arg),*);
    $f::<List<NOTHING, ONE_BACK, 2>>($($arg),*);
    $f::<List<IN_NODE, ONE_BACK, 2>>($($arg),*);
    $f::<List<PREFIX, ONE_BACK, 2>>($($arg),*);
    $f::<List<CODE, ONE_BACK, 0>>($($arg),*);
    $f::<List<CODE, ONE_BACK, 2>>($($arg),*);
    $f::<List<CODE, ONE_BACK, 4>>($($arg),*);
    $f::<List<CODE, ONE_BACK_FETCHED, 2>>($($arg),*);
    $f::<List<CODE, NO_BACK, 2>>($($arg),*);
    $f::<Arrays>($($arg),*);
    $f::<Boxes>($($arg),*);
  };
}

fn main() {
  let args: Vec<String> = std::env::args().skip(1).collect();
  let args: Vec<&str> = args.iter().map(String::as_str).collect();
  match args[..] {
    ["names"] => {
      every!(name());
    }
    ["count", list, keys, work, entries, times] => {
      let keys = ["random16", "shared24"]
        .into_iter()
        .find(|name| *name == keys)
        .unwrap();
      let data = Data::new(keys, entries.parse::<usize>().unwrap(), 1);
      let times = times.parse::<usize>().unwrap();
      every!(count(list, &data, work, times));
    }
    _ => {
      let mut sizes: Vec<usize> = args.iter().map(|size| size.parse().unwrap()).collect();
      if sizes.is_empty() {
        sizes = vec![65_536, 1_048_576];
      }
      for &entries in &sizes {
        // The largest takes long.
        let large = entries > 2_000_000;
        let kinds: &[&'static str] = if large {
          &["random16"]
        } else {
          &["random16", "shared24", "random16", "shared24"]
        };
        for &keys in kinds {
          let data = Data::new(keys, entries, THREADS * THREAD_INSERTS);
          every!(alone(&data));
          together::<List<NOTHING, ALL_BACK, 0>>(&data, Own::Nothing);
          together::<List<NOTHING, ALL_BACK, 0>>(&data, Own::MemoryAndCount);
          for own in [Own::Nothing, Own::Memory, Own::MemoryAndCount] {
            together::<List<CODE, ONE_BACK, 2>>(&data, own);
          }
          together::<Arrays>(&data, Own::Nothing);
          together::<Boxes>(&data, Own::Nothing);
        }
      }
    }
  }
}
