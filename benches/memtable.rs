//! The work of a memtable at the sizes of a memtable, for `skl` and for other ordered maps.
//!
//! 2,048 entries fit into the caches of one core and 65,536 into the last one that cores share.
//! From about a million on, a search waits for memory at every step. That size takes minutes, so
//! it runs only when it is asked for: `SKL_BENCH_ENTRIES="65536 1048576"`.
//!
//! A row is named `<work>/<keys>/<entries>/<map>`. Every result is checked against the sorted
//! keys, so no map is fast because it leaves something out. A map with an arena gets new memory
//! each time, as a memtable does, and so the page faults are part of its inserts.

mod common;

use std::{
  array,
  collections::BTreeMap,
  hint::black_box,
  ops::{Bound, Range},
  sync::Barrier,
  thread,
  time::{Duration, Instant},
};

use common::{splitmix64, SplitMix64};
use criterion::{measurement::WallTime, BenchmarkGroup, Criterion, Throughput};
use crossbeam_skiplist::SkipMap as CrossbeamMap;
use parking_lot::RwLock;
use skl::{versioned::SkipMap as VersionedMap, SkipMap};

const VALUE_LEN: usize = 16;
/// Range scans in one measurement, and the entries that each of them returns.
const SCANS: usize = 256;
const SCAN_LEN: usize = 64;
const SHORT_LEN: usize = 10;
const WRITERS: usize = 4;
const READERS: usize = 3;
/// Enough that a thread runs much longer than it takes to start one.
const THREAD_INSERTS: usize = 131_072;
/// An insert takes about as long as two lookups, so that all threads end at about the same time.
const THREAD_LOOKUPS: usize = 2 * THREAD_INSERTS;

/// Keys of one length, one behind the other, so that a loop over them does not wait for memory.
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

  fn get(&self, i: usize) -> &[u8] {
    &self.bytes[i * self.key_len..][..self.key_len]
  }

  fn iter(&self) -> impl Iterator<Item = &[u8]> + Clone {
    self.bytes.chunks_exact(self.key_len)
  }

  fn part(&self, part: Range<usize>) -> impl Iterator<Item = &[u8]> + Clone {
    self.bytes[part.start * self.key_len..part.end * self.key_len].chunks_exact(self.key_len)
  }

  /// What a reader gets who adds up the digests of the entries with these keys.
  fn digest(&self, part: Range<usize>) -> u64 {
    self.part(part).fold(0, |sum: u64, key| {
      sum.wrapping_add(digest(key, &value_of(key)))
    })
  }

  /// What a reader gets who walks these entries of sorted keys from the last to the first.
  fn digest_back(&self, part: Range<usize>) -> u64 {
    part.rev().fold(0, |sum, i| {
      let key = self.get(i);
      add_back(sum, digest(key, &value_of(key)))
    })
  }
}

/// Reads a little of the key and of the value.
#[inline]
fn digest(key: &[u8], value: &[u8]) -> u64 {
  u64::from(key[0]) + u64::from_le_bytes(value[..8].try_into().unwrap()) / 2
}

/// The value of an entry follows from its key.
#[inline]
fn value_of(key: &[u8]) -> [u8; VALUE_LEN] {
  let last = u64::from_be_bytes(key[key.len() - 8..].try_into().unwrap());
  let mut value = [0; VALUE_LEN];
  value[..8].copy_from_slice(&splitmix64(last).to_le_bytes());
  value[8..].copy_from_slice(&last.to_le_bytes());
  value
}

/// Makes a key out of its number. Different numbers give different keys.
type MakeKey = fn(u64) -> Vec<u8>;

/// 16 random bytes.
fn random16(i: u64) -> Vec<u8> {
  [i + 1, i ^ 0x6a09_e667_f3bc_c908]
    .into_iter()
    .flat_map(|part| splitmix64(part).to_be_bytes())
    .collect()
}

/// 32 bytes. A thousand keys in a row have the first 24 in common.
fn shared24(i: u64) -> Vec<u8> {
  let group = i / 1_000;
  [3 * group + 1, 3 * group + 2, 3 * group + 3, i + 1]
    .into_iter()
    .flat_map(|part| splitmix64(part).to_be_bytes())
    .collect()
}

/// 17 bytes: `user:` followed by twelve even decimal digits so flipping the low bit yields an
/// adjacent missing key.
fn user(i: u64) -> Vec<u8> {
  format!("user:{:012}", 2 * i).into_bytes()
}

struct Data {
  /// The name of this kind of keys.
  name: &'static str,
  /// The keys of the map in random order.
  keys: Keys,
  sorted: Keys,
  /// The keys of the map in another random order.
  hits: Keys,
  /// Keys that the map does not have. Each is next to one that it has, so that a search for it
  /// goes all the way down and compares all bytes.
  misses: Keys,
  /// More keys in random order. The map does not have them.
  more: Keys,
}

impl Data {
  fn new(name: &'static str, make: MakeKey, entries: usize) -> Self {
    let mut rng = SplitMix64::new(0x6d65_6d74_6162_6c65);
    let mut shuffled = |numbers: Range<usize>| {
      let mut numbers: Vec<usize> = numbers.collect();
      for i in (1..numbers.len()).rev() {
        numbers.swap(i, rng.next_usize(i + 1));
      }
      numbers.into_iter().map(move |i| make(i as u64))
    };

    let mut sorted: Vec<_> = (0..entries as u64).map(make).collect();
    sorted.sort_unstable();
    Self {
      name,
      keys: Keys::new(shuffled(0..entries)),
      sorted: Keys::new(sorted.into_iter()),
      hits: Keys::new(shuffled(0..entries)),
      misses: Keys::new(shuffled(0..entries).map(|mut key| {
        *key.last_mut().unwrap() ^= 1;
        key
      })),
      more: Keys::new(shuffled(entries..entries + WRITERS * THREAD_INSERTS)),
    }
  }

  fn entries(&self) -> usize {
    self.keys.count()
  }
}

/// An ordered map. The rows with threads ask that it is `Sync` as well.
trait Table: Sized {
  const NAME: &'static str;
  /// Another table is the same map and has the rows that only read.
  const ONLY_WRITES: bool = false;
  /// The map takes one writer at a time, through `&mut`, and has no row with threads that write.
  const ONE_WRITER: bool = false;

  fn holds(_key_len: usize) -> bool {
    true
  }

  /// An empty map with room for `entries`.
  fn new(entries: usize) -> Self;

  fn insert(&self, key: &[u8], value: &[u8]);

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    for key in keys.part(part) {
      self.insert(key, &value_of(key));
    }
  }

  /// Fills a map that no other thread has yet.
  fn load(&mut self, keys: &Keys, part: Range<usize>) {
    self.insert_all(keys, part);
  }

  fn get(&self, key: &[u8]) -> Option<u64>;

  /// The lookups of one thread. A map that a thread needs a handle of its own for makes it here.
  fn reader(&self) -> impl Fn(&[u8]) -> Option<u64> + '_ {
    move |key: &[u8]| self.get(key)
  }

  /// The digest of all entries.
  fn scan(&self) -> u64;

  /// The digest of the entries from `from` on, as far as before `to`.
  fn range(&self, from: &[u8], to: &[u8]) -> u64;

  /// The digest of the same entries, walked from the last to the first. Both bounds are keys of
  /// the map.
  fn range_back(&self, from: &[u8], to: &[u8]) -> u64;
}

/// Adds up the digests of the entries that an iterator returns.
macro_rules! digest_all {
  ($entries:expr, $key:ident, $value:ident) => {
    $entries.fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.$key(), ent.$value()))
    })
  };
}

/// Adds the digest of one entry of a walk backwards. The order counts, so that a walk forwards
/// does not pass for one.
#[inline]
fn add_back(sum: u64, entry: u64) -> u64 {
  sum.rotate_left(1).wrapping_add(entry)
}

/// Adds up the digests of the entries that an iterator returns, from its back.
macro_rules! digest_back {
  ($entries:expr, $key:ident, $value:ident) => {
    $entries.rev().fold(0, |sum, ent| {
      add_back(sum, digest(ent.$key(), ent.$value()))
    })
  };
}

/// Room for entries with keys of 32 bytes, and for the rest of the chunks of four writers.
fn arena_size(entries: usize) -> u32 {
  (entries * 128 + (1 << 20)).try_into().unwrap()
}

struct Skl(SkipMap);

impl Table for Skl {
  const NAME: &'static str = "skl";

  fn new(entries: usize) -> Self {
    Self(SkipMap::new(arena_size(entries)).unwrap())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    digest_all!(self.0.range(from..to), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    digest_back!(self.0.range(from..to), key, value)
  }
}

/// The same map. Each thread inserts through a writer of its own.
struct SklWriter(Skl);

impl Table for SklWriter {
  const NAME: &'static str = "skl_writer";
  const ONLY_WRITES: bool = true;

  fn new(entries: usize) -> Self {
    Self(Skl::new(entries))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value);
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let mut writer = self.0 .0.writer();
    for key in keys.part(part) {
      writer.insert(key, &value_of(key)).unwrap();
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

/// Written at one version and read at a later one, as from a snapshot.
struct SklVersions(VersionedMap);

impl Table for SklVersions {
  const NAME: &'static str = "skl_mvcc";

  fn new(entries: usize) -> Self {
    Self(VersionedMap::new(arena_size(entries)).unwrap())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(1, key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.at(2).get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.at(2).iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    digest_all!(self.0.at(2).range(from..to), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    digest_back!(self.0.at(2).range(from..to), key, value)
  }
}

/// Keys and values lie in the nodes, and the compiler knows how long they are.
struct CrossbeamArray(CrossbeamMap<[u8; 16], [u8; VALUE_LEN]>);

impl Table for CrossbeamArray {
  const NAME: &'static str = "crossbeam_array";

  fn holds(key_len: usize) -> bool {
    key_len == 16
  }

  fn new(_entries: usize) -> Self {
    Self(CrossbeamMap::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let (key, value) = (key.try_into().unwrap(), value.try_into().unwrap());
    self.0.insert(key, value);
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let key: &[u8; 16] = key.try_into().unwrap();
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let from: &[u8; 16] = from.try_into().unwrap();
    let to: &[u8; 16] = to.try_into().unwrap();
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_all!(self.0.range::<[u8; 16], _>(range), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let from: &[u8; 16] = from.try_into().unwrap();
    let to: &[u8; 16] = to.try_into().unwrap();
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_back!(self.0.range::<[u8; 16], _>(range), key, value)
  }
}

/// Keys and values of any length, as the maps with an arena have them.
struct CrossbeamBoxed(CrossbeamMap<Box<[u8]>, Box<[u8]>>);

impl Table for CrossbeamBoxed {
  const NAME: &'static str = "crossbeam_boxed";

  fn new(_entries: usize) -> Self {
    Self(CrossbeamMap::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key.into(), value.into());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_all!(self.0.range::<[u8], _>(range), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    digest_back!(self.0.range::<[u8], _>(range), key, value)
  }
}

/// Another list with an arena and offsets. It descends from the same list in Go as `skl` does.
struct ArenaSkiplist(arenaskiplist::SkipList);

impl Table for ArenaSkiplist {
  const NAME: &'static str = "arenaskiplist";

  fn new(entries: usize) -> Self {
    let arena = arenaskiplist::Arena::with_capacity(arena_size(entries) as usize);
    Self(arenaskiplist::SkipList::new(arena))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value).unwrap();
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let ent = self.0.get(key)?;
    Some(digest(ent.key(), ent.value()))
  }

  fn scan(&self) -> u64 {
    digest_all!(self.0.iter(), key, value)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    digest_all!(self.0.range(from..to), key, value)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    // `range(from..to).rev()` starts at the end of the list and steps back to `to` one entry at
    // a time, so seek to `to` and step back from there.
    let mut entries = self.0.iter();
    entries.seek_ge(to);
    entries.prev();
    let mut sum = 0;
    while let Some(ent) = entries.current() {
      if ent.key() < from {
        break;
      }
      sum = add_back(sum, digest(ent.key(), ent.value()));
      entries.prev();
    }
    sum
  }
}

/// The same list. A thread inserts through an inserter of its own, which remembers where the last
/// entry went.
struct ArenaSkiplistInserter(ArenaSkiplist);

impl Table for ArenaSkiplistInserter {
  const NAME: &'static str = "arenaskiplist_inserter";
  const ONLY_WRITES: bool = true;

  fn new(entries: usize) -> Self {
    Self(ArenaSkiplist::new(entries))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.insert(key, value);
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let list = &self.0 .0;
    let mut inserter = arenaskiplist::Inserter::new();
    for key in keys.part(part) {
      list
        .insert_with_inserter(key, &value_of(key), &mut inserter)
        .unwrap();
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

/// The standard library map behind a read-write lock.
struct Locked(RwLock<BTreeMap<Box<[u8]>, Box<[u8]>>>);

impl Table for Locked {
  const NAME: &'static str = "btreemap_rwlock";

  fn new(_entries: usize) -> Self {
    Self(RwLock::new(BTreeMap::new()))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.write().insert(key.into(), value.into());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let map = self.0.read();
    let value = map.get(key)?;
    Some(digest(key, value))
  }

  fn scan(&self) -> u64 {
    let map = self.0.read();
    let sum = map.iter().fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key, value))
    });
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.read();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let sum = map
      .range::<[u8], _>(range)
      .fold(0, |sum: u64, (key, value)| {
        sum.wrapping_add(digest(key, value))
      });
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.read();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = map.range::<[u8], _>(range).rev();
    let sum = entries.fold(0, |sum, (key, value)| add_back(sum, digest(key, value)));
    sum
  }
}

#[path = "memtable/list.rs"]
mod list;
#[path = "memtable/options.rs"]
mod options;
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[path = "memtable/others.rs"]
mod others;
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[path = "memtable/surreal.rs"]
mod surreal;

struct Bench<'c> {
  criterion: &'c mut Criterion,
  data: &'c Data,
}

impl Bench<'_> {
  fn row(
    &mut self,
    work: &str,
    elements: usize,
    f: impl FnOnce(&mut BenchmarkGroup<'_, WallTime>),
  ) {
    let name = format!("{work}/{}/{}", self.data.name, self.data.entries());
    let mut group = self.criterion.benchmark_group(name);
    group.sample_size(10);
    group.throughput(Throughput::Elements(elements as u64));
    f(&mut group);
    group.finish();
  }

  /// One thread fills an empty map.
  fn insert<T: Table>(&mut self) {
    let data = self.data;
    let entries = data.entries();
    let wanted = data.keys.digest(0..entries);
    for (work, keys) in [
      ("insert_random", &data.keys),
      ("insert_ordered", &data.sorted),
    ] {
      self.row(work, entries, |group| {
        group.bench_function(T::NAME, |b| {
          b.iter_custom(|iters| {
            let mut took = Duration::ZERO;
            for _ in 0..iters {
              let mut map = T::new(entries);
              let start = Instant::now();
              map.load(black_box(keys), 0..entries);
              took += start.elapsed();
              assert_eq!(map.scan(), wanted);
            }
            took
          })
        });
      });
    }
  }

  fn read<T: Table>(&mut self) {
    if T::ONLY_WRITES {
      return;
    }
    let data = self.data;
    let entries = data.entries();
    let mut map = T::new(entries);
    map.load(&data.keys, 0..entries);

    let wanted = data.keys.digest(0..entries);
    let get = map.reader();
    self.row("get_hit", entries, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let found = black_box(&data.hits)
            .iter()
            .map(|key| get(key).unwrap())
            .fold(0, u64::wrapping_add);
          assert_eq!(found, wanted);
        })
      });
    });
    self.row("get_miss", entries, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let mut keys = black_box(&data.misses).iter();
          assert!(keys.all(|key| get(key).is_none()));
        })
      });
    });
    self.row("scan", entries, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| assert_eq!(black_box(&map).scan(), wanted))
      });
    });

    let mut rng = SplitMix64::new(0x7363_616e);
    let scans: Vec<usize> = (0..SCANS)
      .map(|_| rng.next_usize(entries - SCAN_LEN))
      .collect();
    let wanted = scans
      .iter()
      .map(|&first| data.sorted.digest(first..first + SCAN_LEN))
      .fold(0, u64::wrapping_add);
    self.row("range", SCANS * SCAN_LEN, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let found = black_box(&scans)
            .iter()
            .map(|&first| {
              let (from, to) = (data.sorted.get(first), data.sorted.get(first + SCAN_LEN));
              map.range(from, to)
            })
            .fold(0, u64::wrapping_add);
          assert_eq!(found, wanted);
        })
      });
    });

    // The same ranges, walked from their ends.
    let wanted = scans
      .iter()
      .map(|&first| data.sorted.digest_back(first..first + SCAN_LEN))
      .fold(0, u64::wrapping_add);
    self.row("scan_back", SCANS * SCAN_LEN, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let found = black_box(&scans)
            .iter()
            .map(|&first| {
              let (from, to) = (data.sorted.get(first), data.sorted.get(first + SCAN_LEN));
              map.range_back(from, to)
            })
            .fold(0, u64::wrapping_add);
          assert_eq!(found, wanted);
        })
      });
    });

    // Near the front: a scan that does not stop at its end has the longest way to go from there.
    let (from, to) = (data.sorted.get(5), data.sorted.get(5 + SHORT_LEN));
    let wanted = data.sorted.digest(5..5 + SHORT_LEN);
    self.row("range_short", SHORT_LEN, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| assert_eq!(map.range(black_box(from), black_box(to)), wanted))
      });
    });
  }

  /// Looks the same keys up as `read` does, eight at a time. No other map has such a call.
  fn read_many(&mut self) {
    const NAME: &str = "skl_get_many";
    const AT_ONCE: usize = 8;
    if !chosen(NAME) {
      return;
    }
    let data = self.data;
    let entries = data.entries();
    let mut map = Skl::new(entries);
    map.load(&data.keys, 0..entries);

    // How many of the keys are there, and the digest of their entries.
    let look_up = |keys: &Keys| {
      let key_len = keys.key_len;
      let mut found = 0;
      let mut sum = 0u64;
      let mut add = |digest: u64| {
        found += 1;
        sum = sum.wrapping_add(digest);
      };
      let mut groups = keys.bytes.chunks_exact(AT_ONCE * key_len);
      for group in &mut groups {
        let keys: [&[u8]; AT_ONCE] = array::from_fn(|i| &group[i * key_len..][..key_len]);
        let entries = map.0.get_many(keys).into_iter().flatten();
        entries.for_each(|ent| add(digest(ent.key(), ent.value())));
      }
      let rest = groups.remainder().chunks_exact(key_len);
      rest.filter_map(|key| map.get(key)).for_each(add);
      (found, sum)
    };
    let wanted = data.keys.digest(0..entries);
    for (work, keys, wanted) in [
      ("get_hit", &data.hits, (entries, wanted)),
      ("get_miss", &data.misses, (0, 0)),
    ] {
      self.row(work, entries, |group| {
        group.bench_function(NAME, |b| {
          b.iter(|| assert_eq!(look_up(black_box(keys)), wanted))
        });
      });
    }
  }

  /// Four threads go on filling the map.
  fn write_together<T: Table + Sync>(&mut self) {
    if T::ONE_WRITER {
      return;
    }
    let data = self.data;
    let entries = data.entries();
    let inserts = WRITERS * THREAD_INSERTS;
    let wanted = data
      .keys
      .digest(0..entries)
      .wrapping_add(data.more.digest(0..inserts));
    self.row("write_4_threads", inserts, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter_custom(|iters| {
          let mut took = Duration::ZERO;
          for _ in 0..iters {
            let mut map = T::new(entries + inserts);
            map.load(&data.keys, 0..entries);
            took += time_threads(WRITERS, |t| {
              map.insert_all(
                black_box(&data.more),
                t * THREAD_INSERTS..(t + 1) * THREAD_INSERTS,
              );
            });
            assert_eq!(map.scan(), wanted);
          }
          took
        })
      });
    });
  }

  /// One thread goes on filling the map, and three look up what was there before.
  fn write_and_read<T: Table + Sync>(&mut self) {
    if T::ONE_WRITER {
      return;
    }
    let data = self.data;
    let entries = data.entries();
    let work = THREAD_INSERTS + READERS * THREAD_LOOKUPS;
    self.row("write_1_read_3_threads", work, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter_custom(|iters| {
          let mut took = Duration::ZERO;
          for _ in 0..iters {
            let mut map = T::new(entries + THREAD_INSERTS);
            map.load(&data.keys, 0..entries);
            took += time_threads(1 + READERS, |t| {
              if t == READERS {
                return map.insert_all(black_box(&data.more), 0..THREAD_INSERTS);
              }
              let keys = black_box(&data.hits).iter().cycle();
              let keys = keys.skip(t * entries / READERS).take(THREAD_LOOKUPS);
              let get = map.reader();
              black_box(keys.fold(0, |sum: u64, key| sum.wrapping_add(get(key).unwrap())));
            });
          }
          took
        })
      });
    });
  }
  /// Runs the targeted rows for `skl_with`, `skl_by`, and `skl_ttl`.
  fn option_rows<T: Table>(&mut self, insert_random: bool, get_miss: Option<&Keys>) {
    if !T::holds(self.data.keys.key_len) || !chosen(T::NAME) {
      return;
    }
    let data = self.data;
    let entries = data.entries();
    let wanted = data.keys.digest(0..entries);

    if insert_random {
      self.row("insert_random", entries, |group| {
        group.bench_function(T::NAME, |b| {
          b.iter_custom(|iters| {
            let mut took = Duration::ZERO;
            for _ in 0..iters {
              let mut map = T::new(entries);
              let start = Instant::now();
              map.load(black_box(&data.keys), 0..entries);
              took += start.elapsed();
              assert_eq!(map.scan(), wanted);
            }
            took
          })
        });
      });
    }

    let mut map = T::new(entries);
    map.load(&data.keys, 0..entries);
    let get = map.reader();

    self.row("get_hit", entries, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let found = black_box(&data.hits)
            .iter()
            .map(|key| get(key).unwrap())
            .fold(0, u64::wrapping_add);
          assert_eq!(found, wanted);
        })
      });
    });

    if let Some(misses) = get_miss {
      self.row("get_miss", entries, |group| {
        group.bench_function(T::NAME, |b| {
          b.iter(|| {
            let mut keys = black_box(misses).iter();
            assert!(keys.all(|key| get(key).is_none()));
          })
        });
      });
    }

    self.row("scan", entries, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| assert_eq!(black_box(&map).scan(), wanted))
      });
    });

    let mut rng = SplitMix64::new(0x7363_616e);
    let scans: Vec<usize> = (0..SCANS)
      .map(|_| rng.next_usize(entries - SCAN_LEN))
      .collect();
    let wanted_back = scans
      .iter()
      .map(|&first| data.sorted.digest_back(first..first + SCAN_LEN))
      .fold(0, u64::wrapping_add);
    self.row("scan_back", SCANS * SCAN_LEN, |group| {
      group.bench_function(T::NAME, |b| {
        b.iter(|| {
          let found = black_box(&scans)
            .iter()
            .map(|&first| {
              let (from, to) = (data.sorted.get(first), data.sorted.get(first + SCAN_LEN));
              map.range_back(from, to)
            })
            .fold(0, u64::wrapping_add);
          assert_eq!(found, wanted_back);
        })
      });
    });
  }
}

/// The time from when all threads are ready until the last one is done.
fn time_threads(threads: usize, run: impl Fn(usize) + Sync) -> Duration {
  let ready = Barrier::new(threads + 1);
  let (ready, run) = (&ready, &run);
  let mut start = Instant::now();
  thread::scope(|s| {
    for t in 0..threads {
      s.spawn(move || {
        ready.wait();
        run(t);
      });
    }
    ready.wait();
    start = Instant::now();
  });
  start.elapsed()
}

fn sizes() -> Vec<usize> {
  let sizes = std::env::var("SKL_BENCH_ENTRIES").unwrap_or_default();
  let mut sizes: Vec<usize> = sizes
    .split_whitespace()
    .map(|size| {
      size
        .parse()
        .expect("SKL_BENCH_ENTRIES has a list of numbers")
    })
    .collect();
  if sizes.is_empty() {
    sizes = vec![2_048, 65_536];
  }
  assert!(sizes.iter().all(|&size| size >= 1_000), "too few entries");
  sizes
}

use list::SklListWriter;
use options::{SklBy, SklTtl, SklWith};
type SklList = list::SklList<false>;
type SklListVersions = list::SklList<true>;

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
use others::{ConcurrentMapTable, IradixUnsync, Masstree, Scc};
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
use surreal::{Artmap, ArtmapInserter, ArtmapVersions, Ferntree, Vart};

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
type IradixSync = others::IradixSync<1>;
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
type IradixSync64 = others::IradixSync<64>;

/// Whether `SKL_BENCH_MAPS`, a list of names, has this name. If it has none, it has every map.
fn chosen(name: &str) -> bool {
  let names = std::env::var("SKL_BENCH_MAPS").unwrap_or_default();
  names.trim().is_empty() || names.split_whitespace().any(|chosen| chosen == name)
}

/// Calls a method of `Bench` for every map that can hold the keys.
macro_rules! every_table {
  ($bench:ident.$method:ident) => {
    every_table!($bench.$method: Skl, SklWriter, SklVersions);
    every_table!($bench.$method: SklList, SklListWriter, SklListVersions);
    every_table!($bench.$method: CrossbeamArray, CrossbeamBoxed);
    every_table!($bench.$method: ArenaSkiplist, ArenaSkiplistInserter, Locked);
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    every_table!($bench.$method: Ferntree, Artmap, ArtmapVersions, ArtmapInserter, Vart);
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    every_table!($bench.$method: Scc, Masstree, ConcurrentMapTable);
  };
  ($bench:ident.$method:ident: $($table:ident),+) => {$(
    if $table::holds($bench.data.keys.key_len) && chosen($table::NAME) {
      $bench.$method::<$table>();
    }
  )+};
}

fn main() {
  let mut criterion = Criterion::default().configure_from_args();
  for entries in sizes() {
    for (name, make) in [
      ("random16", random16 as MakeKey),
      ("shared24", shared24 as MakeKey),
      ("user", user as MakeKey),
    ] {
      let data = Data::new(name, make, entries);
      let mut bench = Bench {
        criterion: &mut criterion,
        data: &data,
      };
      every_table!(bench.insert);
      every_table!(bench.read);
      bench.read_many();
      every_table!(bench.write_together);
      every_table!(bench.write_and_read);
      #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
      {
        // It is not `Sync`, and has only the rows with one thread.
        every_table!(bench.insert: IradixUnsync);
        every_table!(bench.read: IradixUnsync);
        // These publish for readers, and have only the row with readers beside the writer.
        every_table!(bench.write_and_read: IradixSync, IradixSync64);
      }
      // `skl_with` equates keys by their first 8 bytes, so its miss keys flip byte 7.
      let misses_first8 = Keys::new(data.hits.iter().map(|key| {
        let mut miss = key.to_vec();
        miss[7] ^= 1;
        miss
      }));
      bench.option_rows::<SklWith>(false, Some(&misses_first8));
      bench.option_rows::<SklBy>(true, Some(&data.misses));
      bench.option_rows::<SklTtl>(true, None);
    }
  }
  criterion.final_summary();
}
