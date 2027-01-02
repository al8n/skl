#![allow(dead_code)]

use std::{
  array,
  hint::black_box,
  sync::{
    atomic::{AtomicU64, Ordering},
    Barrier,
  },
  thread,
};

use skl::{versioned::SkipMap as VersionedSkipMap, Builder, SkipMap};

pub const KEY_LEN: usize = 16;
pub const VAL_LEN: usize = 16;
pub const SEED_DEFAULT: u64 = 0x51a7_2026_c0de_0001;

/// Portable SplitMix64 generator used for deterministic benchmark workloads.
#[derive(Debug, Clone, Copy)]
pub struct SplitMix64 {
  state: u64,
}

impl SplitMix64 {
  #[inline]
  pub const fn new(seed: u64) -> Self {
    Self { state: seed }
  }

  #[inline]
  pub fn next_u64(&mut self) -> u64 {
    self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    splitmix64(self.state)
  }

  #[inline]
  pub fn next_u32(&mut self) -> u32 {
    (self.next_u64() >> 32) as u32
  }

  #[inline]
  pub fn next_usize(&mut self, bound: usize) -> usize {
    (self.next_u64() as usize) % bound
  }
}

/// Pure bijective SplitMix64 finalizer.
#[inline]
pub const fn splitmix64(mut x: u64) -> u64 {
  x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  x ^ (x >> 31)
}

/// Sequential 16-byte key with even presence tag (`byte[8] = 0`).
#[inline]
pub const fn seq_key(index: u64) -> [u8; KEY_LEN] {
  let hi = index.to_be_bytes();
  let lo = splitmix64(index ^ 0x1111_2222_3333_4444).to_be_bytes();
  [
    hi[0], hi[1], hi[2], hi[3], hi[4], hi[5], hi[6], hi[7], 0x00, lo[1], lo[2], lo[3], lo[4],
    lo[5], lo[6], lo[7],
  ]
}

/// Deterministic unique random 16-byte key (`byte[8] = 0`).
///
/// Uniqueness holds because `splitmix64` is a bijection on `u64`.
#[inline]
pub const fn rand_key(index: u64) -> [u8; KEY_LEN] {
  let hi = splitmix64(index.wrapping_add(1)).to_be_bytes();
  let lo = splitmix64(index ^ 0x6a09_e667_f3bc_c908).to_be_bytes();
  [
    hi[0], hi[1], hi[2], hi[3], hi[4], hi[5], hi[6], hi[7], 0x00, lo[1], lo[2], lo[3], lo[4],
    lo[5], lo[6], lo[7],
  ]
}

/// Deterministic miss key that shares the 8-byte prefix of `rand_key(index)`
/// (`byte[8] = 1`) so lookups traverse to the exact leaf neighborhood before missing.
#[inline]
pub const fn rand_miss_key(index: u64) -> [u8; KEY_LEN] {
  let hi = splitmix64(index.wrapping_add(1)).to_be_bytes();
  let lo = splitmix64(index ^ 0x6a09_e667_f3bc_c908).to_be_bytes();
  [
    hi[0], hi[1], hi[2], hi[3], hi[4], hi[5], hi[6], hi[7], 0x01, lo[1], lo[2], lo[3], lo[4],
    lo[5], lo[6], lo[7],
  ]
}

/// Deterministic 16-byte value tied to `(index, version)`.
#[inline]
pub const fn value_for(index: u64, version: u64) -> [u8; VAL_LEN] {
  let mixed =
    splitmix64(index ^ version.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xbb67_ae85_84ca_a73b);
  let hi = mixed.to_be_bytes();
  let lo = splitmix64(mixed ^ 0x3c6e_f372_fe94_f82b).to_be_bytes();
  [
    hi[0], hi[1], hi[2], hi[3], hi[4], hi[5], hi[6], hi[7], lo[0], lo[1], lo[2], lo[3], lo[4],
    lo[5], lo[6], lo[7],
  ]
}

/// Deterministic fold over a byte slice.
#[inline]
pub fn fold_bytes(bytes: &[u8]) -> u64 {
  let mut h = 0xcbf2_9ce4_8422_2325_u64 ^ (bytes.len() as u64);
  for chunk in bytes.chunks(8) {
    let mut buf = [0u8; 8];
    buf[..chunk.len()].copy_from_slice(chunk);
    h = splitmix64(h ^ u64::from_le_bytes(buf));
  }
  h
}

/// Order-sensitive accumulator step for range scans.
#[inline]
pub fn fold_ordered_entry(acc: u64, key: &[u8], val: &[u8]) -> u64 {
  let entry = fold_bytes(key).rotate_left(17) ^ fold_bytes(val);
  acc.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(entry)
}

pub struct WorkloadData {
  pub seq_keys: Vec<[u8; KEY_LEN]>,
  pub rand_keys: Vec<[u8; KEY_LEN]>,
  pub miss_keys: Vec<[u8; KEY_LEN]>,
  pub values: Vec<[u8; VAL_LEN]>,
  pub hit_queries: Vec<usize>,
  pub miss_queries: Vec<usize>,
  pub range_windows: Vec<([u8; KEY_LEN], [u8; KEY_LEN])>,
}

impl WorkloadData {
  pub fn generate(
    count: usize,
    query_count: usize,
    range_count: usize,
    range_width: usize,
  ) -> Self {
    let mut seq_keys = Vec::with_capacity(count);
    let mut rand_keys = Vec::with_capacity(count);
    let mut miss_keys = Vec::with_capacity(count);
    let mut values = Vec::with_capacity(count);

    for i in 0..count {
      let idx = i as u64;
      seq_keys.push(seq_key(idx));
      rand_keys.push(rand_key(idx));
      miss_keys.push(rand_miss_key(idx));
      values.push(value_for(idx, 1));
    }

    let mut sorted_rand = rand_keys.clone();
    sorted_rand.sort_unstable();

    let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x5155_4552_5900_0001);
    let mut hit_queries = Vec::with_capacity(query_count);
    let mut miss_queries = Vec::with_capacity(query_count);
    for _ in 0..query_count {
      hit_queries.push(rng.next_usize(count));
      miss_queries.push(rng.next_usize(count));
    }

    let max_start = count.saturating_sub(range_width + 1).max(1);
    let mut range_windows = Vec::with_capacity(range_count);
    for _ in 0..range_count {
      let start = rng.next_usize(max_start);
      let end = (start + range_width).min(count - 1);
      range_windows.push((sorted_rand[start], sorted_rand[end]));
    }

    Self {
      seq_keys,
      rand_keys,
      miss_keys,
      values,
      hit_queries,
      miss_queries,
      range_windows,
    }
  }
}

/// Computes an arena capacity that comfortably fits `count` entries with headroom.
#[inline]
pub const fn arena_capacity_for(count: usize) -> u32 {
  let estimated = 4096 + count * 256;
  if estimated < 65_536 {
    65_536
  } else {
    estimated as u32
  }
}

pub fn build_skl_fixture(data: &WorkloadData) -> SkipMap {
  let map: SkipMap = Builder::new(arena_capacity_for(data.rand_keys.len()))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate SkipMap");
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert into SkipMap fixture");
  }
  map
}

/// The map of `build_skl_fixture` in a file, which goes away with this.
#[cfg(all(feature = "memmap", target_pointer_width = "64"))]
pub struct MapFile(std::path::PathBuf);

#[cfg(all(feature = "memmap", target_pointer_width = "64"))]
impl MapFile {
  /// Makes the file. Without a flush it is like one whose program was killed, and each time that
  /// somebody opens it for writing, the map is put right.
  pub fn new(data: &WorkloadData, flushed: bool) -> Self {
    let name = format!("skl-bench-{}-{flushed}", std::process::id());
    let path = std::env::temp_dir().join(name);
    let _ = std::fs::remove_file(&path);
    let builder = Builder::new(arena_capacity_for(data.rand_keys.len())).with_seed(SEED_DEFAULT);
    // SAFETY: Nobody else knows the file.
    let (map, _) = unsafe { builder.map_mut::<SkipMap>(&path) }.expect("make a file");
    for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
      map
        .insert(k.as_slice(), v.as_slice())
        .expect("insert into a file");
    }
    if flushed {
      map.flush().expect("flush a file");
    }
    Self(path)
  }

  /// Opens the file for reading.
  #[inline(never)]
  pub fn read(&self) -> u64 {
    // SAFETY: This program has written the file, and nobody writes to it meanwhile.
    let map = unsafe { Builder::new(0).map::<SkipMap>(&self.0) };
    black_box(map.expect("open a file for reading")).len() as u64
  }

  /// Opens the file for writing.
  #[inline(never)]
  pub fn write(&self) -> u64 {
    let builder = Builder::new(1 << 16);
    // SAFETY: This program has written the file, and nobody else uses it.
    let opened = unsafe { builder.map_mut::<SkipMap>(&self.0) };
    let (map, found) = opened.expect("open a file for writing");
    black_box(map).len() as u64 ^ (found as u64) << 32
  }
}

#[cfg(all(feature = "memmap", target_pointer_width = "64"))]
impl Drop for MapFile {
  fn drop(&mut self) {
    let _ = std::fs::remove_file(&self.0);
  }
}

pub fn build_mvcc_fixture(data: &WorkloadData) -> VersionedSkipMap {
  let map: VersionedSkipMap = Builder::new(arena_capacity_for(data.rand_keys.len()))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate versioned SkipMap");
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    map
      .insert(1, k.as_slice(), v.as_slice())
      .expect("insert into versioned SkipMap fixture");
  }
  map
}

pub fn run_skl_insert(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
  let map: SkipMap = Builder::new(arena_capacity_for(keys.len()))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate SkipMap");
  for (k, v) in keys.iter().zip(values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert into SkipMap");
  }
  let first = map.get(keys[0].as_slice()).expect("first key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

/// Inserts the same entries through a writer.
#[inline(never)]
pub fn run_skl_writer_insert(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
  let map: SkipMap = Builder::new(arena_capacity_for(keys.len()))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate SkipMap");
  let mut writer = map.writer();
  for (k, v) in keys.iter().zip(values.iter()) {
    writer
      .insert(k.as_slice(), v.as_slice())
      .expect("insert through a writer");
  }
  drop(writer);
  checksum_ends(&map, keys)
}

/// Inserts the same entries in batches of `size`.
#[inline(never)]
pub fn run_skl_batch_insert(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]], size: usize) -> u64 {
  let map: SkipMap = Builder::new(arena_capacity_for(keys.len()))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate SkipMap");
  for (keys, values) in keys.chunks(size).zip(values.chunks(size)) {
    let batch = keys.iter().zip(values);
    map
      .reserve(batch.map(|(k, v)| (k.as_slice(), Some(v.as_slice()))))
      .expect("reserve a batch")
      .insert();
  }
  checksum_ends(&map, keys)
}

/// What `run_skl_insert` returns.
fn checksum_ends(map: &SkipMap, keys: &[[u8; KEY_LEN]]) -> u64 {
  let [first, last] = [0, keys.len() - 1].map(|i| {
    let entry = map.get(keys[i].as_slice()).expect("the key must exist");
    fold_bytes(entry.value())
  });
  black_box((map.len() as u64) ^ first.rotate_left(11) ^ last.rotate_left(23))
}

pub fn run_skl_mvcc_insert(keys: &[[u8; KEY_LEN]], versions_per_key: u64) -> u64 {
  let total_entries = keys.len() * (versions_per_key as usize);
  let map: VersionedSkipMap = Builder::new(arena_capacity_for(total_entries))
    .with_seed(SEED_DEFAULT)
    .alloc()
    .expect("allocate versioned SkipMap");
  for ver in 1..=versions_per_key {
    for (idx, k) in keys.iter().enumerate() {
      let val = value_for(idx as u64, ver);
      map
        .insert(ver, k.as_slice(), val.as_slice())
        .expect("insert into versioned SkipMap");
    }
  }
  let latest = map
    .at(versions_per_key)
    .get(keys[0].as_slice())
    .expect("latest version must exist");
  let checksum = (map.len() as u64)
    ^ latest.version().rotate_left(7)
    ^ fold_bytes(latest.value()).rotate_left(19);
  black_box(checksum)
}

pub fn run_skl_get_hit(map: &SkipMap, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = map
      .get(data.rand_keys[idx].as_slice())
      .expect("hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.value()));
  }
  black_box(acc)
}

/// Goes through a whole map and looks whether it is damaged.
#[inline(never)]
pub fn run_skl_check(map: &SkipMap) -> u64 {
  let state = map.check().expect("nothing is damaged");
  map.len() as u64 ^ (state as u64) << 32
}

/// Looks up the keys of `run_skl_get_hit`, eight at a time.
#[inline(never)]
pub fn run_skl_get_many(map: &SkipMap, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for queries in data.hit_queries.chunks_exact(8) {
    let keys: [&[u8]; 8] = array::from_fn(|i| data.rand_keys[queries[i]].as_slice());
    for ent in map.get_many(keys) {
      let ent = ent.expect("hit query must find key");
      acc = acc.wrapping_add(fold_bytes(ent.value()));
    }
  }
  black_box(acc)
}

pub fn run_skl_mvcc_get_hit(map: &VersionedSkipMap, data: &WorkloadData) -> u64 {
  let view = map.at(1);
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = view
      .get(data.rand_keys[idx].as_slice())
      .expect("mvcc hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.value()));
  }
  black_box(acc)
}

pub fn run_skl_get_miss(map: &SkipMap, data: &WorkloadData) -> u64 {
  let mut misses = 0u64;
  for &idx in &data.miss_queries {
    if map.get(data.miss_keys[idx].as_slice()).is_none() {
      misses += 1;
    }
  }
  assert_eq!(misses as usize, data.miss_queries.len());
  black_box(misses)
}

pub fn run_skl_range_scan(map: &SkipMap, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for (lo, hi) in &data.range_windows {
    for ent in map.range(lo.as_slice()..hi.as_slice()) {
      acc = fold_ordered_entry(acc, ent.key(), ent.value());
    }
  }
  black_box(acc)
}

/// Multi-threaded 2-writer + 2-reader concurrent mix on `SkipMap`.
pub fn run_skl_concurrent_rw_mix(
  pre_keys: &[[u8; KEY_LEN]],
  pre_vals: &[[u8; VAL_LEN]],
  writer_keys: &[Vec<[u8; KEY_LEN]>],
  writer_vals: &[Vec<[u8; VAL_LEN]>],
  reader_queries: &[Vec<usize>],
) -> u64 {
  let total_writes: usize = writer_keys.iter().map(Vec::len).sum();
  let map: SkipMap = SkipMap::new(arena_capacity_for(pre_keys.len() + total_writes))
    .expect("allocate concurrent SkipMap");

  for (k, v) in pre_keys.iter().zip(pre_vals.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("preload concurrent SkipMap");
  }

  let threads = writer_keys.len() + reader_queries.len();
  let barrier = Barrier::new(threads);
  let read_acc = AtomicU64::new(0);

  thread::scope(|s| {
    for (wk, wv) in writer_keys.iter().zip(writer_vals.iter()) {
      let m = map.clone();
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          m.insert(k.as_slice(), v.as_slice())
            .expect("concurrent insert");
        }
      });
    }

    for rq in reader_queries {
      let m = map.clone();
      let b = &barrier;
      let acc_ref = &read_acc;
      s.spawn(move || {
        b.wait();
        let mut local = 0u64;
        for &idx in rq {
          let ent = m
            .get(pre_keys[idx].as_slice())
            .expect("preloaded key must remain readable");
          local = local.wrapping_add(fold_bytes(ent.value()));
        }
        acc_ref.fetch_add(local, Ordering::Relaxed);
      });
    }
  });

  let expected_len = pre_keys.len() + total_writes;
  assert_eq!(map.len(), expected_len);
  let checksum = (map.len() as u64).rotate_left(13) ^ read_acc.load(Ordering::Relaxed);
  black_box(checksum)
}

pub struct ConcurrentWriteScalingData {
  pub writer_keys: Vec<Vec<[u8; KEY_LEN]>>,
  pub writer_vals: Vec<Vec<[u8; VAL_LEN]>>,
  pub first_key: [u8; KEY_LEN],
  pub last_key: [u8; KEY_LEN],
}

impl ConcurrentWriteScalingData {
  pub fn generate(writers: usize, writes_per_writer: usize) -> Self {
    let mut writer_keys = Vec::with_capacity(writers);
    let mut writer_vals = Vec::with_capacity(writers);
    for w in 0..writers {
      let mut wk = Vec::with_capacity(writes_per_writer);
      let mut wv = Vec::with_capacity(writes_per_writer);
      let base = w * writes_per_writer;
      for i in 0..writes_per_writer {
        let idx = (base + i) as u64;
        wk.push(rand_key(idx));
        wv.push(value_for(idx, 1));
      }
      writer_keys.push(wk);
      writer_vals.push(wv);
    }
    let first_key = writer_keys[0][0];
    let last_key = writer_keys[writers - 1][writes_per_writer - 1];
    Self {
      writer_keys,
      writer_vals,
      first_key,
      last_key,
    }
  }
}

/// Multi-threaded 4-writer scaling workload using direct `SkipMap::insert`.
pub fn run_skl_concurrent_write_scaling(data: &ConcurrentWriteScalingData) -> u64 {
  let total_writes: usize = data.writer_keys.iter().map(Vec::len).sum();
  let map: SkipMap =
    SkipMap::new(arena_capacity_for(total_writes)).expect("allocate scaling SkipMap");
  let barrier = Barrier::new(data.writer_keys.len());

  thread::scope(|s| {
    for (wk, wv) in data.writer_keys.iter().zip(data.writer_vals.iter()) {
      let m = map.clone();
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          m.insert(k.as_slice(), v.as_slice())
            .expect("concurrent scaling insert");
        }
      });
    }
  });

  assert_eq!(map.len(), total_writes);
  let first = map
    .get(data.first_key.as_slice())
    .expect("first scaling key must exist");
  let last = map
    .get(data.last_key.as_slice())
    .expect("last scaling key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

/// Multi-threaded 2-writer + 2-reader concurrent MVCC mix.
pub fn run_skl_mvcc_concurrent_rw_mix(
  pre_keys: &[[u8; KEY_LEN]],
  pre_vals: &[[u8; VAL_LEN]],
  writer_keys: &[Vec<[u8; KEY_LEN]>],
  writer_vals: &[Vec<[u8; VAL_LEN]>],
  reader_queries: &[Vec<usize>],
) -> u64 {
  let total_writes: usize = writer_keys.iter().map(Vec::len).sum();
  let map: VersionedSkipMap =
    VersionedSkipMap::new(arena_capacity_for(pre_keys.len() + total_writes))
      .expect("allocate concurrent versioned SkipMap");

  for (k, v) in pre_keys.iter().zip(pre_vals.iter()) {
    map
      .insert(1, k.as_slice(), v.as_slice())
      .expect("preload concurrent versioned SkipMap");
  }

  let threads = writer_keys.len() + reader_queries.len();
  let barrier = Barrier::new(threads);
  let read_acc = AtomicU64::new(0);

  thread::scope(|s| {
    for (tid, (wk, wv)) in writer_keys.iter().zip(writer_vals.iter()).enumerate() {
      let m = map.clone();
      let b = &barrier;
      let base_ver = 2 + (tid as u64) * 100_000;
      s.spawn(move || {
        b.wait();
        for (i, (k, v)) in wk.iter().zip(wv.iter()).enumerate() {
          m.insert(base_ver + i as u64, k.as_slice(), v.as_slice())
            .expect("concurrent mvcc insert");
        }
      });
    }

    for rq in reader_queries {
      let m = map.clone();
      let b = &barrier;
      let acc_ref = &read_acc;
      s.spawn(move || {
        b.wait();
        let view = m.at(1);
        let mut local = 0u64;
        for &idx in rq {
          let ent = view
            .get(pre_keys[idx].as_slice())
            .expect("preloaded mvcc key must remain readable at version 1");
          local = local.wrapping_add(fold_bytes(ent.value()));
        }
        acc_ref.fetch_add(local, Ordering::Relaxed);
      });
    }
  });

  let expected_len = pre_keys.len() + total_writes;
  assert_eq!(map.len(), expected_len);
  let checksum = (map.len() as u64).rotate_left(13) ^ read_acc.load(Ordering::Relaxed);
  black_box(checksum)
}

pub struct ConcurrentData {
  pub pre_keys: Vec<[u8; KEY_LEN]>,
  pub pre_vals: Vec<[u8; VAL_LEN]>,
  pub writer_keys: Vec<Vec<[u8; KEY_LEN]>>,
  pub writer_vals: Vec<Vec<[u8; VAL_LEN]>>,
  pub reader_queries: Vec<Vec<usize>>,
}

impl ConcurrentData {
  pub fn generate(pre_count: usize, writes_per_writer: usize, reads_per_reader: usize) -> Self {
    let mut pre_keys = Vec::with_capacity(pre_count);
    let mut pre_vals = Vec::with_capacity(pre_count);
    for i in 0..pre_count {
      pre_keys.push(rand_key(i as u64));
      pre_vals.push(value_for(i as u64, 1));
    }

    let mut writer_keys = Vec::with_capacity(2);
    let mut writer_vals = Vec::with_capacity(2);
    for w in 0..2usize {
      let mut wk = Vec::with_capacity(writes_per_writer);
      let mut wv = Vec::with_capacity(writes_per_writer);
      let offset = pre_count + w * writes_per_writer;
      for i in 0..writes_per_writer {
        let idx = (offset + i) as u64;
        wk.push(rand_key(idx));
        wv.push(value_for(idx, 2 + w as u64));
      }
      writer_keys.push(wk);
      writer_vals.push(wv);
    }

    let mut reader_queries = Vec::with_capacity(2);
    for r in 0..2u64 {
      let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x5245_4144_0000_0000 ^ (r + 1));
      let mut rq = Vec::with_capacity(reads_per_reader);
      for _ in 0..reads_per_reader {
        rq.push(rng.next_usize(pre_count));
      }
      reader_queries.push(rq);
    }

    Self {
      pre_keys,
      pre_vals,
      writer_keys,
      writer_vals,
      reader_queries,
    }
  }
}
