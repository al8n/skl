#![allow(dead_code)]

use std::{
  hint::black_box,
  sync::{
    atomic::{AtomicU64, Ordering},
    Barrier,
  },
  thread,
};

use skl::{
  dynamic::{
    unique::{sync::SkipMap as DynamicSkipMap, Map as DynamicMap},
    Builder as DynamicBuilder,
  },
  generic::{
    multiple_version::{sync::SkipMap as MvccSkipMap, Map as MvccMap},
    unique::{sync::SkipMap as GenericSkipMap, Map as GenericMap},
    Ascend, Builder as GenericBuilder,
  },
  options::{CompressionPolicy, Freelist},
  Height, KeyBuilder, VacantBuffer, ValueBuilder,
};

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

/// Precomputed 1/e skiplist tower probabilities for deterministic read fixtures.
const PROBABILITIES: [u32; 32] = {
  const P: f64 = 1.0 / core::f64::consts::E;
  let mut table = [0u32; 32];
  let mut p = 1.0_f64;
  let mut i = 0;
  while i < 32 {
    table[i] = ((u32::MAX as f64) * p) as u32;
    p *= P;
    i += 1;
  }
  table
};

/// Generates a deterministic skiplist height so read fixtures share identical
/// tower shapes across base and head builds.
#[inline]
pub fn deterministic_height(rng: &mut SplitMix64, max_height: u8) -> Height {
  let rnd = rng.next_u32();
  let mut h = 1usize;
  let limit = max_height as usize;
  while h < limit && rnd <= PROBABILITIES[h] {
    h += 1;
  }
  Height::from_u8_unchecked(h as u8)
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

/// Shared-prefix variable-length keys (16 and 20 bytes) arranged in even/odd
/// pairs where each odd key is an exact prefix of its paired even key.
pub fn build_prefix_keys(count: usize) -> Vec<Vec<u8>> {
  let mut keys = Vec::with_capacity(count);
  for i in 0..count {
    let pair = (i / 2) as u64;
    let bucket = (splitmix64(pair ^ 0x5052_4546_4958_0001) % ((count as u64 / 8).max(1))) as u32;
    let suffix = splitmix64(pair ^ 0xa54f_f53a_5f1d_36f1);
    let mut k = Vec::with_capacity(20);
    k.extend_from_slice(b"pfx/");
    k.extend_from_slice(&bucket.to_be_bytes());
    k.extend_from_slice(&suffix.to_be_bytes());
    if i % 2 == 0 {
      k.extend_from_slice(&(i as u32).to_be_bytes());
    }
    keys.push(k);
  }
  keys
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

pub fn build_generic_unique_fixture(data: &WorkloadData) -> GenericSkipMap<[u8], [u8]> {
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(data.rand_keys.len()))
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate generic SkipMap fixture");
  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x4845_4947_4854_0001);
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(h, k.as_slice(), v.as_slice())
      .expect("insert into generic fixture");
  }
  map
}

pub fn build_dynamic_unique_fixture(data: &WorkloadData) -> DynamicSkipMap {
  let map = DynamicBuilder::new()
    .with_capacity(arena_capacity_for(data.rand_keys.len()))
    .alloc::<DynamicSkipMap>()
    .expect("allocate dynamic SkipMap fixture");
  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x4845_4947_4854_0001);
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(h, k.as_slice(), v.as_slice())
      .expect("insert into dynamic fixture");
  }
  map
}

pub fn build_mvcc_fixture(data: &WorkloadData) -> MvccSkipMap<[u8], [u8]> {
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(data.rand_keys.len()))
    .alloc::<MvccSkipMap<[u8], [u8]>>()
    .expect("allocate mvcc SkipMap fixture");
  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x4845_4947_4854_0002);
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(1, h, k.as_slice(), v.as_slice())
      .expect("insert into mvcc fixture");
  }
  map
}

pub fn run_skl_generic_insert(
  keys: &[[u8; KEY_LEN]],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate generic SkipMap");
  for (k, v) in keys.iter().zip(values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert into generic SkipMap");
  }
  let first = map.get(keys[0].as_slice()).expect("first key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

pub fn run_skl_generic_writer_insert(
  keys: &[[u8; KEY_LEN]],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate generic SkipMap");
  let mut writer = map.writer().expect("create generic writer");
  for (k, v) in keys.iter().zip(values.iter()) {
    writer
      .insert(k.as_slice(), v.as_slice())
      .expect("writer insert into generic SkipMap");
  }
  writer.flush();
  let first = map.get(keys[0].as_slice()).expect("first key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

pub fn run_skl_generic_prefix_insert(
  keys: &[Vec<u8>],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate generic SkipMap");
  for (k, v) in keys.iter().zip(values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert prefix key into generic SkipMap");
  }
  let first = map
    .get(keys[0].as_slice())
    .expect("first prefix key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last prefix key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

pub fn run_skl_dynamic_insert(
  keys: &[[u8; KEY_LEN]],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = DynamicBuilder::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<DynamicSkipMap>()
    .expect("allocate dynamic SkipMap");
  for (k, v) in keys.iter().zip(values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert into dynamic SkipMap");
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

pub fn run_skl_dynamic_writer_insert(
  keys: &[[u8; KEY_LEN]],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = DynamicBuilder::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<DynamicSkipMap>()
    .expect("allocate dynamic SkipMap");
  let mut writer = map.writer().expect("create dynamic writer");
  for (k, v) in keys.iter().zip(values.iter()) {
    writer
      .insert(k.as_slice(), v.as_slice())
      .expect("writer insert into dynamic SkipMap");
  }
  writer.flush();
  let first = map.get(keys[0].as_slice()).expect("first key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

/// Exercises `Freelist::Optimistic` 224-bin recycling through repeated 32-byte vacant-key
/// `get_or_insert_with_builders` conflicts, `Writer::flush` chunk returns, and value overwrites.
pub fn run_skl_freelist_overwrite_churn(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
  const CHURN_KEY_LEN: usize = KEY_LEN * 2;
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(keys.len() * 3))
    .with_freelist(Freelist::Optimistic)
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate freelist churn SkipMap");
  let mut writer = map.writer().expect("create churn writer");
  let mut key32 = [0u8; CHURN_KEY_LEN];
  for (k, v) in keys.iter().zip(values.iter()) {
    key32[..KEY_LEN].copy_from_slice(k);
    key32[KEY_LEN..].copy_from_slice(k);
    writer
      .insert(key32.as_slice(), v.as_slice())
      .expect("seed churn key");
  }
  writer.flush();

  let mut hits = 0u64;
  for round in 0..2u64 {
    for (idx, k) in keys.iter().enumerate() {
      key32[..KEY_LEN].copy_from_slice(k);
      key32[KEY_LEN..].copy_from_slice(k);
      let kb = KeyBuilder::new(CHURN_KEY_LEN, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(&key32).expect("key fits");
        Ok(CHURN_KEY_LEN)
      });
      let vb = ValueBuilder::new(VAL_LEN, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(&values[idx]).expect("value fits");
        Ok(VAL_LEN)
      });
      if map
        .get_or_insert_with_builders::<core::convert::Infallible, core::convert::Infallible>(kb, vb)
        .expect("churn get_or_insert_with_builders")
        .is_some()
      {
        hits += 1;
      }

      let updated = value_for(idx as u64, round + 2);
      writer
        .insert(key32.as_slice(), updated.as_slice())
        .expect("churn overwrite");
    }
    writer.flush();
  }

  let mut first_k = [0u8; CHURN_KEY_LEN];
  first_k[..KEY_LEN].copy_from_slice(&keys[0]);
  first_k[KEY_LEN..].copy_from_slice(&keys[0]);
  let mut last_k = [0u8; CHURN_KEY_LEN];
  last_k[..KEY_LEN].copy_from_slice(&keys[keys.len() - 1]);
  last_k[KEY_LEN..].copy_from_slice(&keys[keys.len() - 1]);

  let first = map.get(first_k.as_slice()).expect("first key must exist");
  let last = map.get(last_k.as_slice()).expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ hits.rotate_left(7)
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

pub fn run_skl_dynamic_prefix_insert(
  keys: &[Vec<u8>],
  values: &[[u8; VAL_LEN]],
  policy: CompressionPolicy,
) -> u64 {
  let map = DynamicBuilder::new()
    .with_capacity(arena_capacity_for(keys.len()))
    .with_compression_policy(policy)
    .alloc::<DynamicSkipMap>()
    .expect("allocate dynamic SkipMap");
  for (k, v) in keys.iter().zip(values.iter()) {
    map
      .insert(k.as_slice(), v.as_slice())
      .expect("insert prefix key into dynamic SkipMap");
  }
  let first = map
    .get(keys[0].as_slice())
    .expect("first prefix key must exist");
  let last = map
    .get(keys[keys.len() - 1].as_slice())
    .expect("last prefix key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

pub fn run_skl_mvcc_insert(
  keys: &[[u8; KEY_LEN]],
  versions_per_key: u64,
  policy: CompressionPolicy,
) -> u64 {
  let total_entries = keys.len() * (versions_per_key as usize);
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(total_entries))
    .with_compression_policy(policy)
    .alloc::<MvccSkipMap<[u8], [u8]>>()
    .expect("allocate mvcc SkipMap");
  for ver in 1..=versions_per_key {
    for (idx, k) in keys.iter().enumerate() {
      let val = value_for(idx as u64, ver);
      map
        .insert(ver, k.as_slice(), val.as_slice())
        .expect("insert into mvcc SkipMap");
    }
  }
  let latest = map
    .get(versions_per_key, keys[0].as_slice())
    .expect("latest version must exist");
  let checksum = (map.len() as u64)
    ^ map.maximum_version().rotate_left(7)
    ^ fold_bytes(latest.raw_value()).rotate_left(19);
  black_box(checksum)
}

pub fn run_skl_generic_get_hit(map: &GenericSkipMap<[u8], [u8]>, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = map
      .get(data.rand_keys[idx].as_slice())
      .expect("hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.raw_value()));
  }
  black_box(acc)
}

pub fn run_skl_dynamic_get_hit(map: &DynamicSkipMap, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = map
      .get(data.rand_keys[idx].as_slice())
      .expect("hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.value()));
  }
  black_box(acc)
}

pub fn run_skl_mvcc_get_hit(map: &MvccSkipMap<[u8], [u8]>, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = map
      .get(1, data.rand_keys[idx].as_slice())
      .expect("mvcc hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.raw_value()));
  }
  black_box(acc)
}

pub fn run_skl_generic_get_miss(map: &GenericSkipMap<[u8], [u8]>, data: &WorkloadData) -> u64 {
  let mut misses = 0u64;
  for &idx in &data.miss_queries {
    if map.get(data.miss_keys[idx].as_slice()).is_none() {
      misses += 1;
    }
  }
  assert_eq!(misses as usize, data.miss_queries.len());
  black_box(misses)
}

pub fn run_skl_dynamic_get_miss(map: &DynamicSkipMap, data: &WorkloadData) -> u64 {
  let mut misses = 0u64;
  for &idx in &data.miss_queries {
    if map.get(data.miss_keys[idx].as_slice()).is_none() {
      misses += 1;
    }
  }
  assert_eq!(misses as usize, data.miss_queries.len());
  black_box(misses)
}

pub fn run_skl_generic_range_scan(map: &GenericSkipMap<[u8], [u8]>, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for (lo, hi) in &data.range_windows {
    for ent in map.range(lo.as_slice()..hi.as_slice()) {
      acc = fold_ordered_entry(acc, ent.raw_key(), ent.raw_value());
    }
  }
  black_box(acc)
}

pub fn run_skl_dynamic_range_scan(map: &DynamicSkipMap, data: &WorkloadData) -> u64 {
  let mut acc = 0u64;
  for (lo, hi) in &data.range_windows {
    for ent in map.range(lo.as_slice()..hi.as_slice()) {
      acc = fold_ordered_entry(acc, ent.key(), ent.value());
    }
  }
  black_box(acc)
}

/// Multi-threaded 2-writer + 2-reader concurrent mix on `generic::unique::sync::SkipMap`.
pub fn run_skl_concurrent_rw_mix(
  pre_keys: &[[u8; KEY_LEN]],
  pre_vals: &[[u8; VAL_LEN]],
  writer_keys: &[Vec<[u8; KEY_LEN]>],
  writer_vals: &[Vec<[u8; VAL_LEN]>],
  reader_queries: &[Vec<usize>],
) -> u64 {
  let total_writes: usize = writer_keys.iter().map(Vec::len).sum();
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(pre_keys.len() + total_writes))
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate concurrent SkipMap");

  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x434f_4e43_0000_0001);
  for (k, v) in pre_keys.iter().zip(pre_vals.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(h, k.as_slice(), v.as_slice())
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
          local = local.wrapping_add(fold_bytes(ent.raw_value()));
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

/// Multi-threaded 2-writer + 2-reader concurrent mix using per-thread `SubBump`-backed `WriterOwned`.
pub fn run_skl_writer_concurrent_rw_mix(
  pre_keys: &[[u8; KEY_LEN]],
  pre_vals: &[[u8; VAL_LEN]],
  writer_keys: &[Vec<[u8; KEY_LEN]>],
  writer_vals: &[Vec<[u8; VAL_LEN]>],
  reader_queries: &[Vec<usize>],
) -> u64 {
  let total_writes: usize = writer_keys.iter().map(Vec::len).sum();
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(pre_keys.len() + total_writes))
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate concurrent SkipMap");

  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x434f_4e43_0000_0001);
  for (k, v) in pre_keys.iter().zip(pre_vals.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(h, k.as_slice(), v.as_slice())
      .expect("preload concurrent SkipMap");
  }

  let threads = writer_keys.len() + reader_queries.len();
  let barrier = Barrier::new(threads);
  let read_acc = AtomicU64::new(0);

  thread::scope(|s| {
    for (wk, wv) in writer_keys.iter().zip(writer_vals.iter()) {
      let mut w = map.writer_owned().expect("create writer_owned");
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          w.insert(k.as_slice(), v.as_slice())
            .expect("concurrent writer insert");
        }
        w.flush();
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
          local = local.wrapping_add(fold_bytes(ent.raw_value()));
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
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(total_writes))
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate scaling SkipMap");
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
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

/// Multi-threaded 4-writer scaling workload using per-thread `SubBump`-backed `WriterOwned`.
pub fn run_skl_writer_concurrent_write_scaling(data: &ConcurrentWriteScalingData) -> u64 {
  let total_writes: usize = data.writer_keys.iter().map(Vec::len).sum();
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(total_writes))
    .alloc::<GenericSkipMap<[u8], [u8]>>()
    .expect("allocate scaling SkipMap");
  let barrier = Barrier::new(data.writer_keys.len());

  thread::scope(|s| {
    for (wk, wv) in data.writer_keys.iter().zip(data.writer_vals.iter()) {
      let mut w = map.writer_owned().expect("create scaling writer_owned");
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          w.insert(k.as_slice(), v.as_slice())
            .expect("concurrent scaling writer insert");
        }
        w.flush();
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
    ^ fold_bytes(first.raw_value()).rotate_left(11)
    ^ fold_bytes(last.raw_value()).rotate_left(23);
  black_box(checksum)
}

/// Multi-threaded 2-writer + 2-reader concurrent MVCC mix exercising `VersionedMeta`.
pub fn run_skl_mvcc_concurrent_rw_mix(
  pre_keys: &[[u8; KEY_LEN]],
  pre_vals: &[[u8; VAL_LEN]],
  writer_keys: &[Vec<[u8; KEY_LEN]>],
  writer_vals: &[Vec<[u8; VAL_LEN]>],
  reader_queries: &[Vec<usize>],
) -> u64 {
  let total_writes: usize = writer_keys.iter().map(Vec::len).sum();
  let map = GenericBuilder::<Ascend>::new()
    .with_capacity(arena_capacity_for(pre_keys.len() + total_writes))
    .alloc::<MvccSkipMap<[u8], [u8]>>()
    .expect("allocate concurrent mvcc SkipMap");

  let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x434f_4e43_0000_0002);
  for (k, v) in pre_keys.iter().zip(pre_vals.iter()) {
    let h = deterministic_height(&mut rng, 20);
    map
      .insert_at_height(1, h, k.as_slice(), v.as_slice())
      .expect("preload concurrent mvcc SkipMap");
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
        let mut local = 0u64;
        for &idx in rq {
          let ent = m
            .get(1, pre_keys[idx].as_slice())
            .expect("preloaded mvcc key must remain readable at version 1");
          local = local.wrapping_add(fold_bytes(ent.raw_value()));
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
