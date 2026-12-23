mod common;

use std::{
  collections::BTreeMap,
  hint::black_box,
  sync::{
    atomic::{AtomicU64, Ordering},
    Arc, Barrier,
  },
  thread,
};

use common::{
  build_dynamic_unique_fixture, build_generic_unique_fixture, build_mvcc_fixture,
  build_prefix_keys, fold_bytes, fold_ordered_entry, run_skl_concurrent_rw_mix,
  run_skl_concurrent_write_scaling, run_skl_dynamic_get_hit, run_skl_dynamic_get_miss,
  run_skl_dynamic_insert, run_skl_dynamic_prefix_insert, run_skl_dynamic_range_scan,
  run_skl_dynamic_writer_insert, run_skl_generic_get_hit, run_skl_generic_get_miss,
  run_skl_generic_insert, run_skl_generic_prefix_insert, run_skl_generic_range_scan,
  run_skl_generic_writer_insert, run_skl_mvcc_concurrent_rw_mix, run_skl_mvcc_get_hit,
  run_skl_mvcc_insert, run_skl_writer_concurrent_rw_mix, run_skl_writer_concurrent_write_scaling,
  ConcurrentData, ConcurrentWriteScalingData, WorkloadData, KEY_LEN, VAL_LEN,
};
use criterion::Criterion;
use crossbeam_skiplist::SkipMap as CrossbeamSkipMap;
use parking_lot::RwLock;
use skl::options::CompressionPolicy;

const INSERT_COUNT: usize = 2_048;
const QUERY_COUNT: usize = 2_048;
const RANGE_COUNT: usize = 64;
const RANGE_WIDTH: usize = 64;
const CONCURRENT_PRELOAD: usize = 2_048;
const CONCURRENT_WRITES_PER_THREAD: usize = 512;
const CONCURRENT_READS_PER_THREAD: usize = 2_048;
const SCALING_WRITERS: usize = 4;
const SCALING_WRITES_PER_WRITER: usize = 512;

fn build_crossbeam_fixture(data: &WorkloadData) -> CrossbeamSkipMap<[u8; KEY_LEN], [u8; VAL_LEN]> {
  let map = CrossbeamSkipMap::new();
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    map.insert(*k, *v);
  }
  map
}

fn build_rwlock_btree_fixture(
  data: &WorkloadData,
) -> RwLock<BTreeMap<[u8; KEY_LEN], [u8; VAL_LEN]>> {
  let mut map = BTreeMap::new();
  for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
    map.insert(*k, *v);
  }
  RwLock::new(map)
}

fn run_crossbeam_insert(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
  let map = CrossbeamSkipMap::new();
  for (k, v) in keys.iter().zip(values.iter()) {
    map.insert(*k, *v);
  }
  let first = map.get(&keys[0]).expect("first key must exist");
  let last = map.get(&keys[keys.len() - 1]).expect("last key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

fn run_rwlock_btree_insert(keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
  let map = RwLock::new(BTreeMap::new());
  for (k, v) in keys.iter().zip(values.iter()) {
    map.write().insert(*k, *v);
  }
  let guard = map.read();
  let first = guard.get(&keys[0]).expect("first key must exist");
  let last = guard
    .get(&keys[keys.len() - 1])
    .expect("last key must exist");
  let checksum =
    (guard.len() as u64) ^ fold_bytes(first).rotate_left(11) ^ fold_bytes(last).rotate_left(23);
  black_box(checksum)
}

fn run_crossbeam_get_hit(
  map: &CrossbeamSkipMap<[u8; KEY_LEN], [u8; VAL_LEN]>,
  data: &WorkloadData,
) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let ent = map
      .get(&data.rand_keys[idx])
      .expect("crossbeam hit query must find key");
    acc = acc.wrapping_add(fold_bytes(ent.value()));
  }
  black_box(acc)
}

fn run_rwlock_btree_get_hit(
  map: &RwLock<BTreeMap<[u8; KEY_LEN], [u8; VAL_LEN]>>,
  data: &WorkloadData,
) -> u64 {
  let mut acc = 0u64;
  for &idx in &data.hit_queries {
    let guard = map.read();
    let v = guard
      .get(&data.rand_keys[idx])
      .expect("btree hit query must find key");
    acc = acc.wrapping_add(fold_bytes(v));
  }
  black_box(acc)
}

fn run_crossbeam_get_miss(
  map: &CrossbeamSkipMap<[u8; KEY_LEN], [u8; VAL_LEN]>,
  data: &WorkloadData,
) -> u64 {
  let mut misses = 0u64;
  for &idx in &data.miss_queries {
    if map.get(&data.miss_keys[idx]).is_none() {
      misses += 1;
    }
  }
  assert_eq!(misses as usize, data.miss_queries.len());
  black_box(misses)
}

fn run_rwlock_btree_get_miss(
  map: &RwLock<BTreeMap<[u8; KEY_LEN], [u8; VAL_LEN]>>,
  data: &WorkloadData,
) -> u64 {
  let mut misses = 0u64;
  for &idx in &data.miss_queries {
    if map.read().get(&data.miss_keys[idx]).is_none() {
      misses += 1;
    }
  }
  assert_eq!(misses as usize, data.miss_queries.len());
  black_box(misses)
}

fn run_crossbeam_range_scan(
  map: &CrossbeamSkipMap<[u8; KEY_LEN], [u8; VAL_LEN]>,
  data: &WorkloadData,
) -> u64 {
  let mut acc = 0u64;
  for (lo, hi) in &data.range_windows {
    for ent in map.range(*lo..*hi) {
      acc = fold_ordered_entry(acc, ent.key(), ent.value());
    }
  }
  black_box(acc)
}

fn run_rwlock_btree_range_scan(
  map: &RwLock<BTreeMap<[u8; KEY_LEN], [u8; VAL_LEN]>>,
  data: &WorkloadData,
) -> u64 {
  let mut acc = 0u64;
  for (lo, hi) in &data.range_windows {
    let guard = map.read();
    for (k, v) in guard.range(*lo..*hi) {
      acc = fold_ordered_entry(acc, k, v);
    }
  }
  black_box(acc)
}

fn run_crossbeam_concurrent_rw_mix(data: &ConcurrentData) -> u64 {
  let map = Arc::new(CrossbeamSkipMap::new());
  for (k, v) in data.pre_keys.iter().zip(data.pre_vals.iter()) {
    map.insert(*k, *v);
  }

  let threads = data.writer_keys.len() + data.reader_queries.len();
  let barrier = Barrier::new(threads);
  let read_acc = AtomicU64::new(0);

  thread::scope(|s| {
    for (wk, wv) in data.writer_keys.iter().zip(data.writer_vals.iter()) {
      let m = Arc::clone(&map);
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          m.insert(*k, *v);
        }
      });
    }
    for rq in &data.reader_queries {
      let m = Arc::clone(&map);
      let b = &barrier;
      let acc_ref = &read_acc;
      let pre = &data.pre_keys;
      s.spawn(move || {
        b.wait();
        let mut local = 0u64;
        for &idx in rq {
          let ent = m
            .get(&pre[idx])
            .expect("preloaded key must remain readable");
          local = local.wrapping_add(fold_bytes(ent.value()));
        }
        acc_ref.fetch_add(local, Ordering::Relaxed);
      });
    }
  });

  let total_writes: usize = data.writer_keys.iter().map(Vec::len).sum();
  assert_eq!(map.len(), data.pre_keys.len() + total_writes);
  let checksum = (map.len() as u64).rotate_left(13) ^ read_acc.load(Ordering::Relaxed);
  black_box(checksum)
}

fn run_rwlock_btree_concurrent_rw_mix(data: &ConcurrentData) -> u64 {
  let map = Arc::new(RwLock::new(BTreeMap::new()));
  {
    let mut guard = map.write();
    for (k, v) in data.pre_keys.iter().zip(data.pre_vals.iter()) {
      guard.insert(*k, *v);
    }
  }

  let threads = data.writer_keys.len() + data.reader_queries.len();
  let barrier = Barrier::new(threads);
  let read_acc = AtomicU64::new(0);

  thread::scope(|s| {
    for (wk, wv) in data.writer_keys.iter().zip(data.writer_vals.iter()) {
      let m = Arc::clone(&map);
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          m.write().insert(*k, *v);
        }
      });
    }
    for rq in &data.reader_queries {
      let m = Arc::clone(&map);
      let b = &barrier;
      let acc_ref = &read_acc;
      let pre = &data.pre_keys;
      s.spawn(move || {
        b.wait();
        let mut local = 0u64;
        for &idx in rq {
          let guard = m.read();
          let v = guard
            .get(&pre[idx])
            .expect("preloaded key must remain readable");
          local = local.wrapping_add(fold_bytes(v));
        }
        acc_ref.fetch_add(local, Ordering::Relaxed);
      });
    }
  });

  let total_writes: usize = data.writer_keys.iter().map(Vec::len).sum();
  let len = map.read().len();
  assert_eq!(len, data.pre_keys.len() + total_writes);
  let checksum = (len as u64).rotate_left(13) ^ read_acc.load(Ordering::Relaxed);
  black_box(checksum)
}

fn run_crossbeam_concurrent_write_scaling(data: &ConcurrentWriteScalingData) -> u64 {
  let map = Arc::new(CrossbeamSkipMap::new());
  let barrier = Barrier::new(data.writer_keys.len());

  thread::scope(|s| {
    for (wk, wv) in data.writer_keys.iter().zip(data.writer_vals.iter()) {
      let m = Arc::clone(&map);
      let b = &barrier;
      s.spawn(move || {
        b.wait();
        for (k, v) in wk.iter().zip(wv.iter()) {
          m.insert(*k, *v);
        }
      });
    }
  });

  let total_writes: usize = data.writer_keys.iter().map(Vec::len).sum();
  assert_eq!(map.len(), total_writes);
  let first = map
    .get(&data.first_key)
    .expect("first scaling key must exist");
  let last = map
    .get(&data.last_key)
    .expect("last scaling key must exist");
  let checksum = (map.len() as u64)
    ^ fold_bytes(first.value()).rotate_left(11)
    ^ fold_bytes(last.value()).rotate_left(23);
  black_box(checksum)
}

fn verify_workloads() {
  let data = WorkloadData::generate(256, 256, 16, 32);
  let prefix_keys = build_prefix_keys(256);
  let conc = ConcurrentData::generate(256, 128, 256);
  let scaling = ConcurrentWriteScalingData::generate(4, 128);

  // Sequential insert parity across all contenders.
  let c_seq_skl = run_skl_generic_insert(&data.seq_keys, &data.values, CompressionPolicy::None);
  let c_seq_writer =
    run_skl_generic_writer_insert(&data.seq_keys, &data.values, CompressionPolicy::None);
  let c_seq_dyn = run_skl_dynamic_insert(&data.seq_keys, &data.values, CompressionPolicy::None);
  let c_seq_dyn_writer =
    run_skl_dynamic_writer_insert(&data.seq_keys, &data.values, CompressionPolicy::None);
  let c_seq_cb = run_crossbeam_insert(&data.seq_keys, &data.values);
  let c_seq_bt = run_rwlock_btree_insert(&data.seq_keys, &data.values);
  assert_eq!(c_seq_skl, c_seq_writer);
  assert_eq!(c_seq_skl, c_seq_dyn);
  assert_eq!(c_seq_skl, c_seq_dyn_writer);
  assert_eq!(c_seq_skl, c_seq_cb);
  assert_eq!(c_seq_skl, c_seq_bt);

  // Random insert parity across all contenders.
  let c_rand_skl = run_skl_generic_insert(&data.rand_keys, &data.values, CompressionPolicy::None);
  let c_rand_writer =
    run_skl_generic_writer_insert(&data.rand_keys, &data.values, CompressionPolicy::None);
  let c_rand_dyn = run_skl_dynamic_insert(&data.rand_keys, &data.values, CompressionPolicy::None);
  let c_rand_dyn_writer =
    run_skl_dynamic_writer_insert(&data.rand_keys, &data.values, CompressionPolicy::None);
  let c_rand_cb = run_crossbeam_insert(&data.rand_keys, &data.values);
  let c_rand_bt = run_rwlock_btree_insert(&data.rand_keys, &data.values);
  assert_eq!(c_rand_skl, c_rand_writer);
  assert_eq!(c_rand_skl, c_rand_dyn);
  assert_eq!(c_rand_skl, c_rand_dyn_writer);
  assert_eq!(c_rand_skl, c_rand_cb);
  assert_eq!(c_rand_skl, c_rand_bt);

  // Prefix insert parity between generic and dynamic under Fast compression policy.
  let c_pfx_gen =
    run_skl_generic_prefix_insert(&prefix_keys, &data.values, CompressionPolicy::Fast);
  let c_pfx_dyn =
    run_skl_dynamic_prefix_insert(&prefix_keys, &data.values, CompressionPolicy::Fast);
  assert_eq!(c_pfx_gen, c_pfx_dyn);

  // MVCC multi-version insert parity between None and Fast policies.
  let c_mvcc_none = run_skl_mvcc_insert(&data.rand_keys[..128], 3, CompressionPolicy::None);
  let c_mvcc_fast = run_skl_mvcc_insert(&data.rand_keys[..128], 3, CompressionPolicy::Fast);
  assert_eq!(c_mvcc_none, c_mvcc_fast);

  // Point get hit / miss and range scan parity across all contenders.
  let f_skl = build_generic_unique_fixture(&data);
  let f_dyn = build_dynamic_unique_fixture(&data);
  let f_mvcc = build_mvcc_fixture(&data);
  let f_cb = build_crossbeam_fixture(&data);
  let f_bt = build_rwlock_btree_fixture(&data);

  let h_skl = run_skl_generic_get_hit(&f_skl, &data);
  let h_dyn = run_skl_dynamic_get_hit(&f_dyn, &data);
  let h_mvcc = run_skl_mvcc_get_hit(&f_mvcc, &data);
  let h_cb = run_crossbeam_get_hit(&f_cb, &data);
  let h_bt = run_rwlock_btree_get_hit(&f_bt, &data);
  assert_eq!(h_skl, h_dyn);
  assert_eq!(h_skl, h_mvcc);
  assert_eq!(h_skl, h_cb);
  assert_eq!(h_skl, h_bt);

  let m_skl = run_skl_generic_get_miss(&f_skl, &data);
  let m_dyn = run_skl_dynamic_get_miss(&f_dyn, &data);
  let m_cb = run_crossbeam_get_miss(&f_cb, &data);
  let m_bt = run_rwlock_btree_get_miss(&f_bt, &data);
  assert_eq!(m_skl, 256);
  assert_eq!(m_skl, m_dyn);
  assert_eq!(m_skl, m_cb);
  assert_eq!(m_skl, m_bt);

  let r_skl = run_skl_generic_range_scan(&f_skl, &data);
  let r_dyn = run_skl_dynamic_range_scan(&f_dyn, &data);
  let r_cb = run_crossbeam_range_scan(&f_cb, &data);
  let r_bt = run_rwlock_btree_range_scan(&f_bt, &data);
  assert_ne!(r_skl, 0);
  assert_eq!(r_skl, r_dyn);
  assert_eq!(r_skl, r_cb);
  assert_eq!(r_skl, r_bt);

  // Concurrent read/write mix parity across all contenders.
  let cw_skl = run_skl_concurrent_rw_mix(
    &conc.pre_keys,
    &conc.pre_vals,
    &conc.writer_keys,
    &conc.writer_vals,
    &conc.reader_queries,
  );
  let cw_writer = run_skl_writer_concurrent_rw_mix(
    &conc.pre_keys,
    &conc.pre_vals,
    &conc.writer_keys,
    &conc.writer_vals,
    &conc.reader_queries,
  );
  let cw_mvcc = run_skl_mvcc_concurrent_rw_mix(
    &conc.pre_keys,
    &conc.pre_vals,
    &conc.writer_keys,
    &conc.writer_vals,
    &conc.reader_queries,
  );
  let cw_cb = run_crossbeam_concurrent_rw_mix(&conc);
  let cw_bt = run_rwlock_btree_concurrent_rw_mix(&conc);
  assert_eq!(cw_skl, cw_writer);
  assert_eq!(cw_skl, cw_mvcc);
  assert_eq!(cw_skl, cw_cb);
  assert_eq!(cw_skl, cw_bt);

  // Concurrent 4-writer scaling parity across all contenders.
  let sc_skl = run_skl_concurrent_write_scaling(&scaling);
  let sc_writer = run_skl_writer_concurrent_write_scaling(&scaling);
  let sc_cb = run_crossbeam_concurrent_write_scaling(&scaling);
  assert_eq!(sc_skl, sc_writer);
  assert_eq!(sc_skl, sc_cb);

  println!(
    "skl_bench verify ok: seq={c_seq_skl:#018x} rand={c_rand_skl:#018x} \
     hit={h_skl:#018x} range={r_skl:#018x} conc={cw_skl:#018x} scale={sc_skl:#018x}"
  );
}

fn run_criterion() {
  let mut c = Criterion::default().configure_from_args();

  let data = WorkloadData::generate(INSERT_COUNT, QUERY_COUNT, RANGE_COUNT, RANGE_WIDTH);
  let prefix_keys = build_prefix_keys(INSERT_COUNT);
  let conc = ConcurrentData::generate(
    CONCURRENT_PRELOAD,
    CONCURRENT_WRITES_PER_THREAD,
    CONCURRENT_READS_PER_THREAD,
  );
  let scaling = ConcurrentWriteScalingData::generate(SCALING_WRITERS, SCALING_WRITES_PER_WRITER);

  {
    let mut g = c.benchmark_group("seq_insert");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_generic_insert(&data.seq_keys, &data.values, CompressionPolicy::None))
    });
    g.bench_function("skl_writer", |b| {
      b.iter(|| {
        run_skl_generic_writer_insert(&data.seq_keys, &data.values, CompressionPolicy::None)
      })
    });
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_insert(&data.seq_keys, &data.values, CompressionPolicy::None))
    });
    g.bench_function("skl_dynamic_writer", |b| {
      b.iter(|| {
        run_skl_dynamic_writer_insert(&data.seq_keys, &data.values, CompressionPolicy::None)
      })
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_insert(&data.seq_keys, &data.values))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_insert(&data.seq_keys, &data.values))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("rand_insert");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_generic_insert(&data.rand_keys, &data.values, CompressionPolicy::None))
    });
    g.bench_function("skl_writer", |b| {
      b.iter(|| {
        run_skl_generic_writer_insert(&data.rand_keys, &data.values, CompressionPolicy::None)
      })
    });
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_insert(&data.rand_keys, &data.values, CompressionPolicy::None))
    });
    g.bench_function("skl_dynamic_writer", |b| {
      b.iter(|| {
        run_skl_dynamic_writer_insert(&data.rand_keys, &data.values, CompressionPolicy::None)
      })
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_insert(&data.rand_keys, &data.values))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_insert(&data.rand_keys, &data.values))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("rand_insert_fast_compress");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_generic_prefix_insert(&prefix_keys, &data.values, CompressionPolicy::Fast))
    });
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_prefix_insert(&prefix_keys, &data.values, CompressionPolicy::Fast))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("mvcc_insert");
    let mvcc_keys = &data.rand_keys[..512];
    g.bench_function("skl_mvcc", |b| {
      b.iter(|| run_skl_mvcc_insert(mvcc_keys, 3, CompressionPolicy::None))
    });
    g.bench_function("skl_mvcc_fast_compress", |b| {
      b.iter(|| run_skl_mvcc_insert(mvcc_keys, 3, CompressionPolicy::Fast))
    });
    g.finish();
  }

  let f_skl = build_generic_unique_fixture(&data);
  let f_dyn = build_dynamic_unique_fixture(&data);
  let f_mvcc = build_mvcc_fixture(&data);
  let f_cb = build_crossbeam_fixture(&data);
  let f_bt = build_rwlock_btree_fixture(&data);

  {
    let mut g = c.benchmark_group("get_hit");
    g.bench_function("skl", |b| b.iter(|| run_skl_generic_get_hit(&f_skl, &data)));
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_get_hit(&f_dyn, &data))
    });
    g.bench_function("skl_mvcc", |b| {
      b.iter(|| run_skl_mvcc_get_hit(&f_mvcc, &data))
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_get_hit(&f_cb, &data))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_get_hit(&f_bt, &data))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("get_miss");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_generic_get_miss(&f_skl, &data))
    });
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_get_miss(&f_dyn, &data))
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_get_miss(&f_cb, &data))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_get_miss(&f_bt, &data))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("range_scan");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_generic_range_scan(&f_skl, &data))
    });
    g.bench_function("skl_dynamic", |b| {
      b.iter(|| run_skl_dynamic_range_scan(&f_dyn, &data))
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_range_scan(&f_cb, &data))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_range_scan(&f_bt, &data))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("concurrent_rw_mix");
    g.bench_function("skl", |b| {
      b.iter(|| {
        run_skl_concurrent_rw_mix(
          &conc.pre_keys,
          &conc.pre_vals,
          &conc.writer_keys,
          &conc.writer_vals,
          &conc.reader_queries,
        )
      })
    });
    g.bench_function("skl_writer", |b| {
      b.iter(|| {
        run_skl_writer_concurrent_rw_mix(
          &conc.pre_keys,
          &conc.pre_vals,
          &conc.writer_keys,
          &conc.writer_vals,
          &conc.reader_queries,
        )
      })
    });
    g.bench_function("skl_mvcc", |b| {
      b.iter(|| {
        run_skl_mvcc_concurrent_rw_mix(
          &conc.pre_keys,
          &conc.pre_vals,
          &conc.writer_keys,
          &conc.writer_vals,
          &conc.reader_queries,
        )
      })
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_concurrent_rw_mix(&conc))
    });
    g.bench_function("rwlock_btreemap", |b| {
      b.iter(|| run_rwlock_btree_concurrent_rw_mix(&conc))
    });
    g.finish();
  }

  {
    let mut g = c.benchmark_group("concurrent_write_scaling");
    g.bench_function("skl", |b| {
      b.iter(|| run_skl_concurrent_write_scaling(&scaling))
    });
    g.bench_function("skl_writer", |b| {
      b.iter(|| run_skl_writer_concurrent_write_scaling(&scaling))
    });
    g.bench_function("crossbeam_skiplist", |b| {
      b.iter(|| run_crossbeam_concurrent_write_scaling(&scaling))
    });
    g.finish();
  }

  c.final_summary();
}

fn main() {
  if std::env::args().any(|arg| arg == "--verify") {
    verify_workloads();
    return;
  }
  run_criterion();
}
