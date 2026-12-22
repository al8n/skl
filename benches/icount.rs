mod common;

use std::{env, hint::black_box, process};

use common::{
  build_generic_unique_fixture, build_mvcc_fixture, build_prefix_keys, run_skl_dynamic_insert,
  run_skl_freelist_overwrite_churn, run_skl_generic_get_hit, run_skl_generic_get_miss,
  run_skl_generic_insert, run_skl_generic_prefix_insert, run_skl_generic_range_scan,
  run_skl_generic_writer_insert, run_skl_mvcc_get_hit, run_skl_mvcc_insert, WorkloadData,
};
use skl::options::CompressionPolicy;

const INSERT_N: usize = 512;
const READ_MAP_N: usize = 4_096;
const READ_QUERY_N: usize = 256;
const RANGE_WINDOWS_N: usize = 16;
const RANGE_WIDTH: usize = 64;

const ROWS: &[&str] = &[
  "seq_insert",
  "rand_insert",
  "rand_insert_fast_compress",
  "mvcc_insert",
  "dynamic_rand_insert",
  "get_hit",
  "get_miss",
  "range_scan",
  "mvcc_get_hit",
  "writer_seq_insert",
  "writer_rand_insert",
  "freelist_overwrite_churn",
];

fn run_row(row: &str, iterations: usize) -> u64 {
  match row {
    "seq_insert" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_insert(
          &data.seq_keys,
          &data.values,
          CompressionPolicy::None,
        ));
      }
      black_box(acc)
    }
    "rand_insert" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_insert(
          &data.rand_keys,
          &data.values,
          CompressionPolicy::None,
        ));
      }
      black_box(acc)
    }
    "rand_insert_fast_compress" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let prefix_keys = build_prefix_keys(INSERT_N);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_prefix_insert(
          &prefix_keys,
          &data.values,
          CompressionPolicy::Fast,
        ));
      }
      black_box(acc)
    }
    "mvcc_insert" => {
      let data = WorkloadData::generate(INSERT_N / 2, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_mvcc_insert(
          &data.rand_keys,
          2,
          CompressionPolicy::Fast,
        ));
      }
      black_box(acc)
    }
    "dynamic_rand_insert" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_dynamic_insert(
          &data.rand_keys,
          &data.values,
          CompressionPolicy::None,
        ));
      }
      black_box(acc)
    }
    "get_hit" => {
      let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
      let map = build_generic_unique_fixture(&data);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_get_hit(&map, &data));
      }
      black_box(acc)
    }
    "get_miss" => {
      let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
      let map = build_generic_unique_fixture(&data);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_get_miss(&map, &data));
      }
      assert_eq!(acc as usize, iterations * READ_QUERY_N);
      black_box(acc)
    }
    "range_scan" => {
      let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
      let map = build_generic_unique_fixture(&data);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_range_scan(&map, &data));
      }
      black_box(acc)
    }
    "mvcc_get_hit" => {
      let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
      let map = build_mvcc_fixture(&data);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_mvcc_get_hit(&map, &data));
      }
      black_box(acc)
    }
    "writer_seq_insert" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_writer_insert(
          &data.seq_keys,
          &data.values,
          CompressionPolicy::None,
        ));
      }
      black_box(acc)
    }
    "writer_rand_insert" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_generic_writer_insert(
          &data.rand_keys,
          &data.values,
          CompressionPolicy::None,
        ));
      }
      black_box(acc)
    }
    "freelist_overwrite_churn" => {
      let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
      let mut acc = 0u64;
      for _ in 0..iterations {
        acc = acc.wrapping_add(run_skl_freelist_overwrite_churn(
          &data.rand_keys,
          &data.values,
        ));
      }
      black_box(acc)
    }
    other => {
      eprintln!("unknown icount row: `{other}`");
      process::exit(2);
    }
  }
}

fn verify_all() {
  for &row in ROWS {
    let a = run_row(row, 1);
    let b = run_row(row, 1);
    assert_eq!(a, b, "row `{row}` checksum must be deterministic");
    assert_ne!(a, 0, "row `{row}` checksum must be non-zero");
  }
  assert_eq!(
    run_row("writer_seq_insert", 1),
    run_row("seq_insert", 1),
    "writer_seq_insert must match seq_insert checksum"
  );
  assert_eq!(
    run_row("writer_rand_insert", 1),
    run_row("rand_insert", 1),
    "writer_rand_insert must match rand_insert checksum"
  );
  println!("icount verify ok: {} rows deterministic", ROWS.len());
}

fn main() {
  let args: Vec<String> = env::args().skip(1).collect();

  if args.is_empty() || args.iter().any(|a| a == "--verify" || a == "--test") {
    verify_all();
    return;
  }

  let mut list = false;
  let mut only: Option<String> = None;
  let mut iterations: usize = 1;

  let mut idx = 0;
  while idx < args.len() {
    match args[idx].as_str() {
      "--list" => {
        list = true;
        idx += 1;
      }
      "--only" => {
        idx += 1;
        if idx >= args.len() {
          eprintln!("--only requires a row name");
          process::exit(2);
        }
        only = Some(args[idx].clone());
        idx += 1;
      }
      "--iterations" => {
        idx += 1;
        if idx >= args.len() {
          eprintln!("--iterations requires a positive integer");
          process::exit(2);
        }
        iterations = args[idx].parse().unwrap_or_else(|_| {
          eprintln!("invalid --iterations value: `{}`", args[idx]);
          process::exit(2);
        });
        if iterations == 0 {
          eprintln!("--iterations must be positive");
          process::exit(2);
        }
        idx += 1;
      }
      "--bench" => {
        // Accept cargo bench default flag cleanly.
        idx += 1;
      }
      other => {
        eprintln!("unknown argument: `{other}`");
        process::exit(2);
      }
    }
  }

  if list {
    for &row in ROWS {
      println!("{row}");
    }
    return;
  }

  match only {
    Some(row) => {
      let checksum = run_row(&row, iterations);
      black_box(checksum);
    }
    None => {
      for &row in ROWS {
        let checksum = run_row(row, iterations);
        black_box(checksum);
      }
    }
  }
}
