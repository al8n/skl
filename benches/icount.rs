//! Deterministic instruction-count and zero-noise allocation benchmark driver for `skl`.
//!
//! Exercises core `skl` insert, lookup, range-scan, and MVCC workloads for `ci/bench/icount_run.py`
//! under Valgrind Callgrind (two-point `k1`/`k2` iteration differencing) and for exact zero-noise
//! allocation counting.

#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(not(miri))]
mod common;

#[cfg(not(miri))]
mod driver {
  use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    env,
    hint::black_box,
    process,
    sync::atomic::{AtomicBool, Ordering},
  };

  use skl::{
    generic::{
      multiple_version::sync::SkipMap as MvccSkipMap, unique::sync::SkipMap as GenericSkipMap,
    },
    options::CompressionPolicy,
  };

  use super::common::{
    build_generic_unique_fixture, build_mvcc_fixture, build_prefix_keys, run_skl_dynamic_insert,
    run_skl_freelist_overwrite_churn, run_skl_generic_get_hit, run_skl_generic_get_miss,
    run_skl_generic_insert, run_skl_generic_prefix_insert, run_skl_generic_range_scan,
    run_skl_generic_writer_insert, run_skl_mvcc_get_hit, run_skl_mvcc_insert, WorkloadData,
  };

  const INSERT_N: usize = 512;
  const READ_MAP_N: usize = 4_096;
  const READ_QUERY_N: usize = 256;
  const RANGE_WINDOWS_N: usize = 16;
  const RANGE_WIDTH: usize = 64;
  const WARMUP_ITERS: usize = 4;

  /// Disables thread-local bookkeeping outside `--alloc` measurement windows so Callgrind runs pay
  /// only a single relaxed atomic load on allocations and never touch TLS.
  static COUNTING_ACTIVE: AtomicBool = AtomicBool::new(false);

  thread_local! {
    static ALLOC_COUNT: Cell<usize> = const { Cell::new(0) };
    static ALLOC_BYTES: Cell<usize> = const { Cell::new(0) };
    static LIVE_BYTES: Cell<usize> = const { Cell::new(0) };
    static PEAK_BYTES: Cell<usize> = const { Cell::new(0) };
  }

  struct CountingAllocator;

  // SAFETY: Every method forwards directly to `std::alloc::System` with identical arguments,
  // upholding `GlobalAlloc`'s contract exactly as `System` does. Bookkeeping runs only while
  // `COUNTING_ACTIVE` is true and accesses `const`-initialized `Cell` thread-locals via `try_with`,
  // never allocating or re-entering the global allocator.
  unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::alloc`'s contract, forwarded verbatim to `System`.
      let ptr = unsafe { System.alloc(layout) };
      if !ptr.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_alloc(layout.size());
      }
      ptr
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::alloc_zeroed`'s contract, forwarded verbatim to
      // `System`.
      let ptr = unsafe { System.alloc_zeroed(layout) };
      if !ptr.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_alloc(layout.size());
      }
      ptr
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
      // SAFETY: Caller upholds `GlobalAlloc::realloc`'s contract (`ptr` originated from `System`
      // with `layout`), forwarded verbatim to `System`.
      let out = unsafe { System.realloc(ptr, layout, new_size) };
      if !out.is_null() && COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_realloc(layout.size(), new_size);
      }
      out
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
      if COUNTING_ACTIVE.load(Ordering::Relaxed) {
        record_dealloc(layout.size());
      }
      // SAFETY: Caller upholds `GlobalAlloc::dealloc`'s contract (`ptr` originated from `System`
      // with `layout`), forwarded verbatim to `System`.
      unsafe { System.dealloc(ptr, layout) }
    }
  }

  #[global_allocator]
  static ALLOCATOR: CountingAllocator = CountingAllocator;

  fn record_alloc(size: usize) {
    let _ = ALLOC_COUNT.try_with(|c| c.set(c.get().saturating_add(1)));
    let _ = ALLOC_BYTES.try_with(|b| b.set(b.get().saturating_add(size)));
    let _ = LIVE_BYTES.try_with(|live| {
      let now = live.get().saturating_add(size);
      live.set(now);
      let _ = PEAK_BYTES.try_with(|peak| {
        if now > peak.get() {
          peak.set(now);
        }
      });
    });
  }

  fn record_realloc(old_size: usize, new_size: usize) {
    let _ = ALLOC_COUNT.try_with(|c| c.set(c.get().saturating_add(1)));
    let _ = ALLOC_BYTES.try_with(|b| b.set(b.get().saturating_add(new_size)));
    let _ = LIVE_BYTES.try_with(|live| {
      let now = if new_size >= old_size {
        live.get().saturating_add(new_size - old_size)
      } else {
        live.get().saturating_sub(old_size - new_size)
      };
      live.set(now);
      let _ = PEAK_BYTES.try_with(|peak| {
        if now > peak.get() {
          peak.set(now);
        }
      });
    });
  }

  fn record_dealloc(size: usize) {
    let _ = LIVE_BYTES.try_with(|live| live.set(live.get().saturating_sub(size)));
  }

  #[derive(Debug, Clone, Copy, PartialEq, Eq)]
  struct AllocStats {
    alloc_count: usize,
    alloc_bytes: usize,
    peak_bytes: usize,
  }

  struct CountingGuard;

  impl Drop for CountingGuard {
    fn drop(&mut self) {
      COUNTING_ACTIVE.store(false, Ordering::Relaxed);
    }
  }

  fn measure_alloc(body: impl FnOnce() -> u64) -> (u64, AllocStats) {
    ALLOC_COUNT.with(|c| c.set(0));
    ALLOC_BYTES.with(|b| b.set(0));
    LIVE_BYTES.with(|l| l.set(0));
    PEAK_BYTES.with(|p| p.set(0));

    COUNTING_ACTIVE.store(true, Ordering::Relaxed);
    let guard = CountingGuard;
    let checksum = black_box(body());
    drop(guard);

    let stats = AllocStats {
      alloc_count: ALLOC_COUNT.with(Cell::get),
      alloc_bytes: ALLOC_BYTES.with(Cell::get),
      peak_bytes: PEAK_BYTES.with(Cell::get),
    };
    (checksum, stats)
  }

  #[derive(Clone, Copy)]
  enum CaseKind {
    SeqInsert,
    RandInsert,
    RandInsertFastCompress,
    MvccInsert,
    DynamicRandInsert,
    GetHit,
    GetMiss,
    RangeScan,
    MvccGetHit,
    WriterSeqInsert,
    WriterRandInsert,
    FreelistOverwriteChurn,
  }

  struct Case {
    name: &'static str,
    kind: CaseKind,
    expect_zero_alloc: bool,
  }

  const CASES: &[Case] = &[
    Case {
      name: "seq_insert",
      kind: CaseKind::SeqInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "rand_insert",
      kind: CaseKind::RandInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "rand_insert_fast_compress",
      kind: CaseKind::RandInsertFastCompress,
      expect_zero_alloc: false,
    },
    Case {
      name: "mvcc_insert",
      kind: CaseKind::MvccInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "dynamic_rand_insert",
      kind: CaseKind::DynamicRandInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "get_hit",
      kind: CaseKind::GetHit,
      expect_zero_alloc: true,
    },
    Case {
      name: "get_miss",
      kind: CaseKind::GetMiss,
      expect_zero_alloc: true,
    },
    Case {
      name: "range_scan",
      kind: CaseKind::RangeScan,
      expect_zero_alloc: true,
    },
    Case {
      name: "mvcc_get_hit",
      kind: CaseKind::MvccGetHit,
      expect_zero_alloc: true,
    },
    Case {
      name: "writer_seq_insert",
      kind: CaseKind::WriterSeqInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "writer_rand_insert",
      kind: CaseKind::WriterRandInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "freelist_overwrite_churn",
      kind: CaseKind::FreelistOverwriteChurn,
      expect_zero_alloc: false,
    },
  ];

  /// Per-case prebuilt fixture so single-case Callgrind invocations avoid constructing unrelated
  /// maps before the counted loop.
  enum Fixture {
    Insert(WorkloadData),
    PrefixInsert {
      data: WorkloadData,
      prefix_keys: Vec<Vec<u8>>,
    },
    MvccInsert(WorkloadData),
    GenericRead {
      data: WorkloadData,
      map: GenericSkipMap<[u8], [u8]>,
    },
    MvccRead {
      data: WorkloadData,
      map: MvccSkipMap<[u8], [u8]>,
    },
  }

  impl Fixture {
    fn build(kind: CaseKind) -> Self {
      match kind {
        CaseKind::SeqInsert
        | CaseKind::RandInsert
        | CaseKind::DynamicRandInsert
        | CaseKind::WriterSeqInsert
        | CaseKind::WriterRandInsert
        | CaseKind::FreelistOverwriteChurn => {
          Self::Insert(WorkloadData::generate(INSERT_N, 1, 1, 1))
        }
        CaseKind::RandInsertFastCompress => Self::PrefixInsert {
          data: WorkloadData::generate(INSERT_N, 1, 1, 1),
          prefix_keys: build_prefix_keys(INSERT_N),
        },
        CaseKind::MvccInsert => Self::MvccInsert(WorkloadData::generate(INSERT_N / 2, 1, 1, 1)),
        CaseKind::GetHit | CaseKind::GetMiss | CaseKind::RangeScan => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_generic_unique_fixture(&data);
          Self::GenericRead { data, map }
        }
        CaseKind::MvccGetHit => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_mvcc_fixture(&data);
          Self::MvccRead { data, map }
        }
      }
    }
  }

  #[inline(never)]
  fn run_once(kind: CaseKind, fixture: &Fixture) -> u64 {
    match (kind, fixture) {
      (CaseKind::SeqInsert, Fixture::Insert(data)) => run_skl_generic_insert(
        black_box(&data.seq_keys),
        black_box(&data.values),
        CompressionPolicy::None,
      ),
      (CaseKind::RandInsert, Fixture::Insert(data)) => run_skl_generic_insert(
        black_box(&data.rand_keys),
        black_box(&data.values),
        CompressionPolicy::None,
      ),
      (CaseKind::RandInsertFastCompress, Fixture::PrefixInsert { data, prefix_keys }) => {
        run_skl_generic_prefix_insert(
          black_box(prefix_keys),
          black_box(&data.values),
          CompressionPolicy::Fast,
        )
      }
      (CaseKind::MvccInsert, Fixture::MvccInsert(data)) => {
        run_skl_mvcc_insert(black_box(&data.rand_keys), 2, CompressionPolicy::Fast)
      }
      (CaseKind::DynamicRandInsert, Fixture::Insert(data)) => run_skl_dynamic_insert(
        black_box(&data.rand_keys),
        black_box(&data.values),
        CompressionPolicy::None,
      ),
      (CaseKind::GetHit, Fixture::GenericRead { data, map }) => {
        run_skl_generic_get_hit(black_box(map), black_box(data))
      }
      (CaseKind::GetMiss, Fixture::GenericRead { data, map }) => {
        let misses = run_skl_generic_get_miss(black_box(map), black_box(data));
        assert_eq!(misses as usize, READ_QUERY_N);
        misses
      }
      (CaseKind::RangeScan, Fixture::GenericRead { data, map }) => {
        run_skl_generic_range_scan(black_box(map), black_box(data))
      }
      (CaseKind::MvccGetHit, Fixture::MvccRead { data, map }) => {
        run_skl_mvcc_get_hit(black_box(map), black_box(data))
      }
      (CaseKind::WriterSeqInsert, Fixture::Insert(data)) => run_skl_generic_writer_insert(
        black_box(&data.seq_keys),
        black_box(&data.values),
        CompressionPolicy::None,
      ),
      (CaseKind::WriterRandInsert, Fixture::Insert(data)) => run_skl_generic_writer_insert(
        black_box(&data.rand_keys),
        black_box(&data.values),
        CompressionPolicy::None,
      ),
      (CaseKind::FreelistOverwriteChurn, Fixture::Insert(data)) => {
        run_skl_freelist_overwrite_churn(black_box(&data.rand_keys), black_box(&data.values))
      }
      _ => unreachable!("fixture matches case kind"),
    }
  }

  fn find_case(name: &str) -> &'static Case {
    CASES.iter().find(|c| c.name == name).unwrap_or_else(|| {
      eprintln!("unknown icount case: `{name}`");
      process::exit(2);
    })
  }

  fn check_cases() {
    for case in CASES {
      let fixture = Fixture::build(case.kind);
      let first = run_once(case.kind, &fixture);
      let second = run_once(case.kind, &fixture);
      if first == 0 || first != second {
        eprintln!(
          "icount check failed for `{}`: checksums ({first:#x}, {second:#x}) must be deterministic and non-zero",
          case.name
        );
        process::exit(1);
      }
      // A writer must leave the same map behind as the plain inserts.
      let plain = match case.kind {
        CaseKind::WriterSeqInsert => CaseKind::SeqInsert,
        CaseKind::WriterRandInsert => CaseKind::RandInsert,
        _ => continue,
      };
      let expected = run_once(plain, &fixture);
      if first != expected {
        eprintln!(
          "icount check failed for `{}`: checksum {first:#x}, but plain inserts give {expected:#x}",
          case.name
        );
        process::exit(1);
      }
    }
    println!("icount check ok ({} cases)", CASES.len());
  }

  fn check_alloc_cases() {
    // Prime thread-local storage once before opening any measurement window.
    let _ = measure_alloc(|| 0);
    let mut observed_alloc = false;

    for case in CASES {
      let fixture = Fixture::build(case.kind);
      for _ in 0..WARMUP_ITERS {
        black_box(run_once(case.kind, black_box(&fixture)));
      }
      let (sum1, stats1) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      let (sum2, stats2) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      if sum1 == 0 || sum1 != sum2 {
        eprintln!(
          "icount alloc check failed for `{}`: checksum ({sum1:#x}, {sum2:#x}) must be deterministic and non-zero",
          case.name
        );
        process::exit(1);
      }
      if stats1 != stats2 {
        eprintln!(
          "icount alloc check failed for `{}`: non-deterministic allocations ({stats1:?} vs {stats2:?})",
          case.name
        );
        process::exit(1);
      }
      if stats1.peak_bytes > stats1.alloc_bytes {
        eprintln!(
          "icount alloc check failed for `{}`: peak_bytes ({}) > alloc_bytes ({})",
          case.name, stats1.peak_bytes, stats1.alloc_bytes
        );
        process::exit(1);
      }
      if case.expect_zero_alloc
        && (stats1.alloc_count != 0 || stats1.alloc_bytes != 0 || stats1.peak_bytes != 0)
      {
        eprintln!(
          "icount alloc check failed for `{}`: expected 0 allocations, got {stats1:?}",
          case.name
        );
        process::exit(1);
      }
      if stats1.alloc_count > 0 {
        observed_alloc = true;
      }
    }
    if !observed_alloc {
      eprintln!("icount alloc check failed: no benchmark case recorded any heap allocation");
      process::exit(1);
    }
    println!("icount alloc check ok ({} cases)", CASES.len());
  }

  fn emit_alloc_json(selected: Option<&str>) {
    let _ = measure_alloc(|| 0);

    let targets: Vec<&'static Case> = match selected {
      Some(name) => vec![find_case(name)],
      None => CASES.iter().collect(),
    };

    println!("{{");
    println!("  \"cases\": {{");
    for (idx, case) in targets.iter().enumerate() {
      let fixture = Fixture::build(case.kind);
      for _ in 0..WARMUP_ITERS {
        black_box(run_once(case.kind, black_box(&fixture)));
      }
      let (_, stats) = measure_alloc(|| run_once(case.kind, black_box(&fixture)));
      let comma = if idx + 1 < targets.len() { "," } else { "" };
      println!(
        "    \"{}\": {{\"alloc_count\": {}, \"alloc_bytes\": {}, \"peak_bytes\": {}}}{comma}",
        case.name, stats.alloc_count, stats.alloc_bytes, stats.peak_bytes
      );
    }
    println!("  }}");
    println!("}}");
  }

  fn run_counted(name: &str, iters: usize) {
    let case = find_case(name);
    let fixture = Fixture::build(case.kind);
    for _ in 0..WARMUP_ITERS {
      black_box(run_once(case.kind, black_box(&fixture)));
    }
    let mut checksum = 0u64;
    for _ in 0..iters {
      checksum = checksum.wrapping_add(black_box(run_once(case.kind, black_box(&fixture))));
    }
    black_box(checksum);
    // Fixed-width formatting keeps stdout length identical across k1 and k2 runs.
    println!("{name} {iters:08} {checksum:016x}");
  }

  fn usage() -> ! {
    eprintln!(
      "usage: icount --list | --check | --alloc [--check | <case>] | <case> <iters> | --only <case> --iterations <iters>"
    );
    process::exit(2);
  }

  pub(super) fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
      check_cases();
      return;
    }

    let mut list = false;
    let mut check = false;
    let mut alloc = false;
    let mut only: Option<String> = None;
    let mut iterations: Option<usize> = None;
    let mut positional: Vec<String> = Vec::new();

    let mut idx = 0;
    while idx < args.len() {
      match args[idx].as_str() {
        "--list" => {
          list = true;
          idx += 1;
        }
        "--check" | "--test" | "--verify" => {
          check = true;
          idx += 1;
        }
        "--alloc" => {
          alloc = true;
          idx += 1;
        }
        "--only" => {
          idx += 1;
          if idx >= args.len() {
            usage();
          }
          only = Some(args[idx].clone());
          idx += 1;
        }
        "--iterations" => {
          idx += 1;
          if idx >= args.len() {
            usage();
          }
          iterations = Some(args[idx].parse::<usize>().unwrap_or_else(|_| usage()));
          idx += 1;
        }
        "--bench" => {
          idx += 1;
        }
        flag if flag.starts_with('-') => usage(),
        value => {
          positional.push(value.to_owned());
          idx += 1;
        }
      }
    }

    if list {
      if check || alloc || only.is_some() || iterations.is_some() || !positional.is_empty() {
        usage();
      }
      for case in CASES {
        println!("{}", case.name);
      }
      return;
    }

    if alloc {
      if iterations.is_some() {
        usage();
      }
      if check {
        if only.is_some() || !positional.is_empty() {
          usage();
        }
        check_alloc_cases();
        return;
      }
      let selected = match (only.as_deref(), positional.as_slice()) {
        (Some(name), []) => Some(name),
        (None, [name]) => Some(name.as_str()),
        (None, []) => None,
        _ => usage(),
      };
      emit_alloc_json(selected);
      return;
    }

    if check {
      if only.is_some() || iterations.is_some() || !positional.is_empty() {
        usage();
      }
      check_cases();
      return;
    }

    if only.is_none() && iterations.is_none() && positional.is_empty() {
      check_cases();
      return;
    }

    let (case_name, iters) = match (only, iterations, positional.as_slice()) {
      (Some(name), Some(n), []) => (name, n),
      (None, None, [name, n_str]) => {
        let n = n_str.parse::<usize>().unwrap_or_else(|_| usage());
        (name.clone(), n)
      }
      _ => usage(),
    };

    if iters == 0 {
      eprintln!("iterations must be positive");
      process::exit(2);
    }

    run_counted(&case_name, iters);
  }
}

#[cfg(not(miri))]
fn main() {
  driver::main();
}

#[cfg(miri)]
fn main() {}
