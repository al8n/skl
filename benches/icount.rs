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
    ops::Bound,
    process,
    sync::atomic::{AtomicBool, Ordering},
  };

  use skl::{__list::Bytes, versioned::SkipMap as VersionedSkipMap, SkipMap};

  use super::common::{
    build_mvcc_fixture, build_skl_fixture, run_skl_batch_insert, run_skl_check, run_skl_get_hit,
    run_skl_get_many, run_skl_get_miss, run_skl_insert, run_skl_mvcc_get_hit, run_skl_mvcc_insert,
    run_skl_range_scan, run_skl_writer_insert, splitmix64, SplitMix64, WorkloadData,
  };

  const INSERT_N: usize = 512;
  const BATCH_N: usize = 64;
  const READ_MAP_N: usize = 4_096;
  /// Enough entries that `get_many` lets its searches take turns.
  const LARGE_MAP_N: usize = 300_000;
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
    MvccInsert,
    GetHit,
    GetMiss,
    RangeScan,
    MvccGetHit,
    WriterSeqInsert,
    WriterRandInsert,
    BatchInsert,
    GetMany,
    GetManyLarge,
    Check,
    #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
    Open(Opening),
    List {
      shape: ListShape,
      versions: bool,
      work: ListWork,
    },
  }

  /// How a file is opened.
  #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
  #[derive(Clone, Copy)]
  enum Opening {
    ForReading,
    /// It was flushed, so the map is taken as it is.
    ForWriting,
    /// It was not, so somebody goes through the whole map once.
    AfterAKill,
  }

  #[derive(Clone, Copy)]
  enum ListShape {
    Random16,
    Shared24,
  }

  #[derive(Clone, Copy)]
  enum ListWork {
    InsertRandom,
    InsertOrdered,
    InsertChunkedRandom,
    InsertChunkedOrdered,
    GetHit,
    GetMiss,
    Scan,
    Range,
    ScanBack,
    RangeShort,
  }

  impl ListWork {
    fn is_insert(self) -> bool {
      matches!(
        self,
        Self::InsertRandom
          | Self::InsertOrdered
          | Self::InsertChunkedRandom
          | Self::InsertChunkedOrdered
      )
    }
  }

  struct Case {
    name: &'static str,
    kind: CaseKind,
    expect_zero_alloc: bool,
  }

  macro_rules! list_case {
    ($name:literal, $shape:ident, $versions:literal, $work:ident, $zero:literal) => {
      Case {
        name: $name,
        kind: CaseKind::List {
          shape: ListShape::$shape,
          versions: $versions,
          work: ListWork::$work,
        },
        expect_zero_alloc: $zero,
      }
    };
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
      name: "mvcc_insert",
      kind: CaseKind::MvccInsert,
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
      name: "batch_rand_insert",
      kind: CaseKind::BatchInsert,
      expect_zero_alloc: false,
    },
    Case {
      name: "get_many_hit",
      kind: CaseKind::GetMany,
      expect_zero_alloc: true,
    },
    Case {
      name: "get_many_hit_large",
      kind: CaseKind::GetManyLarge,
      expect_zero_alloc: true,
    },
    Case {
      name: "check",
      kind: CaseKind::Check,
      expect_zero_alloc: true,
    },
    #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
    Case {
      name: "file_open_for_reading",
      kind: CaseKind::Open(Opening::ForReading),
      expect_zero_alloc: false,
    },
    #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
    Case {
      name: "file_open_for_writing",
      kind: CaseKind::Open(Opening::ForWriting),
      expect_zero_alloc: false,
    },
    #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
    Case {
      name: "file_open_after_a_kill",
      kind: CaseKind::Open(Opening::AfterAKill),
      expect_zero_alloc: false,
    },
    list_case!(
      "list_random16_plain_insert_random",
      Random16,
      false,
      InsertRandom,
      false
    ),
    list_case!(
      "list_random16_plain_insert_ordered",
      Random16,
      false,
      InsertOrdered,
      false
    ),
    list_case!("list_random16_plain_get_hit", Random16, false, GetHit, true),
    list_case!(
      "list_random16_plain_get_miss",
      Random16,
      false,
      GetMiss,
      true
    ),
    list_case!("list_random16_plain_scan", Random16, false, Scan, true),
    list_case!("list_random16_plain_range", Random16, false, Range, true),
    list_case!(
      "list_random16_plain_scan_back",
      Random16,
      false,
      ScanBack,
      true
    ),
    list_case!(
      "list_random16_plain_range_short",
      Random16,
      false,
      RangeShort,
      true
    ),
    list_case!(
      "list_random16_mvcc_insert_random",
      Random16,
      true,
      InsertRandom,
      false
    ),
    list_case!(
      "list_random16_mvcc_insert_ordered",
      Random16,
      true,
      InsertOrdered,
      false
    ),
    list_case!("list_random16_mvcc_get_hit", Random16, true, GetHit, true),
    list_case!("list_random16_mvcc_get_miss", Random16, true, GetMiss, true),
    list_case!("list_random16_mvcc_scan", Random16, true, Scan, true),
    list_case!("list_random16_mvcc_range", Random16, true, Range, true),
    list_case!(
      "list_random16_mvcc_scan_back",
      Random16,
      true,
      ScanBack,
      true
    ),
    list_case!(
      "list_random16_mvcc_range_short",
      Random16,
      true,
      RangeShort,
      true
    ),
    list_case!(
      "list_random16_chunked_insert_random",
      Random16,
      false,
      InsertChunkedRandom,
      false
    ),
    list_case!(
      "list_random16_chunked_insert_ordered",
      Random16,
      false,
      InsertChunkedOrdered,
      false
    ),
    list_case!(
      "list_shared24_plain_insert_random",
      Shared24,
      false,
      InsertRandom,
      false
    ),
    list_case!(
      "list_shared24_plain_insert_ordered",
      Shared24,
      false,
      InsertOrdered,
      false
    ),
    list_case!("list_shared24_plain_get_hit", Shared24, false, GetHit, true),
    list_case!(
      "list_shared24_plain_get_miss",
      Shared24,
      false,
      GetMiss,
      true
    ),
    list_case!("list_shared24_plain_scan", Shared24, false, Scan, true),
    list_case!("list_shared24_plain_range", Shared24, false, Range, true),
    list_case!(
      "list_shared24_plain_scan_back",
      Shared24,
      false,
      ScanBack,
      true
    ),
    list_case!(
      "list_shared24_plain_range_short",
      Shared24,
      false,
      RangeShort,
      true
    ),
    list_case!(
      "list_shared24_mvcc_insert_random",
      Shared24,
      true,
      InsertRandom,
      false
    ),
    list_case!(
      "list_shared24_mvcc_insert_ordered",
      Shared24,
      true,
      InsertOrdered,
      false
    ),
    list_case!("list_shared24_mvcc_get_hit", Shared24, true, GetHit, true),
    list_case!("list_shared24_mvcc_get_miss", Shared24, true, GetMiss, true),
    list_case!("list_shared24_mvcc_scan", Shared24, true, Scan, true),
    list_case!("list_shared24_mvcc_range", Shared24, true, Range, true),
    list_case!(
      "list_shared24_mvcc_scan_back",
      Shared24,
      true,
      ScanBack,
      true
    ),
    list_case!(
      "list_shared24_mvcc_range_short",
      Shared24,
      true,
      RangeShort,
      true
    ),
    list_case!(
      "list_shared24_chunked_insert_random",
      Shared24,
      false,
      InsertChunkedRandom,
      false
    ),
    list_case!(
      "list_shared24_chunked_insert_ordered",
      Shared24,
      false,
      InsertChunkedOrdered,
      false
    ),
  ];

  struct ListData {
    keys: Vec<Vec<u8>>,
    sorted: Vec<Vec<u8>>,
    misses: Vec<Vec<u8>>,
    starts: Vec<usize>,
    all: u64,
  }

  impl ListData {
    fn new(shape: ListShape, count: usize) -> Self {
      let mut keys: Vec<_> = (0..count as u64).map(|i| list_key(shape, i)).collect();
      let mut sorted = keys.clone();
      sorted.sort_unstable();
      let mut rng = SplitMix64::new(0x6d65_6d74_6162_6c65);
      for i in (1..keys.len()).rev() {
        keys.swap(i, rng.next_usize(i + 1));
      }
      let misses = keys
        .iter()
        .take(READ_QUERY_N)
        .map(|key| {
          let mut miss = key.clone();
          *miss.last_mut().unwrap() ^= 1;
          miss
        })
        .collect();
      let starts = (0..RANGE_WINDOWS_N)
        .map(|i| (i * 197) % (count - RANGE_WIDTH))
        .collect();
      let all = sorted.iter().fold(0u64, |sum, key| {
        sum.wrapping_add(list_digest(key, &list_value(key)))
      });
      Self {
        keys,
        sorted,
        misses,
        starts,
        all,
      }
    }

    fn expected_range(&self, first: usize, width: usize, backward: bool) -> u64 {
      let keys = &self.sorted[first..first + width];
      if backward {
        keys.iter().rev().fold(0u64, |sum, key| {
          sum
            .rotate_left(1)
            .wrapping_add(list_digest(key, &list_value(key)))
        })
      } else {
        keys.iter().fold(0u64, |sum, key| {
          sum.wrapping_add(list_digest(key, &list_value(key)))
        })
      }
    }

    fn expected(&self, work: ListWork) -> u64 {
      match work {
        ListWork::GetHit => self.keys.iter().take(READ_QUERY_N).fold(0u64, |sum, key| {
          sum.wrapping_add(list_digest(key, &list_value(key)))
        }),
        ListWork::GetMiss => self.misses.len() as u64,
        ListWork::Scan => self.all,
        ListWork::Range | ListWork::ScanBack => {
          let backward = matches!(work, ListWork::ScanBack);
          self.starts.iter().fold(0u64, |sum, &first| {
            sum.wrapping_add(self.expected_range(first, RANGE_WIDTH, backward))
          })
        }
        ListWork::RangeShort => self.expected_range(5, 10, false),
        _ => unreachable!("only read cases need expected results"),
      }
    }
  }

  fn list_key(shape: ListShape, i: u64) -> Vec<u8> {
    match shape {
      ListShape::Random16 => [i + 1, i ^ 0x6a09_e667_f3bc_c908]
        .into_iter()
        .flat_map(|part| splitmix64(part).to_be_bytes())
        .collect(),
      ListShape::Shared24 => {
        let group = i / 1_000;
        [3 * group + 1, 3 * group + 2, 3 * group + 3, i + 1]
          .into_iter()
          .flat_map(|part| splitmix64(part).to_be_bytes())
          .collect()
      }
    }
  }

  fn list_value(key: &[u8]) -> [u8; 16] {
    let last = u64::from_be_bytes(key[key.len() - 8..].try_into().unwrap());
    let mut value = [0; 16];
    value[..8].copy_from_slice(&splitmix64(last).to_le_bytes());
    value[8..].copy_from_slice(&last.to_le_bytes());
    value
  }

  fn list_digest(key: &[u8], value: &[u8]) -> u64 {
    u64::from(key[0]) + u64::from_le_bytes(value[..8].try_into().unwrap()) / 2
  }

  fn list_sum<'a>(entries: impl Iterator<Item = (&'a [u8], &'a [u8])>) -> u64 {
    entries.fold(0u64, |sum, (key, value)| {
      sum.wrapping_add(list_digest(key, value))
    })
  }

  fn list_capacity(entries: usize) -> u32 {
    (entries * 128 + (1 << 20)).try_into().unwrap()
  }

  const ICOUNT_SEED: u64 = 0x51a7_2026_c0de_0001;

  fn list_populate<const VERSIONS: bool>(data: &ListData) -> Bytes<VERSIONS> {
    let map = Bytes::with_seed(list_capacity(data.keys.len()), ICOUNT_SEED);
    for key in &data.keys {
      map.insert(1, key, &list_value(key));
    }
    map
  }

  #[inline(never)]
  fn list_insert<const VERSIONS: bool>(data: &ListData, work: ListWork) -> u64 {
    let map = Bytes::<VERSIONS>::with_seed(list_capacity(data.keys.len()), ICOUNT_SEED);
    let keys = match work {
      ListWork::InsertRandom | ListWork::InsertChunkedRandom => &data.keys,
      ListWork::InsertOrdered | ListWork::InsertChunkedOrdered => &data.sorted,
      _ => unreachable!("only insert cases create a list"),
    };
    if matches!(
      work,
      ListWork::InsertChunkedRandom | ListWork::InsertChunkedOrdered
    ) {
      map.insert_all(1, keys.iter().map(|key| (key.as_slice(), list_value(key))));
    } else {
      for key in keys {
        map.insert(1, key, &list_value(key));
      }
    }
    let found = list_sum(map.range(2, Bound::Unbounded, Bound::Unbounded));
    assert_eq!(found, data.all);
    found
  }

  #[inline(never)]
  fn list_read<const VERSIONS: bool>(
    map: &Bytes<VERSIONS>,
    data: &ListData,
    work: ListWork,
  ) -> u64 {
    match work {
      ListWork::GetHit => data.keys.iter().take(READ_QUERY_N).fold(0u64, |sum, key| {
        let (key, value) = map.get(2, key).unwrap();
        sum.wrapping_add(list_digest(key, value))
      }),
      ListWork::GetMiss => data
        .misses
        .iter()
        .filter(|key| map.get(2, key).is_none())
        .count() as u64,
      ListWork::Scan => list_sum(map.range(2, Bound::Unbounded, Bound::Unbounded)),
      ListWork::Range | ListWork::ScanBack => data.starts.iter().fold(0u64, |sum, &first| {
        let start = Bound::Included(data.sorted[first].as_slice());
        let end = Bound::Excluded(data.sorted[first + RANGE_WIDTH].as_slice());
        let entries = map.range(2, start, end);
        let found = if matches!(work, ListWork::ScanBack) {
          entries.rev().fold(0u64, |sum, (key, value)| {
            sum.rotate_left(1).wrapping_add(list_digest(key, value))
          })
        } else {
          list_sum(entries)
        };
        sum.wrapping_add(found)
      }),
      ListWork::RangeShort => list_sum(map.range(
        2,
        Bound::Included(data.sorted[5].as_slice()),
        Bound::Excluded(data.sorted[15].as_slice()),
      )),
      _ => unreachable!("only read cases use a populated list"),
    }
  }

  /// Per-case prebuilt fixture so single-case Callgrind invocations avoid constructing unrelated
  /// maps before the counted loop.
  enum Fixture {
    Insert(WorkloadData),
    MvccInsert(WorkloadData),
    Read {
      data: WorkloadData,
      map: SkipMap,
    },
    MvccRead {
      data: WorkloadData,
      map: VersionedSkipMap,
    },
    #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
    File(super::common::MapFile),
    ListInsert(ListData),
    ListRead {
      data: ListData,
      map: Bytes<false>,
      expected: u64,
    },
    ListReadVersions {
      data: ListData,
      map: Bytes<true>,
      expected: u64,
    },
  }

  impl Fixture {
    fn build(kind: CaseKind) -> Self {
      match kind {
        CaseKind::SeqInsert
        | CaseKind::RandInsert
        | CaseKind::WriterSeqInsert
        | CaseKind::WriterRandInsert
        | CaseKind::BatchInsert => Self::Insert(WorkloadData::generate(INSERT_N, 1, 1, 1)),
        CaseKind::MvccInsert => Self::MvccInsert(WorkloadData::generate(INSERT_N / 2, 1, 1, 1)),
        CaseKind::GetHit
        | CaseKind::GetMiss
        | CaseKind::RangeScan
        | CaseKind::GetMany
        | CaseKind::GetManyLarge
        | CaseKind::Check => {
          let entries = match kind {
            CaseKind::GetManyLarge => LARGE_MAP_N,
            _ => READ_MAP_N,
          };
          let data = WorkloadData::generate(entries, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_skl_fixture(&data);
          Self::Read { data, map }
        }
        CaseKind::MvccGetHit => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_mvcc_fixture(&data);
          Self::MvccRead { data, map }
        }
        #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
        CaseKind::Open(how) => {
          let data = WorkloadData::generate(READ_MAP_N, 1, 1, 1);
          let flushed = !matches!(how, Opening::AfterAKill);
          Self::File(super::common::MapFile::new(&data, flushed))
        }
        CaseKind::List {
          shape,
          versions,
          work,
        } => {
          let data = ListData::new(
            shape,
            if work.is_insert() {
              INSERT_N
            } else {
              READ_MAP_N
            },
          );
          if work.is_insert() {
            Self::ListInsert(data)
          } else {
            let expected = data.expected(work);
            if versions {
              let map = list_populate(&data);
              Self::ListReadVersions {
                data,
                map,
                expected,
              }
            } else {
              let map = list_populate(&data);
              Self::ListRead {
                data,
                map,
                expected,
              }
            }
          }
        }
      }
    }
  }

  /// Whatever is inlined here changes the code of the rows beside it, and they seem slower or faster
  /// than before. So a workload that is added has to be `#[inline(never)]`.
  #[inline(never)]
  fn run_once(kind: CaseKind, fixture: &Fixture) -> u64 {
    match (kind, fixture) {
      (CaseKind::SeqInsert, Fixture::Insert(data)) => {
        run_skl_insert(black_box(&data.seq_keys), black_box(&data.values))
      }
      (CaseKind::RandInsert, Fixture::Insert(data)) => {
        run_skl_insert(black_box(&data.rand_keys), black_box(&data.values))
      }
      (CaseKind::MvccInsert, Fixture::MvccInsert(data)) => {
        run_skl_mvcc_insert(black_box(&data.rand_keys), 2)
      }
      (CaseKind::GetHit, Fixture::Read { data, map }) => {
        run_skl_get_hit(black_box(map), black_box(data))
      }
      (CaseKind::GetMiss, Fixture::Read { data, map }) => {
        let misses = run_skl_get_miss(black_box(map), black_box(data));
        assert_eq!(misses as usize, READ_QUERY_N);
        misses
      }
      (CaseKind::RangeScan, Fixture::Read { data, map }) => {
        run_skl_range_scan(black_box(map), black_box(data))
      }
      (CaseKind::MvccGetHit, Fixture::MvccRead { data, map }) => {
        run_skl_mvcc_get_hit(black_box(map), black_box(data))
      }
      (CaseKind::WriterSeqInsert, Fixture::Insert(data)) => {
        run_skl_writer_insert(black_box(&data.seq_keys), black_box(&data.values))
      }
      (CaseKind::WriterRandInsert, Fixture::Insert(data)) => {
        run_skl_writer_insert(black_box(&data.rand_keys), black_box(&data.values))
      }
      (CaseKind::BatchInsert, Fixture::Insert(data)) => {
        run_skl_batch_insert(black_box(&data.rand_keys), black_box(&data.values), BATCH_N)
      }
      (CaseKind::GetMany | CaseKind::GetManyLarge, Fixture::Read { data, map }) => {
        run_skl_get_many(black_box(map), black_box(data))
      }
      (CaseKind::Check, Fixture::Read { map, .. }) => run_skl_check(black_box(map)),
      #[cfg(all(feature = "memmap", target_pointer_width = "64"))]
      (CaseKind::Open(how), Fixture::File(file)) => match how {
        Opening::ForReading => file.read(),
        Opening::ForWriting | Opening::AfterAKill => file.write(),
      },
      (CaseKind::List { versions, work, .. }, Fixture::ListInsert(data)) => {
        if versions {
          list_insert::<true>(black_box(data), work)
        } else {
          list_insert::<false>(black_box(data), work)
        }
      }
      (
        CaseKind::List { work, .. },
        Fixture::ListRead {
          data,
          map,
          expected,
        },
      ) => {
        let found = list_read(black_box(map), black_box(data), work);
        assert_eq!(found, *expected);
        found
      }
      (
        CaseKind::List { work, .. },
        Fixture::ListReadVersions {
          data,
          map,
          expected,
        },
      ) => {
        let found = list_read(black_box(map), black_box(data), work);
        assert_eq!(found, *expected);
        found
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
