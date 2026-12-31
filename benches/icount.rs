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
    cmp::Ordering as CmpOrdering,
    env,
    hint::black_box,
    ops::Bound,
    process,
    sync::atomic::{AtomicBool, Ordering},
  };

  use skl::{
    __list::Bytes, unsync::SkipMap as UnsyncSkipMap, versioned::SkipMap as VersionedSkipMap,
    Ascend, Builder, By, Comparator, Equivalentor, Expires, Invalid, Out, SkipMap, Stored,
  };

  use super::common::{
    arena_capacity_for, build_mvcc_fixture, build_skl_fixture, fold_bytes, fold_ordered_entry,
    rand_key, run_skl_get_hit, run_skl_get_miss, run_skl_mvcc_get_hit, run_skl_range_scan,
    splitmix64, value_for, SplitMix64, WorkloadData, KEY_LEN, SEED_DEFAULT, VAL_LEN,
  };

  const INSERT_N: usize = 512;
  const READ_MAP_N: usize = 4_096;
  const READ_QUERY_N: usize = 256;
  const RANGE_WINDOWS_N: usize = 16;
  const RANGE_WIDTH: usize = 64;
  const SHORT_RANGE_WIDTH: usize = 10;
  const MVCC_MULTI_KEYS: usize = 1_024;
  const MVCC_MULTI_VERSIONS: u64 = 4;
  const REMOVE_BATCH: usize = 32;
  const WRITE_POOL: usize = 256;
  const REMOVE_MAP_N: usize = WRITE_POOL * REMOVE_BATCH;
  const EXPIRY_TS: u64 = 1_700_000_000;
  const WARMUP_ITERS: usize = 4;

  struct LeU64;

  impl Stored for LeU64 {
    type View<'a> = u64;
    const ORDERED: bool = false;

    #[inline]
    fn size(_: &u64) -> usize {
      8
    }

    #[inline]
    fn encode(value: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
      out.put(&value.to_le_bytes())
    }

    #[inline]
    fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
      bytes
        .try_into()
        .map(u64::from_le_bytes)
        .map_err(|_| Invalid::new("expected 8 bytes"))
    }
  }

  #[derive(Clone, Copy)]
  struct ReverseU64;

  impl Equivalentor<u64> for ReverseU64 {
    #[inline]
    fn equivalent(&self, key: u64, query: u64) -> bool {
      key == query
    }
  }

  impl Comparator<u64> for ReverseU64 {
    #[inline]
    fn compare(&self, key: u64, query: u64) -> CmpOrdering {
      query.cmp(&key)
    }
  }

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
    InsertOverwrite,
    GetOrInsert,
    RemoveHit,
    RemoveMiss,
    RangeShort,
    ScanBack,
    Seek,
    FirstLast,
    CustomComparator,
    ExpiresLive,
    ExpiresExpired,
    MvccGetOld,
    MvccMultiScan,
    UnsyncGet,
    UnsyncInsert,
    UnsyncScan,
    List {
      shape: ListShape,
      versions: bool,
      work: ListWork,
    },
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
      expect_zero_alloc: true,
    },
    Case {
      name: "rand_insert",
      kind: CaseKind::RandInsert,
      expect_zero_alloc: true,
    },
    Case {
      name: "mvcc_insert",
      kind: CaseKind::MvccInsert,
      expect_zero_alloc: true,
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
      name: "insert_overwrite",
      kind: CaseKind::InsertOverwrite,
      expect_zero_alloc: true,
    },
    Case {
      name: "get_or_insert",
      kind: CaseKind::GetOrInsert,
      expect_zero_alloc: true,
    },
    Case {
      name: "remove_hit",
      kind: CaseKind::RemoveHit,
      expect_zero_alloc: true,
    },
    Case {
      name: "remove_miss",
      kind: CaseKind::RemoveMiss,
      expect_zero_alloc: true,
    },
    Case {
      name: "range_short",
      kind: CaseKind::RangeShort,
      expect_zero_alloc: true,
    },
    Case {
      name: "scan_back",
      kind: CaseKind::ScanBack,
      expect_zero_alloc: true,
    },
    Case {
      name: "seek",
      kind: CaseKind::Seek,
      expect_zero_alloc: true,
    },
    Case {
      name: "first_last",
      kind: CaseKind::FirstLast,
      expect_zero_alloc: true,
    },
    Case {
      name: "custom_comparator",
      kind: CaseKind::CustomComparator,
      expect_zero_alloc: true,
    },
    Case {
      name: "expires_live",
      kind: CaseKind::ExpiresLive,
      expect_zero_alloc: true,
    },
    Case {
      name: "expires_expired",
      kind: CaseKind::ExpiresExpired,
      expect_zero_alloc: true,
    },
    Case {
      name: "mvcc_get_old",
      kind: CaseKind::MvccGetOld,
      expect_zero_alloc: true,
    },
    Case {
      name: "mvcc_multi_scan",
      kind: CaseKind::MvccMultiScan,
      expect_zero_alloc: true,
    },
    Case {
      name: "unsync_get",
      kind: CaseKind::UnsyncGet,
      expect_zero_alloc: true,
    },
    Case {
      name: "unsync_insert",
      kind: CaseKind::UnsyncInsert,
      expect_zero_alloc: true,
    },
    Case {
      name: "unsync_scan",
      kind: CaseKind::UnsyncScan,
      expect_zero_alloc: true,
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

  #[inline(always)]
  fn run_insert_into(map: &SkipMap, keys: &[[u8; KEY_LEN]], values: &[[u8; VAL_LEN]]) -> u64 {
    for (k, v) in keys.iter().zip(values.iter()) {
      map
        .insert(k.as_slice(), v.as_slice())
        .expect("insert into pre-allocated SkipMap");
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

  #[inline(always)]
  fn run_mvcc_insert_into(
    map: &VersionedSkipMap,
    keys: &[[u8; KEY_LEN]],
    versions_per_key: u64,
  ) -> u64 {
    for ver in 1..=versions_per_key {
      for (idx, k) in keys.iter().enumerate() {
        let val = value_for(idx as u64, ver);
        map
          .insert(ver, k.as_slice(), val.as_slice())
          .expect("insert into pre-allocated versioned SkipMap");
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

  #[inline(always)]
  fn run_get_or_insert_into(
    map: &SkipMap,
    keys: &[[u8; KEY_LEN]],
    values: &[[u8; VAL_LEN]],
  ) -> u64 {
    let half = keys.len() / 2;
    for (k, v) in keys[..half].iter().zip(values[..half].iter()) {
      let prev = map
        .get_or_insert(k.as_slice(), v.as_slice())
        .expect("get_or_insert into pre-allocated SkipMap");
      assert!(prev.is_none());
    }
    let mut acc = 0u64;
    for (k, v) in keys[..half].iter().zip(values[..half].iter()) {
      let existing = map
        .get_or_insert(k.as_slice(), v.as_slice())
        .expect("get_or_insert existing key")
        .expect("existing entry must be kept");
      acc = acc.wrapping_add(fold_bytes(existing.value()));
    }
    black_box(acc ^ (map.len() as u64))
  }

  #[inline(always)]
  fn run_unsync_insert_into(
    map: &UnsyncSkipMap,
    keys: &[[u8; KEY_LEN]],
    values: &[[u8; VAL_LEN]],
  ) -> u64 {
    for (k, v) in keys.iter().zip(values.iter()) {
      map
        .insert(k.as_slice(), v.as_slice())
        .expect("insert into pre-allocated unsync SkipMap");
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

  /// Per-case prebuilt fixture so single-case Callgrind invocations avoid constructing unrelated
  /// maps before the counted loop and never allocate backing arenas inside counted iterations.
  enum Fixture {
    InsertPool {
      data: WorkloadData,
      maps: Vec<SkipMap>,
      next: Cell<usize>,
    },
    MvccInsertPool {
      data: WorkloadData,
      maps: Vec<VersionedSkipMap>,
      next: Cell<usize>,
    },
    UnsyncInsertPool {
      data: WorkloadData,
      maps: Vec<UnsyncSkipMap>,
      next: Cell<usize>,
    },
    Read {
      data: WorkloadData,
      map: SkipMap,
    },
    RemoveHit {
      keys: Vec<[u8; KEY_LEN]>,
      map: SkipMap,
      next: Cell<usize>,
    },
    MvccRead {
      data: WorkloadData,
      map: VersionedSkipMap,
    },
    CustomComparator {
      keys: Vec<u64>,
      queries: Vec<usize>,
      map: SkipMap<LeU64, u64, By<ReverseU64>>,
    },
    ExpiresRead {
      data: WorkloadData,
      map: SkipMap<[u8], [u8], Ascend, Expires>,
    },
    UnsyncRead {
      data: WorkloadData,
      map: UnsyncSkipMap,
    },
    ListInsert {
      data: ListData,
      work: ListWork,
    },
    ListRead {
      data: ListData,
      map: Bytes<false>,
      work: ListWork,
      expected: u64,
    },
    ListReadVersions {
      data: ListData,
      map: Bytes<true>,
      work: ListWork,
      expected: u64,
    },
  }

  impl Fixture {
    #[cold]
    #[inline(never)]
    fn build(kind: CaseKind, pool_size: usize) -> Self {
      match kind {
        CaseKind::SeqInsert | CaseKind::RandInsert | CaseKind::GetOrInsert => {
          let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
          let cap = arena_capacity_for(INSERT_N);
          let maps = (0..pool_size)
            .map(|_| {
              Builder::new(cap)
                .with_seed(SEED_DEFAULT)
                .alloc::<SkipMap>()
                .expect("pre-allocate SkipMap")
            })
            .collect();
          Self::InsertPool {
            data,
            maps,
            next: Cell::new(0),
          }
        }
        CaseKind::MvccInsert => {
          let key_count = INSERT_N / 2;
          let data = WorkloadData::generate(key_count, 1, 1, 1);
          let cap = arena_capacity_for(key_count * 2);
          let maps = (0..pool_size)
            .map(|_| {
              Builder::new(cap)
                .with_seed(SEED_DEFAULT)
                .alloc::<VersionedSkipMap>()
                .expect("pre-allocate versioned SkipMap")
            })
            .collect();
          Self::MvccInsertPool {
            data,
            maps,
            next: Cell::new(0),
          }
        }
        CaseKind::UnsyncInsert => {
          let data = WorkloadData::generate(INSERT_N, 1, 1, 1);
          let cap = arena_capacity_for(INSERT_N);
          let maps = (0..pool_size)
            .map(|_| {
              Builder::new(cap)
                .with_seed(SEED_DEFAULT)
                .alloc::<UnsyncSkipMap>()
                .expect("pre-allocate unsync SkipMap")
            })
            .collect();
          Self::UnsyncInsertPool {
            data,
            maps,
            next: Cell::new(0),
          }
        }
        CaseKind::InsertOverwrite => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, 1, 1);
          let overwrite_bytes = pool_size * READ_QUERY_N * (VAL_LEN + 16);
          let cap = arena_capacity_for(READ_MAP_N) + (overwrite_bytes as u32);
          let map: SkipMap = Builder::new(cap)
            .with_seed(SEED_DEFAULT)
            .alloc()
            .expect("allocate overwrite SkipMap");
          for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
            map
              .insert(k.as_slice(), v.as_slice())
              .expect("populate overwrite SkipMap");
          }
          Self::Read { data, map }
        }
        CaseKind::RemoveHit => {
          let mut keys = Vec::with_capacity(REMOVE_MAP_N);
          let map: SkipMap = Builder::new(arena_capacity_for(REMOVE_MAP_N))
            .with_seed(SEED_DEFAULT)
            .alloc()
            .expect("allocate remove_hit SkipMap");
          for idx in 0..REMOVE_MAP_N {
            let k = rand_key(idx as u64);
            let v = value_for((idx % REMOVE_BATCH) as u64, 1);
            map
              .insert(k.as_slice(), v.as_slice())
              .expect("populate remove_hit SkipMap");
            keys.push(k);
          }
          Self::RemoveHit {
            keys,
            map,
            next: Cell::new(0),
          }
        }
        CaseKind::RangeShort => {
          let data =
            WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, SHORT_RANGE_WIDTH);
          let map = build_skl_fixture(&data);
          Self::Read { data, map }
        }
        CaseKind::GetHit
        | CaseKind::GetMiss
        | CaseKind::RangeScan
        | CaseKind::RemoveMiss
        | CaseKind::ScanBack
        | CaseKind::Seek
        | CaseKind::FirstLast => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_skl_fixture(&data);
          Self::Read { data, map }
        }
        CaseKind::MvccGetHit => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map = build_mvcc_fixture(&data);
          Self::MvccRead { data, map }
        }
        CaseKind::MvccGetOld | CaseKind::MvccMultiScan => {
          let data =
            WorkloadData::generate(MVCC_MULTI_KEYS, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let total_entries = MVCC_MULTI_KEYS * (MVCC_MULTI_VERSIONS as usize);
          let map: VersionedSkipMap = Builder::new(arena_capacity_for(total_entries))
            .with_seed(SEED_DEFAULT)
            .alloc()
            .expect("allocate multi-version SkipMap");
          for ver in 1..=MVCC_MULTI_VERSIONS {
            for (idx, k) in data.rand_keys.iter().enumerate() {
              let val = value_for(idx as u64, ver);
              map
                .insert(ver, k.as_slice(), val.as_slice())
                .expect("populate multi-version SkipMap");
            }
          }
          Self::MvccRead { data, map }
        }
        CaseKind::CustomComparator => {
          let mut keys = Vec::with_capacity(READ_MAP_N);
          let map: SkipMap<LeU64, u64, By<ReverseU64>> =
            Builder::with_comparator(arena_capacity_for(READ_MAP_N), By(ReverseU64))
              .with_seed(SEED_DEFAULT)
              .alloc()
              .expect("allocate custom comparator SkipMap");
          for i in 0..READ_MAP_N {
            let k = splitmix64((i as u64).wrapping_add(1));
            let v = splitmix64(k ^ 0x9e37_79b9_7f4a_7c15);
            map
              .insert(k, v)
              .expect("populate custom comparator SkipMap");
            keys.push(k);
          }
          let mut rng = SplitMix64::new(SEED_DEFAULT ^ 0x4355_5354_4f4d_0001);
          let mut queries = Vec::with_capacity(READ_QUERY_N);
          for _ in 0..READ_QUERY_N {
            queries.push(rng.next_usize(READ_MAP_N));
          }
          Self::CustomComparator { keys, queries, map }
        }
        CaseKind::ExpiresLive | CaseKind::ExpiresExpired => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, 1, 1);
          let map: SkipMap<[u8], [u8], Ascend, Expires> =
            Builder::new(arena_capacity_for(READ_MAP_N) + (READ_MAP_N as u32) * 16)
              .with_seed(SEED_DEFAULT)
              .alloc()
              .expect("allocate Expires SkipMap");
          for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
            map
              .insert_with_trailer(k.as_slice(), v.as_slice(), Expires::at(EXPIRY_TS))
              .expect("populate Expires SkipMap");
          }
          Self::ExpiresRead { data, map }
        }
        CaseKind::UnsyncGet | CaseKind::UnsyncScan => {
          let data = WorkloadData::generate(READ_MAP_N, READ_QUERY_N, RANGE_WINDOWS_N, RANGE_WIDTH);
          let map: UnsyncSkipMap = Builder::new(arena_capacity_for(READ_MAP_N))
            .with_seed(SEED_DEFAULT)
            .alloc()
            .expect("allocate unsync SkipMap");
          for (k, v) in data.rand_keys.iter().zip(data.values.iter()) {
            map
              .insert(k.as_slice(), v.as_slice())
              .expect("populate unsync SkipMap");
          }
          Self::UnsyncRead { data, map }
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
            Self::ListInsert { data, work }
          } else {
            let expected = data.expected(work);
            if versions {
              let map = list_populate(&data);
              Self::ListReadVersions {
                data,
                map,
                work,
                expected,
              }
            } else {
              let map = list_populate(&data);
              Self::ListRead {
                data,
                map,
                work,
                expected,
              }
            }
          }
        }
      }
    }
  }

  #[inline(never)]
  fn run_seq_insert(fixture: &Fixture) -> u64 {
    let Fixture::InsertPool { data, maps, next } = fixture else {
      unreachable!();
    };
    let slot = next.get();
    next.set(slot + 1);
    run_insert_into(
      black_box(&maps[slot]),
      black_box(&data.seq_keys),
      black_box(&data.values),
    )
  }

  #[inline(never)]
  fn run_rand_insert(fixture: &Fixture) -> u64 {
    let Fixture::InsertPool { data, maps, next } = fixture else {
      unreachable!();
    };
    let slot = next.get();
    next.set(slot + 1);
    run_insert_into(
      black_box(&maps[slot]),
      black_box(&data.rand_keys),
      black_box(&data.values),
    )
  }

  #[inline(never)]
  fn run_get_or_insert(fixture: &Fixture) -> u64 {
    let Fixture::InsertPool { data, maps, next } = fixture else {
      unreachable!();
    };
    let slot = next.get();
    next.set(slot + 1);
    run_get_or_insert_into(
      black_box(&maps[slot]),
      black_box(&data.rand_keys),
      black_box(&data.values),
    )
  }

  #[inline(never)]
  fn run_mvcc_insert(fixture: &Fixture) -> u64 {
    let Fixture::MvccInsertPool { data, maps, next } = fixture else {
      unreachable!();
    };
    let slot = next.get();
    next.set(slot + 1);
    run_mvcc_insert_into(black_box(&maps[slot]), black_box(&data.rand_keys), 2)
  }

  #[inline(never)]
  fn run_unsync_insert(fixture: &Fixture) -> u64 {
    let Fixture::UnsyncInsertPool { data, maps, next } = fixture else {
      unreachable!();
    };
    let slot = next.get();
    next.set(slot + 1);
    run_unsync_insert_into(
      black_box(&maps[slot]),
      black_box(&data.rand_keys),
      black_box(&data.values),
    )
  }

  #[inline(never)]
  fn run_get_hit(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    run_skl_get_hit(black_box(map), black_box(data))
  }

  #[inline(never)]
  fn run_get_miss(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    let misses = run_skl_get_miss(black_box(map), black_box(data));
    assert_eq!(misses as usize, READ_QUERY_N);
    misses
  }

  #[inline(never)]
  fn run_range_scan(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    run_skl_range_scan(black_box(map), black_box(data))
  }

  #[inline(never)]
  fn run_insert_overwrite(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut acc = 0u64;
    for &idx in &data.hit_queries {
      let prev = map
        .insert(data.rand_keys[idx].as_slice(), data.values[idx].as_slice())
        .expect("overwrite existing key")
        .expect("existing entry must be returned");
      acc = acc.wrapping_add(fold_bytes(prev.value()));
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_remove_hit(fixture: &Fixture) -> u64 {
    let Fixture::RemoveHit { keys, map, next } = fixture else {
      unreachable!();
    };
    let batch = next.get();
    next.set(batch + 1);
    let start = batch * REMOVE_BATCH;
    let map = black_box(map);
    let slice = black_box(&keys[start..start + REMOVE_BATCH]);
    let mut acc = 0u64;
    for k in slice {
      let removed = map
        .remove(k.as_slice())
        .expect("present key must be removed");
      acc = acc.wrapping_add(fold_bytes(removed.value()));
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_remove_miss(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut misses = 0u64;
    for &idx in &data.miss_queries {
      if map.remove(data.miss_keys[idx].as_slice()).is_none() {
        misses += 1;
      }
    }
    assert_eq!(misses as usize, READ_QUERY_N);
    black_box(misses)
  }

  #[inline(never)]
  fn run_scan_back(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut acc = 0u64;
    for (lo, hi) in &data.range_windows {
      for ent in map.range(lo.as_slice()..hi.as_slice()).rev() {
        acc = fold_ordered_entry(acc, ent.key(), ent.value());
      }
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_seek(fixture: &Fixture) -> u64 {
    let Fixture::Read { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut iter = map.iter();
    let half = data.miss_queries.len() / 2;
    let mut acc = 0u64;
    for &idx in &data.miss_queries[..half] {
      let k = data.miss_keys[idx].as_slice();
      if let Some(ent) = iter.seek_lower_bound(Bound::Included(k)) {
        acc = acc.wrapping_add(fold_bytes(ent.value()));
      }
    }
    for &idx in &data.miss_queries[half..] {
      let k = data.miss_keys[idx].as_slice();
      if let Some(ent) = iter.seek_upper_bound(Bound::Included(k)) {
        acc = acc.wrapping_add(fold_bytes(ent.value()));
      }
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_first_last(fixture: &Fixture) -> u64 {
    let Fixture::Read { map, .. } = fixture else {
      unreachable!();
    };
    let mut acc = 0u64;
    for _ in 0..READ_QUERY_N {
      let m = black_box(map);
      let first = m.first().expect("first entry must exist");
      let last = m.last().expect("last entry must exist");
      acc = fold_ordered_entry(acc, first.key(), first.value());
      acc = fold_ordered_entry(acc, last.key(), last.value());
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_custom_comparator(fixture: &Fixture) -> u64 {
    let Fixture::CustomComparator { keys, queries, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let keys = black_box(keys);
    let queries = black_box(queries);
    let mut acc = 0u64;
    for &idx in queries {
      let ent = map
        .get(keys[idx])
        .expect("custom comparator key must exist");
      acc = acc.wrapping_add(ent.value());
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_expires_live(fixture: &Fixture) -> u64 {
    let Fixture::ExpiresRead { data, map } = fixture else {
      unreachable!();
    };
    let view = black_box(map).valid_at(EXPIRY_TS - 1);
    let data = black_box(data);
    let mut acc = 0u64;
    for &idx in &data.hit_queries {
      let ent = view
        .get(data.rand_keys[idx].as_slice())
        .expect("entry before expiry must be visible");
      acc = acc.wrapping_add(fold_bytes(ent.value()));
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_expires_expired(fixture: &Fixture) -> u64 {
    let Fixture::ExpiresRead { data, map } = fixture else {
      unreachable!();
    };
    let view = black_box(map).valid_at(EXPIRY_TS);
    let data = black_box(data);
    let mut expired = 0u64;
    for &idx in &data.hit_queries {
      if view.get(data.rand_keys[idx].as_slice()).is_none() {
        expired += 1;
      }
    }
    assert_eq!(expired as usize, READ_QUERY_N);
    black_box(expired)
  }

  #[inline(never)]
  fn run_mvcc_get_hit(fixture: &Fixture) -> u64 {
    let Fixture::MvccRead { data, map } = fixture else {
      unreachable!();
    };
    run_skl_mvcc_get_hit(black_box(map), black_box(data))
  }

  #[inline(never)]
  fn run_mvcc_get_old(fixture: &Fixture) -> u64 {
    let Fixture::MvccRead { data, map } = fixture else {
      unreachable!();
    };
    let view = black_box(map).at(2);
    let data = black_box(data);
    let mut acc = 0u64;
    for &idx in &data.hit_queries {
      let ent = view
        .get(data.rand_keys[idx].as_slice())
        .expect("older version must be visible");
      assert_eq!(ent.version(), 2);
      acc = acc.wrapping_add(fold_bytes(ent.value()));
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_mvcc_multi_scan(fixture: &Fixture) -> u64 {
    let Fixture::MvccRead { data, map } = fixture else {
      unreachable!();
    };
    let view = black_box(map).at(3);
    let data = black_box(data);
    let mut acc = 0u64;
    for (lo, hi) in &data.range_windows {
      for ent in view.range(lo.as_slice()..hi.as_slice()) {
        assert_eq!(ent.version(), 3);
        acc = fold_ordered_entry(acc, ent.key(), ent.value());
      }
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_unsync_get(fixture: &Fixture) -> u64 {
    let Fixture::UnsyncRead { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut acc = 0u64;
    for &idx in &data.hit_queries {
      let ent = map
        .get(data.rand_keys[idx].as_slice())
        .expect("unsync hit query must find key");
      acc = acc.wrapping_add(fold_bytes(ent.value()));
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_unsync_scan(fixture: &Fixture) -> u64 {
    let Fixture::UnsyncRead { data, map } = fixture else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let mut acc = 0u64;
    for (lo, hi) in &data.range_windows {
      for ent in map.range(lo.as_slice()..hi.as_slice()) {
        acc = fold_ordered_entry(acc, ent.key(), ent.value());
      }
    }
    black_box(acc)
  }

  #[inline(never)]
  fn run_list_insert_plain(fixture: &Fixture) -> u64 {
    let Fixture::ListInsert { data, work } = fixture else {
      unreachable!();
    };
    list_insert::<false>(black_box(data), *work)
  }

  #[inline(never)]
  fn run_list_insert_mvcc(fixture: &Fixture) -> u64 {
    let Fixture::ListInsert { data, work } = fixture else {
      unreachable!();
    };
    list_insert::<true>(black_box(data), *work)
  }

  #[inline(never)]
  fn run_list_read_plain(fixture: &Fixture) -> u64 {
    let Fixture::ListRead {
      data,
      map,
      work,
      expected,
    } = fixture
    else {
      unreachable!();
    };
    let found = list_read(black_box(map), black_box(data), *work);
    assert_eq!(found, *expected);
    found
  }

  #[inline(never)]
  fn run_list_read_mvcc(fixture: &Fixture) -> u64 {
    let Fixture::ListReadVersions {
      data,
      map,
      work,
      expected,
    } = fixture
    else {
      unreachable!();
    };
    let found = list_read(black_box(map), black_box(data), *work);
    assert_eq!(found, *expected);
    found
  }

  #[inline(never)]
  fn run_list_scan_back_plain(fixture: &Fixture) -> u64 {
    let Fixture::ListRead {
      data,
      map,
      expected,
      ..
    } = fixture
    else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let found = data.starts.iter().fold(0u64, |sum, &first| {
      let start = Bound::Included(data.sorted[first].as_slice());
      let end = Bound::Excluded(data.sorted[first + RANGE_WIDTH].as_slice());
      let entries = map.range(2, start, end);
      let part = entries.rev().fold(0u64, |acc, (key, value)| {
        acc.rotate_left(1).wrapping_add(list_digest(key, value))
      });
      sum.wrapping_add(part)
    });
    assert_eq!(found, *expected);
    found
  }

  #[inline(never)]
  fn run_list_scan_back_mvcc(fixture: &Fixture) -> u64 {
    let Fixture::ListReadVersions {
      data,
      map,
      expected,
      ..
    } = fixture
    else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let found = data.starts.iter().fold(0u64, |sum, &first| {
      let start = Bound::Included(data.sorted[first].as_slice());
      let end = Bound::Excluded(data.sorted[first + RANGE_WIDTH].as_slice());
      let entries = map.range(2, start, end);
      let part = entries.rev().fold(0u64, |acc, (key, value)| {
        acc.rotate_left(1).wrapping_add(list_digest(key, value))
      });
      sum.wrapping_add(part)
    });
    assert_eq!(found, *expected);
    found
  }

  #[inline(never)]
  fn run_list_read_short_plain(fixture: &Fixture) -> u64 {
    let Fixture::ListRead {
      data,
      map,
      expected,
      ..
    } = fixture
    else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let found = list_sum(map.range(
      2,
      Bound::Included(data.sorted[5].as_slice()),
      Bound::Excluded(data.sorted[15].as_slice()),
    ));
    assert_eq!(found, *expected);
    found
  }

  #[inline(never)]
  fn run_list_read_short_mvcc(fixture: &Fixture) -> u64 {
    let Fixture::ListReadVersions {
      data,
      map,
      expected,
      ..
    } = fixture
    else {
      unreachable!();
    };
    let map = black_box(map);
    let data = black_box(data);
    let found = list_sum(map.range(
      2,
      Bound::Included(data.sorted[5].as_slice()),
      Bound::Excluded(data.sorted[15].as_slice()),
    ));
    assert_eq!(found, *expected);
    found
  }

  fn runner_for(kind: CaseKind) -> fn(&Fixture) -> u64 {
    match kind {
      CaseKind::SeqInsert => run_seq_insert,
      CaseKind::RandInsert => run_rand_insert,
      CaseKind::MvccInsert => run_mvcc_insert,
      CaseKind::GetHit => run_get_hit,
      CaseKind::GetMiss => run_get_miss,
      CaseKind::RangeScan | CaseKind::RangeShort => run_range_scan,
      CaseKind::MvccGetHit => run_mvcc_get_hit,
      CaseKind::InsertOverwrite => run_insert_overwrite,
      CaseKind::GetOrInsert => run_get_or_insert,
      CaseKind::RemoveHit => run_remove_hit,
      CaseKind::RemoveMiss => run_remove_miss,
      CaseKind::ScanBack => run_scan_back,
      CaseKind::Seek => run_seek,
      CaseKind::FirstLast => run_first_last,
      CaseKind::CustomComparator => run_custom_comparator,
      CaseKind::ExpiresLive => run_expires_live,
      CaseKind::ExpiresExpired => run_expires_expired,
      CaseKind::MvccGetOld => run_mvcc_get_old,
      CaseKind::MvccMultiScan => run_mvcc_multi_scan,
      CaseKind::UnsyncGet => run_unsync_get,
      CaseKind::UnsyncInsert => run_unsync_insert,
      CaseKind::UnsyncScan => run_unsync_scan,
      CaseKind::List {
        versions: false,
        work,
        ..
      } if work.is_insert() => run_list_insert_plain,
      CaseKind::List {
        versions: true,
        work,
        ..
      } if work.is_insert() => run_list_insert_mvcc,
      CaseKind::List {
        versions: false,
        work: ListWork::ScanBack,
        ..
      } => run_list_scan_back_plain,
      CaseKind::List {
        versions: true,
        work: ListWork::ScanBack,
        ..
      } => run_list_scan_back_mvcc,
      CaseKind::List {
        versions: false,
        work: ListWork::RangeShort,
        ..
      } => run_list_read_short_plain,
      CaseKind::List {
        versions: true,
        work: ListWork::RangeShort,
        ..
      } => run_list_read_short_mvcc,
      CaseKind::List {
        versions: false, ..
      } => run_list_read_plain,
      CaseKind::List { versions: true, .. } => run_list_read_mvcc,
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
      let run = runner_for(case.kind);
      let fixture = Fixture::build(case.kind, 2);
      let first = run(&fixture);
      let second = run(&fixture);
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
      let run = runner_for(case.kind);
      let fixture = Fixture::build(case.kind, WARMUP_ITERS + 2);
      for _ in 0..WARMUP_ITERS {
        black_box(run(black_box(&fixture)));
      }
      let (sum1, stats1) = measure_alloc(|| run(black_box(&fixture)));
      let (sum2, stats2) = measure_alloc(|| run(black_box(&fixture)));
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
      let run = runner_for(case.kind);
      let fixture = Fixture::build(case.kind, WARMUP_ITERS + 1);
      for _ in 0..WARMUP_ITERS {
        black_box(run(black_box(&fixture)));
      }
      let (_, stats) = measure_alloc(|| run(black_box(&fixture)));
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
    let run = runner_for(case.kind);
    if WARMUP_ITERS + iters > WRITE_POOL {
      eprintln!(
        "iterations ({iters}) exceeds pre-allocated pool limit ({})",
        WRITE_POOL - WARMUP_ITERS
      );
      process::exit(2);
    }
    // Use a fixed pool size independent of `iters` so k1/k2 Callgrind differencing cancels
    // fixture construction and teardown identically across both runs.
    let fixture = Fixture::build(case.kind, WRITE_POOL);
    for _ in 0..WARMUP_ITERS {
      black_box(run(black_box(&fixture)));
    }
    let mut checksum = 0u64;
    for _ in 0..iters {
      checksum = checksum.wrapping_add(black_box(run(black_box(&fixture))));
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
