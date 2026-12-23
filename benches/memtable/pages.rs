//! What the pages under a map's arena cost: `skl`'s map in an anonymous mapping as it comes, with
//! its pages there beforehand, and with huge pages that are there beforehand.
//!
//! These rows run only if `SKL_BENCH_MAPS` names `pages`. The huge ones need pages that were set
//! aside, as `sysctl vm.nr_hugepages` does.

use std::{
  fs,
  hint::black_box,
  time::{Duration, Instant},
};

use skl::generic::{
  unique::{sync::SkipMap, Map as _},
  Ascend, Builder,
};

use super::{arena_size, digest, value_of, Bench, Data};

/// A huge page where pages are 4 KiB, asked for by its number of bits. A mapping of huge pages is a
/// multiple of one long, and all mappings here are as long as each other.
const HUGE_PAGE_BITS: u8 = 21;

type Map = SkipMap<[u8], [u8]>;

fn map(entries: usize, populate: bool, huge: bool) -> std::io::Result<Map> {
  Builder::<Ascend>::new()
    .with_capacity(arena_size(entries).next_multiple_of(1 << HUGE_PAGE_BITS))
    .with_populate(populate)
    .with_huge(huge.then_some(HUGE_PAGE_BITS))
    .map_anon()
}

fn fill(map: &Map, data: &Data) {
  for key in data.keys.iter() {
    map.insert(key, value_of(key).as_slice()).unwrap();
  }
}

fn huge_pages_in_use() -> u64 {
  let meminfo = fs::read_to_string("/proc/meminfo").unwrap_or_default();
  let field = |name: &str| {
    let value = meminfo.lines().find_map(|line| line.strip_prefix(name));
    value
      .and_then(|value| value.trim().parse::<u64>().ok())
      .unwrap_or(0)
  };
  field("HugePages_Total:") - field("HugePages_Free:")
}

pub(super) fn rows(bench: &mut Bench<'_>) {
  let data = bench.data;
  let entries = data.entries();
  let wanted = data.keys.digest(0..entries);
  for (name, populate, huge) in [
    ("plain", false, false),
    ("populate", true, false),
    ("huge_populate", true, true),
  ] {
    if let Err(error) = map(entries, populate, huge) {
      println!(
        "latency/{}/{entries}/{name}: no mapping: {error}",
        data.name
      );
      continue;
    }
    let new = || map(entries, populate, huge).unwrap();

    bench.row("pages_insert_random", entries, |group| {
      group.bench_function(name, |b| {
        b.iter_custom(|iters| {
          let mut took = Duration::ZERO;
          for _ in 0..iters {
            let map = new();
            let start = Instant::now();
            fill(&map, data);
            took += start.elapsed();
            assert_eq!(digest_all!(map.iter(), raw_key, raw_value), wanted);
          }
          took
        })
      });
    });
    bench.row("pages_get_hit", entries, |group| {
      let map = new();
      fill(&map, data);
      group.bench_function(name, |b| {
        b.iter(|| {
          let found = black_box(&data.hits).iter().fold(0, |sum: u64, key| {
            let ent = map.get(key).unwrap();
            sum.wrapping_add(digest(ent.raw_key(), ent.raw_value()))
          });
          assert_eq!(found, wanted);
        })
      });
    });

    // Every single insert into a fresh map, as many maps as give two million inserts.
    let fresh = (2_000_000 / entries).max(2);
    let mut nanos = Vec::with_capacity(fresh * entries);
    let mut huge_pages = 0;
    for _ in 0..fresh {
      let map = new();
      for key in data.keys.iter() {
        let value = value_of(key);
        let start = Instant::now();
        map.insert(key, value.as_slice()).unwrap();
        nanos.push(start.elapsed().as_nanos() as u64);
      }
      huge_pages = huge_pages_in_use();
    }
    nanos.sort_unstable();
    let at = |per_mille: usize| nanos[(nanos.len() - 1) * per_mille / 1_000];
    println!(
      "latency/{}/{entries}/{name}: p50 {} p99 {} p99.9 {} longest {} ns of {} inserts, \
       huge pages in use {huge_pages}",
      data.name,
      at(500),
      at(990),
      at(999),
      at(1_000),
      nanos.len(),
    );
  }
}
