//! A memtable as a storage engine uses one: every write has a number of its own, a reader asks what
//! a key had at a number, and a flush reads every version.
//!
//! Neither map allocates for an insert. The list copies keys and values into its arena. For `artmap`
//! they are copied into an arena here, and the map keeps a small `Copy` type that points to them.

#![allow(
  single_use_lifetimes,
  reason = "`'_` is not accepted inside argument-position `impl Trait`"
)]

use std::{
  borrow::Borrow,
  hint::black_box,
  ops::Bound,
  ptr, slice,
  sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed},
  time::Duration,
};

use artmap::{ArenaVersionedArtMap, AsBytes};
use skl::__list::Bytes;

use super::{
  add_back, arena_size, chosen, digest, time_threads, value_of, Bench, Data, SplitMix64, SCANS,
  THREAD_INSERTS, VALUE_LEN, WRITERS,
};

const BATCH: usize = 100;
/// The entries of one range.
const RANGE: usize = 100;
/// The writes of the one key that is written again and again.
const HOT: usize = 10_000;
const OLD_READS: usize = 256;

/// A write: its number, its key and its value.
type Write<'a> = (u64, &'a [u8], [u8; VALUE_LEN]);

trait Memtable: Sized + Sync {
  const NAME: &'static str;
  /// Another table is the same memtable and has the rows that only read.
  const ONLY_WRITES: bool = false;

  /// An empty memtable with room for `writes`.
  fn new(writes: usize, key_len: usize) -> Self;

  /// The writes of one thread.
  fn write<'k>(&self, writes: impl Iterator<Item = Write<'k>>);

  /// The first eight bytes of the value that a reader at `number` sees.
  fn get(&self, key: &[u8], number: u64) -> Option<u64>;

  /// The digest of the newest version of every key.
  fn newest(&self) -> u64;

  /// The digest of every version of every key, and of its number.
  fn flush(&self) -> u64;

  /// The digest of the newest entries from `from` until `to`, walked backwards.
  fn range_back(&self, from: &[u8], to: &[u8]) -> u64;

  /// The bytes that are taken.
  fn used(&self) -> usize;

  /// The bytes that have to be free before `writes` are let in.
  fn room(writes: usize, key_len: usize) -> usize;
}

fn first_word(value: &[u8]) -> u64 {
  u64::from_le_bytes(value[..8].try_into().unwrap())
}

/// The new list. A writer takes memory for one entry at a time from the arena that all share.
struct List(Bytes<true>);

impl Memtable for List {
  const NAME: &'static str = "skl_list_mvcc";

  fn new(writes: usize, _key_len: usize) -> Self {
    Self(Bytes::new(arena_size(writes)))
  }

  fn write<'k>(&self, writes: impl Iterator<Item = Write<'k>>) {
    for (number, key, value) in writes {
      self.0.insert(number, key, &value);
    }
  }

  fn get(&self, key: &[u8], number: u64) -> Option<u64> {
    let (_, value) = self.0.get(number, key)?;
    Some(first_word(value))
  }

  fn newest(&self) -> u64 {
    let entries = self.0.range(u64::MAX, Bound::Unbounded, Bound::Unbounded);
    entries.fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key, value))
    })
  }

  fn flush(&self) -> u64 {
    let entries = self.0.all_versions();
    entries.fold(0, |sum: u64, (key, number, value)| {
      sum.wrapping_add(digest(key, value)).wrapping_add(number)
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = self
      .0
      .range(u64::MAX, Bound::Included(from), Bound::Excluded(to));
    let entries = range.rev();
    entries.fold(0, |sum, (key, value)| add_back(sum, digest(key, value)))
  }

  fn used(&self) -> usize {
    self.0.allocated()
  }

  fn room(writes: usize, key_len: usize) -> usize {
    writes * Bytes::<true>::max_insert_bytes(key_len, VALUE_LEN)
  }
}

/// The same list. A writer has a chunk of the arena for itself.
struct ListWriter(List);

impl Memtable for ListWriter {
  const NAME: &'static str = "skl_list_writer";
  const ONLY_WRITES: bool = true;

  fn new(writes: usize, key_len: usize) -> Self {
    Self(List::new(writes, key_len))
  }

  fn write<'k>(&self, writes: impl Iterator<Item = Write<'k>>) {
    self.0 .0.insert_numbered(writes);
  }

  fn get(&self, key: &[u8], number: u64) -> Option<u64> {
    self.0.get(key, number)
  }

  fn newest(&self) -> u64 {
    self.0.newest()
  }

  fn flush(&self) -> u64 {
    self.0.flush()
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    self.0.range_back(from, to)
  }

  fn used(&self) -> usize {
    self.0.used()
  }

  fn room(writes: usize, key_len: usize) -> usize {
    List::room(writes, key_len)
  }
}

/// Bytes that a memtable keeps: copied in once and never moved.
struct Store {
  base: *mut u8,
  capacity: usize,
  used: AtomicUsize,
}

// SAFETY: A byte is written by the one thread that reserved it, before that thread hands out a
// pointer to it, and it does not change afterwards.
unsafe impl Send for Store {}
// SAFETY: As above.
unsafe impl Sync for Store {}

impl Store {
  fn new(capacity: usize) -> Self {
    let bytes = vec![0u8; capacity].into_boxed_slice();
    Self {
      base: Box::into_raw(bytes).cast(),
      capacity,
      used: AtomicUsize::new(0),
    }
  }

  /// Takes `len` bytes for the caller alone.
  fn reserve(&self, len: usize) -> *mut u8 {
    let at = self.used.fetch_add(len, Relaxed);
    assert!(at + len <= self.capacity, "the store is full");
    // SAFETY: The bytes from `at` on lie in the store.
    unsafe { self.base.add(at) }
  }
}

impl Drop for Store {
  fn drop(&mut self) {
    let bytes = ptr::slice_from_raw_parts_mut(self.base, self.capacity);
    // SAFETY: These are the pointer and the length of the box of `new`.
    drop(unsafe { Box::from_raw(bytes) });
  }
}

/// Bytes in a `Store`.
#[derive(Clone, Copy)]
struct Stored {
  at: *const u8,
  len: u32,
}

// SAFETY: The bytes do not change, and the store lives longer than the map that has this.
unsafe impl Send for Stored {}
// SAFETY: As above.
unsafe impl Sync for Stored {}

impl Stored {
  /// Copies `bytes` to `to`.
  ///
  /// # Safety
  /// `to` has room for `bytes` and was reserved for this call alone.
  unsafe fn copy(to: *mut u8, bytes: &[u8]) -> Self {
    to.copy_from_nonoverlapping(bytes.as_ptr(), bytes.len());
    Self {
      at: to,
      len: bytes.len() as u32,
    }
  }
}

impl AsBytes for Stored {
  #[inline]
  fn as_bytes(&self) -> &[u8] {
    // SAFETY: `at` and `len` are of bytes in a store that is alive.
    unsafe { slice::from_raw_parts(self.at, self.len as usize) }
  }
}

impl Borrow<[u8]> for Stored {
  #[inline]
  fn borrow(&self) -> &[u8] {
    self.as_bytes()
  }
}

/// `artmap`'s map with versions, in an arena. The map is before the store, so it is dropped first.
struct Artmap {
  map: ArenaVersionedArtMap<Stored, Stored>,
  store: Store,
}

impl Memtable for Artmap {
  const NAME: &'static str = "artmap_mvcc";

  fn new(writes: usize, key_len: usize) -> Self {
    Self {
      map: ArenaVersionedArtMap::with_capacity(arena_size(2 * writes) as usize),
      // Each of the threads can leave most of a batch unused.
      store: Store::new((writes + 8 * BATCH) * (key_len + VALUE_LEN)),
    }
  }

  fn write<'k>(&self, writes: impl Iterator<Item = Write<'k>>) {
    let mut room = ptr::null_mut::<u8>();
    let mut left = 0;
    for (number, key, value) in writes {
      let len = key.len() + value.len();
      if left == 0 {
        room = self.store.reserve(BATCH * len);
        left = BATCH;
      }
      // SAFETY: `room` has `left` times `len` bytes that were reserved for this thread.
      let (key, value) = unsafe {
        let stored = (
          Stored::copy(room, key),
          Stored::copy(room.add(key.len()), &value),
        );
        room = room.add(len);
        stored
      };
      left -= 1;
      assert!(self.map.try_insert(key, number, value).is_ok());
    }
  }

  fn get(&self, key: &[u8], number: u64) -> Option<u64> {
    let (_, value) = self.map.get_version_le(key, number)?;
    Some(first_word(value.as_bytes()))
  }

  fn newest(&self) -> u64 {
    self.map.iter().fold(0, |sum: u64, ent| {
      sum.wrapping_add(digest(ent.key().as_bytes(), ent.value().as_bytes()))
    })
  }

  fn flush(&self) -> u64 {
    self.map.iter().fold(0, |sum, ent| {
      let key = ent.key().as_bytes();
      ent.versions().fold(sum, |sum: u64, version| {
        let value = version.value.unwrap().as_bytes();
        sum
          .wrapping_add(digest(key, value))
          .wrapping_add(version.version)
      })
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.map.range::<_, [u8]>(range).rev();
    entries.fold(0, |sum, ent| {
      let (key, value) = (ent.key().as_bytes(), ent.value().as_bytes());
      add_back(sum, digest(key, value))
    })
  }

  fn used(&self) -> usize {
    self.map.arena().size() + self.store.used.load(Relaxed)
  }

  fn room(writes: usize, key_len: usize) -> usize {
    let nodes = ArenaVersionedArtMap::<Stored, Stored>::max_insert_bytes(key_len);
    writes * (nodes + key_len + VALUE_LEN)
  }
}

/// A memtable with room for `writes` that has the keys of the data, numbered from 1.
fn filled<M: Memtable>(data: &Data, writes: usize) -> M {
  let memtable = M::new(writes, data.keys.key_len);
  let keys = data.keys.iter().zip(1..);
  memtable.write(keys.map(|(key, number)| (number, key, value_of(key))));
  memtable
}

/// The writes of thread `t`. Each batch of them takes the next numbers, as a commit does.
fn batches<'a>(
  data: &'a Data,
  t: usize,
  numbers: &'a AtomicU64,
) -> impl Iterator<Item = Write<'a>> {
  let keys = data.more.part(t * THREAD_INSERTS..(t + 1) * THREAD_INSERTS);
  let mut first = 0;
  keys.enumerate().map(move |(i, key)| {
    if i % BATCH == 0 {
      first = numbers.fetch_add(BATCH as u64, Relaxed);
    }
    (first + (i % BATCH) as u64, key, value_of(key))
  })
}

/// The value of the hot key at a number.
fn hot_value(number: u64) -> [u8; VALUE_LEN] {
  let mut value = [0; VALUE_LEN];
  value[..8].copy_from_slice(&number.to_le_bytes());
  value[8..].copy_from_slice(&number.to_le_bytes());
  value
}

pub(super) fn rows(bench: &mut Bench<'_>) {
  rows_of::<List>(bench);
  rows_of::<ListWriter>(bench);
  rows_of::<Artmap>(bench);
}

fn rows_of<M: Memtable>(bench: &mut Bench<'_>) {
  if !chosen(M::NAME) {
    return;
  }
  let data = bench.data;
  let entries = data.entries();

  for (work, threads) in [
    ("memtable_batch_100_1_thread", 1),
    ("memtable_batch_100_4_threads", WRITERS),
  ] {
    let inserts = threads * THREAD_INSERTS;
    let wanted = data
      .keys
      .digest(0..entries)
      .wrapping_add(data.more.digest(0..inserts));
    bench.row(work, inserts, |group| {
      group.bench_function(M::NAME, |b| {
        b.iter_custom(|iters| {
          let mut took = Duration::ZERO;
          for _ in 0..iters {
            let memtable = filled::<M>(data, entries + inserts);
            let numbers = AtomicU64::new(entries as u64 + 1);
            took += time_threads(threads, |t| memtable.write(batches(data, t, &numbers)));
            assert_eq!(memtable.newest(), wanted);
          }
          took
        })
      });
    });
  }
  if M::ONLY_WRITES {
    return;
  }

  let key_len = data.keys.key_len;
  let memtable = filled::<M>(data, entries + HOT);
  let used = memtable.used();
  println!(
    "memory/{}/{entries}/{}: {used} bytes, {:.1} for an entry with {} of key and value; {} bytes \
     free for a batch of 1000",
    data.name,
    M::NAME,
    used as f64 / entries as f64,
    key_len + VALUE_LEN,
    M::room(1_000, key_len),
  );

  // What every read of an engine asks first.
  bench.row("memtable_get_miss", entries, |group| {
    group.bench_function(M::NAME, |b| {
      b.iter(|| {
        let mut keys = black_box(&data.misses).iter();
        assert!(keys.all(|key| memtable.get(key, u64::MAX).is_none()));
      })
    });
  });

  let mut rng = SplitMix64::new(0x7363_616e);
  let scans: Vec<usize> = (0..SCANS)
    .map(|_| rng.next_usize(entries - RANGE))
    .collect();
  let wanted = scans
    .iter()
    .map(|&first| data.sorted.digest_back(first..first + RANGE))
    .fold(0, u64::wrapping_add);
  bench.row("memtable_range_back", SCANS * RANGE, |group| {
    group.bench_function(M::NAME, |b| {
      b.iter(|| {
        let found = black_box(&scans)
          .iter()
          .map(|&first| {
            let (from, to) = (data.sorted.get(first), data.sorted.get(first + RANGE));
            memtable.range_back(from, to)
          })
          .fold(0, u64::wrapping_add);
        assert_eq!(found, wanted);
      })
    });
  });

  let hot = data.more.get(0);
  let first = entries as u64 + 1;
  let hot_numbers = first..first + HOT as u64;
  memtable.write(hot_numbers.map(|number| (number, hot, hot_value(number))));
  let old: Vec<u64> = (0..OLD_READS)
    .map(|_| first + rng.next_usize(HOT) as u64)
    .collect();
  let wanted = old.iter().sum::<u64>();
  bench.row("memtable_old_read", OLD_READS, |group| {
    group.bench_function(M::NAME, |b| {
      b.iter(|| {
        let found = black_box(&old)
          .iter()
          .map(|&number| memtable.get(hot, number).unwrap())
          .sum::<u64>();
        assert_eq!(found, wanted);
      })
    });
  });

  let loaded = data
    .keys
    .iter()
    .zip(1..)
    .fold(0, |sum: u64, (key, number)| {
      sum
        .wrapping_add(digest(key, &value_of(key)))
        .wrapping_add(number)
    });
  let wanted = (first..first + HOT as u64).fold(loaded, |sum, number| {
    sum
      .wrapping_add(digest(hot, &hot_value(number)))
      .wrapping_add(number)
  });
  bench.row("memtable_flush", entries + HOT, |group| {
    group.bench_function(M::NAME, |b| {
      b.iter(|| assert_eq!(black_box(&memtable).flush(), wanted))
    });
  });
}
