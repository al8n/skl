//! Many threads in one list.

use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::{collections::BTreeMap, sync::Barrier, thread, vec::Vec};

use rarena_allocator::offset::Allocator;

use crate::{
  list::{Ascend, Descend, Edge, Existing, Key, List, Order, Put, Shared, Source, Walk},
  splitmix64,
};

use super::{
  list,
  model::{Given, Random},
  search::Plain,
};

const THREADS: usize = 4;

/// How often a thread does what it does.
const fn times(native: usize, miri: usize) -> usize {
  if cfg!(miri) {
    miri
  } else {
    native
  }
}

fn height(random: &Random) -> usize {
  let mut height = 1;
  while height < 8 && random.one_in(2) {
    height += 1;
  }
  height
}

/// Inserts with the arena or with a chunk of it. The value is a number that nobody else inserts.
fn put<'a, O: Order, const VERSIONS: bool>(
  list: &'a List<O, Shared, VERSIONS>,
  random: &Random,
  version: u64,
  key: impl Source,
  value: Option<u64>,
  existing: Existing,
) -> Put<'a, O, Shared, VERSIONS> {
  let value = value.map(u64::to_le_bytes);
  let value = value.as_ref().map(<[u8; 8]>::as_slice);
  // SAFETY: This is the arena of the list.
  let put = unsafe {
    list.insert(
      &mut list.arena(),
      height(random),
      version,
      key,
      value,
      existing,
    )
  };
  let Ok(put) = put else {
    panic!("the arena is full");
  };
  put
}

fn number(value: &[u8]) -> u64 {
  u64::from_le_bytes(value.try_into().unwrap())
}

/// All threads insert the same few keys. Each value that was ever there comes out exactly once: from
/// the insert that replaced it, or from the list at the end.
fn same_keys<O: Order + Sync + Send, const VERSIONS: bool>(order: O) {
  let rounds = times(4_000, 25);
  let list: List<O, Shared, VERSIONS> = list(8 << 20, order);
  let ready = Barrier::new(THREADS);
  let new = AtomicUsize::new(0);
  let mut seen: Vec<u64> = Vec::new();
  thread::scope(|s| {
    let threads: Vec<_> = (0..THREADS)
      .map(|t| {
        let (list, ready, new) = (&list, &ready, &new);
        s.spawn(move || {
          let random = Random::new(t as u64);
          let mut seen = Vec::new();
          ready.wait();
          for i in 0..rounds {
            let mine = (t * rounds + i) as u64;
            let key = [b'k', random.below(6) as u8, 0, 0];
            let key = &key[..2 + random.below(3)];
            let version = random.below(3) as u64;
            let put = if random.one_in(2) {
              put(list, &random, version, key, Some(mine), Existing::Replace)
            } else {
              let key = Given::Later(key);
              put(list, &random, version, key, Some(mine), Existing::Replace)
            };
            match put {
              Put::New(_) => {
                new.fetch_add(1, Relaxed);
              }
              Put::Replaced(entry) => seen.push(number(entry.value().unwrap())),
              Put::Kept(_) => panic!("an insert that changes nothing"),
            }
          }
          seen
        })
      })
      .collect();
    for thread in threads {
      seen.extend(thread.join().unwrap());
    }
  });

  list.check().unwrap();
  assert_eq!(list.len(), new.into_inner());
  let edge: Option<&Edge<Key<'_, O>>> = None;
  let mut walk = Walk::<_, _, VERSIONS, true>::new(&list, u64::MAX);
  while let Some(entry) = walk.next(edge, edge) {
    seen.push(number(entry.value().unwrap()));
  }
  seen.sort_unstable();
  let all: Vec<u64> = (0..(THREADS * rounds) as u64).collect();
  assert_eq!(seen, all);
}

#[test]
fn every_value_is_there_once() {
  same_keys::<_, false>(Ascend);
  same_keys::<_, true>(Descend);
  same_keys::<_, true>(Plain);
}

/// Many threads want to give a removed entry a value, and leave one that is there. One of them is the
/// first, and all others get its value.
#[test]
fn one_thread_is_the_first() {
  let list: List<_, Shared, false> = list(1 << 20, Ascend);
  let random = Random::new(7);
  let ready = Barrier::new(THREADS);
  let rounds = times(3_000, 15);
  let first = AtomicUsize::new(0);
  let put = |random: &Random, value, existing| {
    let put = put(&list, random, 0, &b"k"[..], value, existing);
    let (Put::New(entry) | Put::Replaced(entry) | Put::Kept(entry)) = put;
    (entry.value().map(number), matches!(put, Put::Kept(_)))
  };
  put(&random, Some(0), Existing::Replace);
  thread::scope(|s| {
    for t in 0..THREADS {
      let (put, ready, first) = (&put, &ready, &first);
      s.spawn(move || {
        let random = Random::new(t as u64);
        for round in 0..rounds {
          if ready.wait().is_leader() {
            put(&random, None, Existing::Replace);
          }
          ready.wait();
          let mine = (round * THREADS + t) as u64;
          let (value, kept) = put(&random, Some(mine), Existing::Keep);
          if kept {
            // Somebody else's, from this round.
            let value = value.unwrap() as usize;
            assert!(value != mine as usize && value / THREADS == round);
          } else {
            assert_eq!(value, None);
            first.fetch_add(1, Relaxed);
          }
        }
      });
    }
  });
  assert_eq!(first.into_inner(), rounds);
  list.check().unwrap();
}

/// Threads insert, replace and remove, and others look on: what they see is in order in both
/// directions, whole, and never less than what was there before.
#[test]
fn readers_see_a_list_at_any_time() {
  let inserts = times(6_000, 30);
  let list: List<_, Shared, true> = list(16 << 20, Ascend);
  let random = Random::new(0);
  let old: Vec<[u8; 8]> = (0..times(300, 6) as u64)
    .map(|i| splitmix64(i).to_be_bytes())
    .collect();
  for key in &old {
    put(
      &list,
      &random,
      1,
      &key[..],
      Some(number(key)),
      Existing::Keep,
    );
  }

  let writing = AtomicUsize::new(2);
  let ready = Barrier::new(THREADS);
  thread::scope(|s| {
    for t in 0..2 {
      let (list, old, writing, ready) = (&list, &old, &writing, &ready);
      s.spawn(move || {
        let random = Random::new(t + 1);
        ready.wait();
        for i in 0..inserts as u64 {
          let new = splitmix64((t + 1) << 32 | i).to_be_bytes();
          let key = if random.one_in(3) {
            &old[random.below(old.len())]
          } else {
            &new
          };
          // The old ones keep a value in every version, and it is the same number.
          let version = 1 + random.below(5) as u64;
          let value = Some(number(key));
          put(list, &random, version, &key[..], value, Existing::Replace);
          if key == &new {
            put(list, &random, version, &key[..], None, Existing::Replace);
          }
        }
        writing.fetch_sub(1, Relaxed);
      });
    }

    for t in 0..2 {
      let (list, old, writing, ready) = (&list, &old, &writing, &ready);
      s.spawn(move || {
        let random = Random::new(t + 10);
        let edge: Option<&Edge<Key<'_, Ascend>>> = None;
        ready.wait();
        let mut last_round = false;
        loop {
          let mut before: Option<&[u8]> = None;
          let mut found = 0;
          let mut walk = Walk::<_, _, true, false>::new(list, 1 + random.below(5) as u64);
          while let Some(entry) = if t == 0 {
            walk.next(edge, edge)
          } else {
            walk.next_back(edge, edge)
          } {
            let key = entry.key();
            assert_eq!(number(entry.value().unwrap()), number(key));
            let in_order =
              before.is_none_or(|before| if t == 0 { before < key } else { before > key });
            assert!(in_order);
            before = Some(key);
            found += usize::from(old.iter().any(|old| old == key));
          }
          assert_eq!(found, old.len());

          let key = &old[random.below(old.len())];
          let entry = list.get(&Key::new(key, &Ascend), 3).unwrap();
          assert_eq!(
            (entry.key(), number(entry.value().unwrap())),
            (&key[..], number(key))
          );
          if last_round {
            break;
          }
          last_round = writing.load(Relaxed) == 0;
        }
      });
    }
  });
  list.check().unwrap();
}

/// A thread that has seen an entry anywhere sees it everywhere from then on.
#[test]
fn an_entry_that_was_seen_stays() {
  let entries = times(5_000, 40);
  let list: List<_, Shared, false> = list(4 << 20, Ascend);
  let done = AtomicBool::new(false);
  let key = |i: usize| splitmix64(i as u64).to_be_bytes();
  // How many of the entries were inserted, in the order of their numbers.
  let inserted = AtomicUsize::new(0);
  thread::scope(|s| {
    s.spawn(|| {
      let random = Random::new(1);
      for i in 0..entries {
        put(
          &list,
          &random,
          0,
          &key(i)[..],
          Some(i as u64),
          Existing::Keep,
        );
        // `Relaxed`: the reader learns of the entry only through the list.
        inserted.store(i + 1, Relaxed);
      }
      done.store(true, Relaxed);
    });
    for t in 0..2 {
      let (list, done) = (&list, &done);
      s.spawn(move || {
        let edge: Option<&Edge<Key<'_, Ascend>>> = None;
        let mut seen: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
        let mut last_round = false;
        loop {
          let mut walk = Walk::<_, _, false, false>::new(list, 0);
          let mut now = BTreeMap::new();
          while let Some(entry) = if t == 0 {
            walk.next(edge, edge)
          } else {
            walk.next_back(edge, edge)
          } {
            now.insert(entry.key().to_vec(), number(entry.value().unwrap()));
          }
          assert!(seen.keys().all(|key| now.contains_key(key)));
          for (key, value) in &now {
            let entry = list.get(&Key::new(key, &Ascend), 0).unwrap();
            assert_eq!(number(entry.value().unwrap()), *value);
          }
          seen = now;
          if last_round {
            break;
          }
          last_round = done.load(Relaxed);
        }
      });
    }
  });
  assert_eq!(inserted.into_inner(), entries);
  assert_eq!(list.len(), entries);
  assert!(list.arena().remaining() > 0);
  list.check().unwrap();
}

/// All writers see the same winner when reviving a removed or expired value. Its trailer
/// identifies the writer, and must match the bytes that writer published.
#[test]
fn a_trailer_and_value_change_together() {
  use super::trailer::Until;

  let rounds = times(1000, 5);
  let list: List<_, Shared, false, Until> =
    List::new_in(super::arena::<Shared>(1 << 20), Ascend).unwrap();
  let put = |i: usize, until, bytes: Option<&[u8]>, existing| {
    let key = (i as u64).to_le_bytes();
    // SAFETY: Every thread reserves bytes in this list's arena.
    unsafe {
      list.insert_with_trailer(
        &mut list.arena(),
        1,
        0,
        key.as_slice(),
        (Until(until), bytes),
        existing,
      )
    }
    .unwrap()
  };
  for i in 0..rounds {
    let value = (i % 2 == 0).then_some(&b"expired"[..]);
    put(i, 1, value, Existing::Replace);
  }
  list.check().unwrap();

  let ready = Barrier::new(THREADS);
  let winners = AtomicUsize::new(0);
  thread::scope(|scope| {
    for t in 0..THREADS {
      let (list, ready, winners) = (&list, &ready, &winners);
      scope.spawn(move || {
        ready.wait();
        for i in 0..rounds {
          let mine = 5 + (i * THREADS + t) as u64;
          let winner = match put(i, mine, Some(&mine.to_le_bytes()), Existing::Keep) {
            Put::Replaced(entry) => {
              assert_eq!(entry.trailer(), Until(1));
              assert_eq!(entry.value().is_none(), i % 2 == 1);
              winners.fetch_add(1, Relaxed);
              mine
            }
            Put::Kept(entry) => {
              let seen = number(entry.value().unwrap());
              assert_ne!(mine, seen);
              assert_eq!(entry.trailer(), Until(seen));
              seen
            }
            Put::New(_) => panic!("duplicate entry"),
          };
          let key = (i as u64).to_le_bytes();
          let entry = list.get_visible(&Key::new(&key, &Ascend), 0).unwrap();
          assert_eq!(entry.trailer(), Until(winner));
          assert_eq!(entry.value().unwrap(), winner.to_le_bytes());
        }
      });
    }
  });
  assert_eq!(winners.into_inner(), rounds);
  list.check().unwrap();
}
