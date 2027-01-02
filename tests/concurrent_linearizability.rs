#![cfg(feature = "std")]

use core::{
  ops::Bound,
  sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};
use std::{
  sync::{Arc, Barrier},
  thread,
};

use skl::{Out, SkipMap as SyncSkipMap};

const VALUE_MAGIC: u64 = 0xa5a5_5a5a_f00d_cafe;

fn encode_checked_val(key: u64, seq: u64) -> [u8; 24] {
  let mut buf = [0u8; 24];
  let tag = key.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ seq ^ VALUE_MAGIC;
  buf[0..8].copy_from_slice(&key.to_be_bytes());
  buf[8..16].copy_from_slice(&seq.to_be_bytes());
  buf[16..24].copy_from_slice(&tag.to_be_bytes());
  buf
}

fn verify_checked_val(expected_key: u64, bytes: &[u8]) -> u64 {
  assert_eq!(bytes.len(), 24, "unexpected payload length");
  let key = u64::from_be_bytes(bytes[0..8].try_into().unwrap());
  let seq = u64::from_be_bytes(bytes[8..16].try_into().unwrap());
  let tag = u64::from_be_bytes(bytes[16..24].try_into().unwrap());
  assert_eq!(key, expected_key, "value key mismatch");
  let want_tag = key.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ seq ^ VALUE_MAGIC;
  assert_eq!(tag, want_tag, "torn value detected for key {expected_key}");
  seq
}

fn mix_key(bucket: u64, gen: u64) -> u64 {
  let mut x = bucket
    .wrapping_mul(0xbf58_476d_1ce4_e5b9)
    .wrapping_add(gen.wrapping_mul(0x94d0_49bb_1331_11eb))
    ^ 0x517c_c1b7_2722_0a95;
  x ^= x >> 30;
  x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x ^= x >> 27;
  x
}

fn encode_snapshot_key(bucket: u64, gen: u64) -> [u8; 24] {
  let mut buf = [0u8; 24];
  let hash = mix_key(bucket, gen);
  buf[0..8].copy_from_slice(&bucket.to_be_bytes());
  buf[8..16].copy_from_slice(&gen.to_be_bytes());
  buf[16..24].copy_from_slice(&hash.to_be_bytes());
  buf
}

fn decode_snapshot_key(bytes: &[u8]) -> (u64, u64) {
  assert_eq!(bytes.len(), 24, "unexpected snapshot key length");
  let bucket = u64::from_be_bytes(bytes[0..8].try_into().unwrap());
  let gen = u64::from_be_bytes(bytes[8..16].try_into().unwrap());
  let hash = u64::from_be_bytes(bytes[16..24].try_into().unwrap());
  assert_eq!(
    hash,
    mix_key(bucket, gen),
    "corrupted snapshot key ({bucket}, {gen})"
  );
  (bucket, gen)
}

#[test]
fn concurrent_overwrite_never_transiently_misses_or_tears() {
  const KEYS: u64 = 8;
  const WRITERS: usize = 2;
  const WRITER_ROUNDS: u64 = 1_500;

  let map = SyncSkipMap::<u64, [u8]>::new(4 << 20).unwrap();
  for k in 0..KEYS {
    let val = encode_checked_val(k, 0);
    map.insert(k, val.as_slice()).unwrap();
  }

  let writers_done = AtomicUsize::new(0);
  let barrier = Barrier::new(WRITERS + 4);

  thread::scope(|s| {
    for tid in 0..WRITERS as u64 {
      let map = &map;
      let writers_done = &writers_done;
      let barrier = &barrier;
      s.spawn(move || {
        barrier.wait();
        for round in 1..=WRITER_ROUNDS {
          let seq = (round << 2) | tid;
          for k in 0..KEYS {
            let val = encode_checked_val(k, seq);
            let old = map.insert(k, val.as_slice()).unwrap();
            let prev = old.expect("hot key must remain live on overwrite");
            verify_checked_val(k, prev.value());
          }
        }
        writers_done.fetch_add(1, Ordering::Release);
      });
    }

    for _ in 0..4 {
      let map = &map;
      let writers_done = &writers_done;
      let barrier = &barrier;
      s.spawn(move || {
        barrier.wait();
        let mut passes = 0usize;
        loop {
          let finished = writers_done.load(Ordering::Acquire) == WRITERS;
          let mut it = map.iter();
          for k in 0..KEYS {
            let got = map.get(k).expect("hot key transiently missing in get");
            verify_checked_val(k, got.value());

            let sought = it
              .seek_lower_bound(Bound::Included(k))
              .expect("hot key transiently missing in seek_lower_bound");
            assert_eq!(sought.key(), k);
            verify_checked_val(k, sought.value());
          }
          passes += 1;
          if finished && passes >= 4 {
            break;
          }
        }
      });
    }
  });

  assert_eq!(map.len(), KEYS as usize);
}

#[test]
fn barrier_concurrent_get_or_insert_and_with_single_winner() {
  // Part A: Multi-key `get_or_insert` race behind a barrier.
  const THREADS: usize = 8;
  const KEYS: usize = 200;

  let map = SyncSkipMap::<u64, u64>::new(2 << 20).unwrap();
  let wins: Vec<AtomicUsize> = (0..KEYS).map(|_| AtomicUsize::new(0)).collect();
  let barrier = Barrier::new(THREADS);

  let observed_by_thread: Vec<Vec<u64>> = thread::scope(|s| {
    let mut handles = Vec::with_capacity(THREADS);
    for tid in 0..THREADS {
      let map = &map;
      let wins = &wins;
      let barrier = &barrier;
      handles.push(s.spawn(move || {
        let mut seen = Vec::with_capacity(KEYS);
        barrier.wait();
        for (k, win_slot) in wins.iter().enumerate() {
          let key = k as u64;
          match map.get_or_insert(key, tid as u64).unwrap() {
            None => {
              win_slot.fetch_add(1, Ordering::Relaxed);
              assert_eq!(map.get(key).unwrap().value(), tid as u64);
              let mut it = map.iter();
              let sought = it.seek_lower_bound(Bound::Included(key)).unwrap();
              assert_eq!(sought.key(), key);
              assert_eq!(sought.value(), tid as u64);
              seen.push(tid as u64);
            }
            Some(existing) => {
              assert!((existing.value() as usize) < THREADS);
              seen.push(existing.value());
            }
          }
        }
        seen
      }));
    }
    handles.into_iter().map(|h| h.join().unwrap()).collect()
  });

  assert_eq!(map.len(), KEYS);
  for (k, win_slot) in wins.iter().enumerate() {
    assert_eq!(
      win_slot.load(Ordering::Relaxed),
      1,
      "key {k} must have exactly one winner"
    );
    let winner = map.get(k as u64).unwrap().value();
    for obs in &observed_by_thread {
      assert_eq!(obs[k], winner);
    }
  }

  // Part B: Barrier-synchronized `get_or_insert_with` vs `get_or_insert` race per key.
  const WITH_KEYS: u64 = 64;
  let wmap = SyncSkipMap::<u64, [u8]>::new(2 << 20).unwrap();
  let wwins: Vec<AtomicUsize> = (0..WITH_KEYS as usize)
    .map(|_| AtomicUsize::new(0))
    .collect();
  let per_key_barrier = Barrier::new(THREADS);

  let with_observed: Vec<Vec<u64>> = thread::scope(|s| {
    let mut handles = Vec::with_capacity(THREADS);
    for tid in 0..THREADS {
      let wmap = &wmap;
      let wwins = &wwins;
      let per_key_barrier = &per_key_barrier;
      handles.push(s.spawn(move || {
        let mut seen = Vec::with_capacity(WITH_KEYS as usize);
        for k in 0..WITH_KEYS {
          let payload = encode_checked_val(k, tid as u64);
          per_key_barrier.wait();
          let res = if tid.is_multiple_of(2) {
            wmap.get_or_insert_with(k, payload.len(), |mut out: Out<'_>| {
              out.put(&payload[..12])?;
              thread::yield_now();
              out.put(&payload[12..])
            })
          } else {
            wmap.get_or_insert(k, payload.as_slice())
          }
          .unwrap();
          match res {
            None => {
              wwins[k as usize].fetch_add(1, Ordering::Relaxed);
              seen.push(tid as u64);
            }
            Some(existing) => {
              let winner_tid = verify_checked_val(k, existing.value());
              seen.push(winner_tid);
            }
          }
        }
        seen
      }));
    }
    handles.into_iter().map(|h| h.join().unwrap()).collect()
  });

  assert_eq!(wmap.len(), WITH_KEYS as usize);
  for k in 0..WITH_KEYS {
    assert_eq!(
      wwins[k as usize].load(Ordering::Relaxed),
      1,
      "with-race key {k} must have exactly one winner"
    );
    let stored = wmap.get(k).unwrap();
    let winner_tid = verify_checked_val(k, stored.value());
    for obs in &with_observed {
      assert_eq!(obs[k as usize], winner_tid);
    }
  }
}

#[test]
fn barrier_concurrent_remove_claims_each_key_once() {
  const THREADS: usize = 8;
  const KEYS: usize = 500;

  let map = SyncSkipMap::<u64, u64>::new(2 << 20).unwrap();
  for k in 0..KEYS as u64 {
    map.insert(k, k * 17 + 3).unwrap();
  }

  let claimed: Vec<AtomicUsize> = (0..KEYS).map(|_| AtomicUsize::new(0)).collect();
  let barrier = Barrier::new(THREADS);

  let total_claims: usize = thread::scope(|s| {
    let mut handles = Vec::with_capacity(THREADS);
    for tid in 0..THREADS {
      let map = &map;
      let claimed = &claimed;
      let barrier = &barrier;
      handles.push(s.spawn(move || {
        let mut mine = 0usize;
        barrier.wait();
        for step in 0..KEYS {
          // Stagger starting offsets while keeping heavy overlap across threads.
          let k = (step + tid * 3) % KEYS;
          if let Some(entry) = map.remove(k as u64) {
            assert_eq!(entry.key(), k as u64);
            assert_eq!(entry.value(), (k as u64) * 17 + 3);
            claimed[k].fetch_add(1, Ordering::Relaxed);
            mine += 1;
          }
        }
        mine
      }));
    }
    handles.into_iter().map(|h| h.join().unwrap()).sum()
  });

  assert_eq!(total_claims, KEYS);
  for (k, count) in claimed.iter().enumerate() {
    assert_eq!(
      count.load(Ordering::Relaxed),
      1,
      "key {k} must be claimed exactly once"
    );
  }
  assert!(map.first().is_none());
  assert!(map.last().is_none());
  assert!(map.iter().next().is_none());
}

fn check_no_pre_snapshot_skipped(snap: &[u64], prev: (u64, u64), cur: (u64, u64)) {
  let (pb, pg) = prev;
  let (cb, cg) = cur;
  if pb == cb {
    let limit = snap[pb as usize].min(cg.saturating_sub(1));
    assert!(
      pg >= limit,
      "missed pre-snapshot gen in bucket {pb}: prev={pg}, cur={cg}, snap={}",
      snap[pb as usize]
    );
  } else {
    assert!(
      pg >= snap[pb as usize],
      "missed tail of bucket {pb}: prev={pg}, snap={}",
      snap[pb as usize]
    );
    for (mid, &snap_mid) in snap
      .iter()
      .enumerate()
      .take(cb as usize)
      .skip(pb as usize + 1)
    {
      assert_eq!(
        snap_mid, 0,
        "skipped entire committed bucket {mid} (snap={snap_mid})"
      );
    }
    if snap[cb as usize] > 0 {
      assert_eq!(
        cg, 1,
        "missed initial pre-snapshot gen 1 in bucket {cb}: landed on {cg}"
      );
    }
  }
}

fn check_seek_landing(snap: &[u64], floor: (u64, u64), cur: Option<(u64, u64)>) {
  let (fb, fg) = floor;
  match cur {
    None => {
      for (check_b, &snap_b) in snap.iter().enumerate().skip(fb as usize) {
        let min_g = if check_b == fb as usize { fg } else { 1 };
        assert!(
          snap_b < min_g,
          "seek returned None while pre-snapshot key ({check_b}, {min_g}) was committed (snap={snap_b})"
        );
      }
    }
    Some((cb, cg)) => {
      assert!(
        (cb, cg) >= (fb, fg),
        "seek returned key ({cb}, {cg}) before target floor ({fb}, {fg})"
      );
      if cb == fb {
        if snap[fb as usize] >= fg {
          assert_eq!(
            cg, fg,
            "seek skipped pre-snapshot key ({fb}, {fg}): landed on ({cb}, {cg})"
          );
        }
      } else {
        assert!(
          snap[fb as usize] < fg,
          "seek skipped pre-snapshot key ({fb}, {fg}) in bucket {fb} (snap={})",
          snap[fb as usize]
        );
        for (mid, &snap_mid) in snap
          .iter()
          .enumerate()
          .take(cb as usize)
          .skip(fb as usize + 1)
        {
          assert_eq!(
            snap_mid, 0,
            "seek skipped committed bucket {mid} (snap={snap_mid})"
          );
        }
        if snap[cb as usize] > 0 {
          assert_eq!(
            cg, 1,
            "seek skipped initial pre-snapshot gen 1 in bucket {cb}: landed on {cg}"
          );
        }
      }
    }
  }
}

fn run_snapshot_monotonicity(num_writers: usize) {
  const BUCKETS: usize = 16;
  const GENS_PER_BUCKET: u64 = 160;

  let map = SyncSkipMap::<[u8], [u8]>::new(4 << 20).unwrap();
  let committed: Arc<Vec<AtomicU64>> = Arc::new((0..BUCKETS).map(|_| AtomicU64::new(0)).collect());
  let writers_done = AtomicUsize::new(0);

  thread::scope(|s| {
    for wid in 0..num_writers {
      let map = &map;
      let committed = Arc::clone(&committed);
      let writers_done = &writers_done;
      s.spawn(move || {
        for gen in 1..=GENS_PER_BUCKET {
          for b in (wid..BUCKETS).step_by(num_writers) {
            let k = encode_snapshot_key(b as u64, gen);
            let v = encode_checked_val(b as u64, gen);
            assert!(map.insert(k.as_slice(), v.as_slice()).unwrap().is_none());
            committed[b].store(gen, Ordering::Release);
          }
        }
        writers_done.fetch_add(1, Ordering::Release);
      });
    }

    for rid in 0..2u64 {
      let map = &map;
      let committed = Arc::clone(&committed);
      let writers_done = &writers_done;
      s.spawn(move || {
        let mut rng = 0x1234_5678_9abc_def0u64 ^ (rid.wrapping_mul(0x9e37_79b9));
        let mut next_rand = || {
          rng = rng
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
          rng
        };

        let mut final_pass_done = false;
        loop {
          let all_written = writers_done.load(Ordering::Acquire) == num_writers;
          let snap: Vec<u64> = committed
            .iter()
            .map(|c| c.load(Ordering::Acquire))
            .collect();

          let start_bucket = (next_rand() as usize) % BUCKETS;
          let start_key = encode_snapshot_key(start_bucket as u64, 0);
          let mut it = map.iter();
          let mut seek_floor = (start_bucket as u64, 1u64);
          let mut cur_opt = it.seek_lower_bound(Bound::Included(start_key.as_slice()));
          let mut prev: Option<(u64, u64)> = None;

          if cur_opt.is_none() {
            check_seek_landing(&snap, seek_floor, None);
          }

          while let Some(entry) = cur_opt {
            let (b, g) = decode_snapshot_key(entry.key());
            assert_eq!(verify_checked_val(b, entry.value()), g);
            if let Some(p) = prev {
              assert!(
                (b, g) > p,
                "iterator moved backwards or duplicated: prev={p:?}, cur=({b}, {g})"
              );
              check_no_pre_snapshot_skipped(&snap, p, (b, g));
            } else {
              check_seek_landing(&snap, seek_floor, Some((b, g)));
            }
            prev = Some((b, g));

            // Interleave sequential `next()` with occasional forward `seek_lower_bound`.
            if next_rand().is_multiple_of(7) && (b as usize) + 1 < BUCKETS {
              let target_b = b + 1 + (next_rand() % ((BUCKETS as u64) - 1 - b));
              let target_g = if snap[target_b as usize] > 0 {
                1 + (next_rand() % snap[target_b as usize])
              } else {
                1
              };
              let target_key = encode_snapshot_key(target_b, target_g);
              seek_floor = (target_b, target_g);
              prev = None;
              cur_opt = it.seek_lower_bound(Bound::Included(target_key.as_slice()));
              if cur_opt.is_none() {
                check_seek_landing(&snap, seek_floor, None);
              }
            } else {
              cur_opt = it.next();
              if cur_opt.is_none() {
                if let Some((pb, pg)) = prev {
                  assert!(
                    pg >= snap[pb as usize],
                    "iterator ended before pre-snapshot gen {} in bucket {pb} (saw {pg})",
                    snap[pb as usize]
                  );
                  for (tail_b, &snap_tail) in snap.iter().enumerate().skip(pb as usize + 1) {
                    assert_eq!(
                      snap_tail, 0,
                      "iterator ended before pre-snapshot keys in bucket {tail_b}"
                    );
                  }
                }
              }
            }
          }

          if all_written {
            if final_pass_done {
              break;
            }
            final_pass_done = true;
          }
        }
      });
    }
  });

  assert_eq!(map.len(), BUCKETS * (GENS_PER_BUCKET as usize));
}

#[test]
fn concurrent_snapshot_monotonic_single_writer() {
  run_snapshot_monotonicity(1);
}

#[test]
fn concurrent_snapshot_monotonic_multi_writer() {
  run_snapshot_monotonicity(4);
}
