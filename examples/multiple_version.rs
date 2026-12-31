#![deny(unsafe_code)]

//! Concurrent MVCC `versioned::SkipMap` writes, snapshot reads, and tombstones.

use skl::versioned::SkipMap;

fn key(i: usize) -> String {
  format!("{i:05}")
}

fn new_value(i: usize) -> String {
  format!("{i:05}")
}

fn main() {
  const N: usize = 1000;
  const THREADS: usize = 8;
  const PER_THREAD: usize = N / THREADS;

  let map = SkipMap::<str, str>::new(1 << 20).unwrap();

  std::thread::scope(|s| {
    for t in 0..THREADS {
      let map = map.clone();
      s.spawn(move || {
        let ver = u64::from(t >= THREADS / 2);
        for i in t * PER_THREAD..(t + 1) * PER_THREAD {
          map.insert(ver, &key(i), &new_value(i)).unwrap();
        }
      });
    }
  });

  assert_eq!(map.len(), N);

  std::thread::scope(|s| {
    for t in 0..THREADS {
      let map = map.clone();
      s.spawn(move || {
        let view = map.at(2);
        for i in t * PER_THREAD..(t + 1) * PER_THREAD {
          let k = key(i);
          assert_eq!(
            view.get(&k).unwrap().value(),
            new_value(i).as_str(),
            "broken: {i}"
          );
        }
      });
    }
  });

  // Snapshot at version 0 sees only keys inserted at version 0 (`0..N/2`).
  assert_eq!(map.at(0).iter().count(), N / 2);
  assert_eq!(map.at(1).iter().count(), N);

  // Removing a key at version 2 hides it from readers at version >= 2 while preserving version 0.
  let target = key(0);
  map.remove(2, &target).unwrap();
  assert!(map.at(2).get(&target).is_none());
  assert_eq!(
    map.at(0).get(&target).map(|e| e.value()),
    Some(new_value(0).as_str())
  );
  assert!(map.all().get(&target).unwrap().is_removed());
}
