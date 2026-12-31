#![deny(unsafe_code)]

//! Concurrent typed `SkipMap<str, str>` writes, in-place encoding, and reads.

use skl::{Out, SkipMap};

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
        for i in t * PER_THREAD..(t + 1) * PER_THREAD {
          map.insert(&key(i), &new_value(i)).unwrap();
        }
      });
    }
  });

  assert_eq!(map.len(), N);

  std::thread::scope(|s| {
    for t in 0..THREADS {
      let map = map.clone();
      s.spawn(move || {
        for i in t * PER_THREAD..(t + 1) * PER_THREAD {
          let k = key(i);
          assert_eq!(
            map.get(&k).unwrap().value(),
            new_value(i).as_str(),
            "broken: {i}"
          );
        }
      });
    }
  });

  map
    .insert_with("greeting", 12, |mut out: Out<'_>| {
      out.put(b"hello ")?;
      out.put(b"world")
    })
    .unwrap();
  assert_eq!(map.get("greeting").map(|e| e.value()), Some("hello world"));
}
