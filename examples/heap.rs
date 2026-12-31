use skl::SkipMap;

fn key(i: usize) -> Vec<u8> {
  format!("{i:05}").into_bytes()
}

fn new_value(i: usize) -> Vec<u8> {
  format!("{i:05}").into_bytes()
}

fn main() {
  const N: usize = 1000;
  const THREADS: usize = 8;
  const PER_THREAD: usize = N / THREADS;

  let map: SkipMap = SkipMap::new(1 << 20).unwrap();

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

  std::thread::scope(|s| {
    for t in 0..THREADS {
      let map = map.clone();
      s.spawn(move || {
        for i in t * PER_THREAD..(t + 1) * PER_THREAD {
          let k = key(i);
          assert_eq!(
            map.get(&k).unwrap().value(),
            new_value(i).as_slice(),
            "broken: {i}"
          );
        }
      });
    }
  });
}
