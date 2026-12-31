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
}
