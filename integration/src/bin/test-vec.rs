use integration::{big_value, key, new_value};
use skl::{versioned::SkipMap as VersionedSkipMap, SkipMap};

fn main() {
  {
    const N: usize = 10;
    let map: SkipMap = SkipMap::new(1 << 20).unwrap();
    std::thread::scope(|s| {
      for i in 0..N {
        let map = map.clone();
        s.spawn(move || {
          map.insert(&key(i), &new_value(i)).unwrap();
        });
      }
    });
    std::thread::scope(|s| {
      for i in 0..N {
        let map = map.clone();
        s.spawn(move || {
          let k = key(i);
          assert_eq!(
            map.get(&k).unwrap().value(),
            new_value(i).as_slice(),
            "broken: {i}"
          );
        });
      }
    });
  }

  {
    const N2: usize = 10;
    let map: SkipMap = SkipMap::new(120 << 20).unwrap();
    std::thread::scope(|s| {
      for i in 0..N2 {
        let map = map.clone();
        s.spawn(move || {
          map.insert(&key(i), &big_value(i)).unwrap();
        });
      }
    });
    assert_eq!(N2, map.len());
    std::thread::scope(|s| {
      for i in 0..N2 {
        let map = map.clone();
        s.spawn(move || {
          let k = key(i);
          assert_eq!(
            map.get(&k).unwrap().value(),
            big_value(i).as_slice(),
            "broken: {i}"
          );
        });
      }
    });
  }

  {
    const WRITERS: usize = 2;
    const PER_WRITER: usize = 32;
    let map: VersionedSkipMap = VersionedSkipMap::new(1 << 20).unwrap();
    for i in 0..PER_WRITER {
      map.insert(1, &key(i), &new_value(i)).unwrap();
    }
    std::thread::scope(|s| {
      for w in 0..WRITERS {
        let map = map.clone();
        s.spawn(move || {
          let base = (w + 1) * 100;
          for i in 0..PER_WRITER {
            let k = key(base + i);
            let v = new_value(base + i);
            map.insert(2, &k, &v).unwrap();
          }
        });
      }
      for _ in 0..2 {
        let reader = map.clone();
        s.spawn(move || {
          let view = reader.at(1);
          for i in 0..PER_WRITER {
            let k = key(i);
            assert_eq!(view.get(&k).unwrap().value(), new_value(i).as_slice());
          }
        });
      }
    });
    assert_eq!(map.len(), (WRITERS + 1) * PER_WRITER);
    let latest = map.at(2);
    for w in 0..WRITERS {
      let base = (w + 1) * 100;
      for i in 0..PER_WRITER {
        assert_eq!(
          latest.get(&key(base + i)).unwrap().value(),
          new_value(base + i).as_slice()
        );
      }
    }
  }
}
