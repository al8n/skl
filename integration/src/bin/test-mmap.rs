use integration::{key, new_value};
use skl::{
  generic::{
    unique::{sync::SkipMap, Map},
    Builder,
  },
  Arena as _,
};

fn main() {
  let dir = tempfile::tempdir().unwrap();
  let p = dir.path().join("test_mmap");
  {
    const N: usize = 10;

    let l = unsafe {
      Builder::new()
        .with_capacity(1 << 20)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<SkipMap<[u8], [u8]>, _>(&p)
        .unwrap()
    };

    for i in 0..N {
      let l = l.clone();
      std::thread::spawn(move || {
        l.insert(key(i).as_slice(), new_value(i).as_slice())
          .unwrap();
        drop(l);
      });
    }
    while skl::Arena::refs(&l) > 1 {
      core::hint::spin_loop();
    }
    for i in 0..N {
      let l = l.clone();
      std::thread::spawn(move || {
        let k = key(i);
        assert_eq!(
          l.get(k.as_slice()).unwrap().value(),
          new_value(i).as_slice(),
          "broken: {i}"
        );
        drop(l);
      });
    }
    while skl::Arena::refs(&l) > 1 {
      core::hint::spin_loop();
    }
  }

  {
    const N2: usize = 10;

    let l = unsafe {
      Builder::new()
        .with_capacity(120 << 20)
        .with_read(true)
        .with_write(true)
        .map_mut::<SkipMap<[u8], [u8]>, _>(&p)
        .unwrap()
    };

    assert_eq!(N2, l.len());
    for i in 0..N2 {
      let l = l.clone();
      std::thread::spawn(move || {
        let k = key(i);
        assert_eq!(
          l.get(k.as_slice()).unwrap().value(),
          new_value(i).as_slice(),
          "broken: {i}"
        );
      });
    }
    while skl::Arena::refs(&l) > 1 {
      core::hint::spin_loop();
    }
  }

  {
    const WRITERS: usize = 2;
    const PER_WRITER: usize = 32;
    let p2 = dir.path().join("test_mmap_writer");
    {
      let l = unsafe {
        Builder::new()
          .with_capacity(1 << 20)
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<SkipMap<[u8], [u8]>, _>(&p2)
          .unwrap()
      };
      for i in 0..PER_WRITER {
        l.insert(key(i).as_slice(), new_value(i).as_slice())
          .unwrap();
      }
      std::thread::scope(|s| {
        for w in 0..WRITERS {
          let mut writer = l.writer_owned().unwrap();
          s.spawn(move || {
            let base = (w + 1) * 100;
            for i in 0..PER_WRITER {
              let k = key(base + i);
              let v = new_value(base + i);
              writer.insert(k.as_slice(), v.as_slice()).unwrap();
            }
            writer.flush();
          });
        }
        for _ in 0..2 {
          let reader = l.clone();
          s.spawn(move || {
            for i in 0..PER_WRITER {
              let k = key(i);
              assert_eq!(
                reader.get(k.as_slice()).unwrap().value(),
                new_value(i).as_slice()
              );
            }
          });
        }
      });
      l.flush_allocated().unwrap();
    }

    let ro = unsafe { Builder::new().map::<SkipMap<[u8], [u8]>, _>(&p2).unwrap() };
    assert!(ro.as_read_only().is_ok());
    assert_eq!(ro.len(), (WRITERS + 1) * PER_WRITER);
    for w in 0..WRITERS {
      let base = (w + 1) * 100;
      for i in 0..PER_WRITER {
        assert_eq!(
          ro.get(key(base + i).as_slice()).unwrap().value(),
          new_value(base + i).as_slice()
        );
      }
    }
  }
}
