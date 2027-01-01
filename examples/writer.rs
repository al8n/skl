#![deny(unsafe_code)]

//! Many inserts: a writer for each thread, a batch that has its memory before it is written to a log,
//! and several lookups at a time.

use skl::{Error, SkipMap};

const THREADS: u64 = 4;
const ROWS: u64 = 10_000;

type Change = (u64, Option<&'static str>);

/// Stands for a file. To write to it can fail.
#[derive(Default)]
struct Log(Vec<Change>);

impl Log {
  fn write(&mut self, batch: &[Change]) -> Result<(), &'static str> {
    if self.0.len() + batch.len() > 3 {
      return Err("the disk is full");
    }
    self.0.extend(batch);
    Ok(())
  }
}

/// Writes a batch to the log and then to the map. After an error neither has any of it.
fn apply(map: &SkipMap<u64, str>, log: &mut Log, batch: &[Change]) -> Result<(), String> {
  // If the map has no room, or an entry is too large, it says so here, before the log is written.
  let reserved = map
    .reserve(batch.iter().copied())
    .map_err(|error| error.to_string())?;
  // If this fails, the batch is dropped, and the map is what it was.
  log.write(batch)?;
  // Nothing can go wrong any more.
  reserved.insert();
  Ok(())
}

fn main() -> Result<(), Error> {
  let map = SkipMap::<u64, str>::new(8 << 20)?;

  // Each thread has a writer, and so it has memory of its own and begins to look for the next place
  // where the last entry went.
  std::thread::scope(|s| {
    for thread in 0..THREADS {
      let map = &map;
      s.spawn(move || {
        let mut writer = map.writer();
        for row in thread * ROWS..(thread + 1) * ROWS {
          writer.insert(row, "a row").unwrap();
        }
      });
    }
  });
  assert_eq!(map.len() as u64, THREADS * ROWS);

  let mut log = Log::default();
  let batch = [(1, Some("changed")), (2, None), (50_000, Some("new"))];
  assert_eq!(apply(&map, &mut log, &batch), Ok(()));
  let too_much = [(3, None)];
  assert_eq!(
    apply(&map, &mut log, &too_much),
    Err("the disk is full".into())
  );

  let [changed, removed, still_there, new] = map.get_many([1, 2, 3, 50_000]);
  assert_eq!(changed.unwrap().value(), "changed");
  assert!(removed.is_none());
  assert_eq!(still_there.unwrap().value(), "a row");
  assert_eq!(new.unwrap().value(), "new");
  Ok(())
}
