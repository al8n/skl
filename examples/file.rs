//! Maps in files: one that outlives a restart of its program, and one that is built once and then
//! read by many.

use std::{fs, path::Path};

use skl::{Builder, Error, Found, Mismatch, Options, SkipMap, State};

const MIB: u32 = 1 << 20;

/// How many pieces of something are in the shop.
type Stock = SkipMap<str, u64>;

/// Word 0 of the map says how many lines of the log are in it.
const APPLIED: usize = 0;

/// Opens the map in `path` and puts in what is new in the log. Returns what was there, and how many
/// lines were new.
fn catch_up(path: &Path, log: &[(&str, u64)]) -> Result<(Found, usize), Error> {
  // SAFETY: Only this function opens the file, always as the same type, and the system does not stop
  // between two calls. Where that can happen, a program has to find it out. Then it removes the file
  // and begins with the first line of the log.
  let (map, found) = unsafe { Builder::new(MIB).map_mut::<Stock>(path)? };

  // In a new map both words are 0, so it gets all of the log.
  let applied = map.user_word(APPLIED) as usize;
  let new = &log[applied..];
  for (line, &(name, pieces)) in new.iter().enumerate() {
    map.insert(name, pieces)?;
    // If the program is killed between the two, it puts this line in once more. That does no harm.
    map.set_user_word(APPLIED, (applied + line + 1) as u64)?;
  }
  // Nobody has to flush here. What was inserted is in the file, however the program ends.
  Ok((found, new.len()))
}

/// Builds a table under another name. Who finds a file with the right name finds all of it.
fn build(path: &Path, rows: &[(&str, u64)]) -> Result<(), Error> {
  let unfinished = path.with_extension("new");
  // If this was killed before, it has left one that has some of the rows.
  if unfinished.exists() {
    fs::remove_file(&unfinished)?;
  }
  // SAFETY: Nobody else knows this name.
  let (map, _) = unsafe { Builder::new(MIB).map_mut::<Stock>(&unfinished)? };
  let mut writer = map.writer();
  for &(name, pieces) in rows {
    writer.insert(name, pieces)?;
  }
  drop(writer);
  // The disk has the whole table before it gets its name, so not even a loss of power leaves half
  // of one behind.
  map.flush()?;
  drop(map);
  fs::rename(unfinished, path)?;
  Ok(())
}

fn main() -> Result<(), Error> {
  let dir = std::env::temp_dir().join(format!("skl-example-file-{}", std::process::id()));
  fs::create_dir_all(&dir)?;

  let state = dir.join("state");
  let log = [("apples", 3), ("bread", 1), ("apples", 5)];
  assert_eq!(catch_up(&state, &log[..2])?, (Found::New, 2));
  // The program ends here, and another one begins.
  assert_eq!(catch_up(&state, &log)?, (Found::Unflushed, 1));

  let path = dir.join("table");
  build(&path, &log)?;
  // SAFETY: Nobody changes a file with this name. Any number of programs can read it.
  let table: Stock = unsafe { Builder::new(0).map(&path)? };
  assert_eq!(table.get("apples").unwrap().value(), 5);
  // A table from somewhere else is looked at before it is read.
  assert_eq!(table.check().unwrap(), State::Flushed);

  // A number of your own says that the same types mean something else now.
  let options = Options::new(0).with_magic_version(2);
  // SAFETY: As above.
  let refused = unsafe { Builder::from(options).map::<Stock>(&path) };
  assert!(matches!(
    refused,
    Err(Error::Mismatch(Mismatch::MagicVersion(0)))
  ));

  drop(table);
  fs::remove_dir_all(dir)?;
  Ok(())
}
