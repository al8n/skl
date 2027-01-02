//! Maps in files. What a list in an arena on the heap can show stands with the tests of the list,
//! where Miri sees it too.

use std::{
  cell::Cell,
  format, fs, io,
  panic::{catch_unwind, AssertUnwindSafe},
  path::{Path, PathBuf},
  rc::Rc,
  string::ToString,
  sync::{Arc, Barrier},
  thread, vec,
  vec::Vec,
};

use keyway::{Ascend, Descend, Natural, Stored};
use rarena_allocator::segment::Error as ArenaError;

use crate::{
  list::{at, forget, Moment, BLOCK},
  unsync, versioned, Builder, By, Damage, Error, Found, Freelist, KeyOrder, Mismatch, Options,
  SkipMap, State, Trailer, With,
};

use super::{FirstByte, Random, RejectingKey, Ttl};

const CAPACITY: u32 = 1 << 16;

/// The files of one test. They go away with this.
struct Dir(PathBuf);

impl Dir {
  fn new(name: &str) -> Self {
    let dir = std::env::temp_dir().join(format!("skl-{name}-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    Self(dir)
  }

  fn file(&self, name: &str) -> PathBuf {
    self.0.join(name)
  }
}

impl Drop for Dir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

/// A key, its version, its value unless it is removed, and its trailer. The last two numbers are 0 in
/// a map that has none.
type Row = (Vec<u8>, u64, Option<Vec<u8>>, u64);

/// A trailer that is a number, or none at all.
trait Number: Trailer {
  fn new(number: u64) -> Self;
  fn number(&self) -> u64;
}

impl Number for () {
  fn new(_: u64) -> Self {}

  fn number(&self) -> u64 {
    0
  }
}

impl Number for Ttl {
  fn new(number: u64) -> Self {
    Self(number)
  }

  fn number(&self) -> u64 {
    self.0
  }
}

/// What these tests need of a map. The four types have the same methods, and no trait.
trait Map: Sized {
  fn alloc() -> Self;
  fn write(options: Options, path: &Path) -> Result<(Self, Found), Error>;
  fn read(options: Options, path: &Path) -> Result<Self, Error>;

  /// Inserts a row, or removes its key.
  fn put(&self, row: &Row) -> Result<(), Error>;
  /// Returns everything in the map, and looks at it from both ends.
  fn rows(&self) -> Vec<Row>;
  /// Whether a search finds the key.
  fn has(&self, key: &[u8]) -> bool;

  fn remaining(&self) -> usize;
  fn check(&self) -> Result<State, Damage>;
  fn flush(&self) -> Result<(), Error>;
}

/// Calls a method, with the version if the map has versions.
macro_rules! call {
  (versions $map:ident.$method:ident($version:expr, $($rest:expr),+)) => {
    $map.$method($version, $($rest),+)
  };
  ($map:ident.$method:ident($version:expr, $($rest:expr),+)) => {
    $map.$method($($rest),+)
  };
}

/// What an entry has, for as long as anybody wants it.
macro_rules! owned {
  (versions $entry:expr) => {
    (
      $entry.key().to_vec(),
      $entry.version(),
      $entry.value().map(<[u8]>::to_vec),
      $entry.trailer().number(),
    )
  };
  ($entry:expr) => {
    (
      $entry.key().to_vec(),
      0,
      $entry.value().map(<[u8]>::to_vec),
      $entry.trailer().number(),
    )
  };
}

macro_rules! impl_map {
  ($($map:ident)::+ $(, $versions:ident)?) => {
    impl<K, V, C, T> Map for $($map)::+<K, V, C, T>
    where
      K: for<'a> Stored<View<'a> = &'a [u8]> + ?Sized,
      V: for<'a> Stored<View<'a> = &'a [u8]> + ?Sized,
      C: KeyOrder<K> + Default,
      T: Number,
    {
      fn alloc() -> Self {
        Builder::from_options(Options::new(CAPACITY), C::default()).alloc().unwrap()
      }

      #[allow(unsafe_code)]
      fn write(options: Options, path: &Path) -> Result<(Self, Found), Error> {
        // SAFETY: The file belongs to one test. It has a map of this type, or the test shows that the
        // file is refused. If somebody has changed the bytes, the test asks `check` first.
        unsafe { Builder::from_options(options, C::default()).map_mut(path) }
      }

      #[allow(unsafe_code)]
      fn read(options: Options, path: &Path) -> Result<Self, Error> {
        // SAFETY: As above, and nobody writes to the file meanwhile.
        unsafe { Builder::from_options(options, C::default()).map(path) }
      }

      fn put(&self, row: &Row) -> Result<(), Error> {
        let (key, trailer) = (row.0.as_slice(), T::new(row.3));
        match row.2.as_deref() {
          Some(value) => {
            call!($($versions)? self.insert_with_trailer(row.1, key, value, trailer)).map(drop)
          }
          None => call!($($versions)? self.remove_with_trailer(row.1, key, trailer)).map(drop),
        }
      }

      fn rows(&self) -> Vec<Row> {
        let all = self.all();
        let rows: Vec<Row> = all.iter().map(|entry| owned!($($versions)? entry)).collect();
        let mut back: Vec<Row> =
          all.iter().rev().map(|entry| owned!($($versions)? entry)).collect();
        back.reverse();
        assert_eq!(rows, back);
        rows
      }

      fn has(&self, key: &[u8]) -> bool {
        self.all().get(key).is_some_and(|entry| entry.key() == key)
      }

      fn remaining(&self) -> usize {
        self.remaining()
      }

      fn check(&self) -> Result<State, Damage> {
        self.check()
      }

      fn flush(&self) -> Result<(), Error> {
        self.flush()
      }
    }
  };
}

impl_map!(SkipMap);
impl_map!(unsync::SkipMap);
impl_map!(versioned::SkipMap, versions);
impl_map!(unsync::versioned::SkipMap, versions);

type Plain = SkipMap<[u8], [u8]>;
type Versioned = versioned::SkipMap<[u8], [u8], Ascend, Ttl>;

/// A change of one of 60 keys. Every fourth one is a removal.
fn change(rng: &mut Random) -> Row {
  let key = vec![b'a' + rng.below(3) as u8, rng.below(20) as u8];
  let value = (rng.below(4) > 0).then(|| vec![b'v'; rng.below(20)]);
  (key, rng.below(4) as u64, value, rng.below(3) as u64)
}

/// Several programs use the same file, one after the other, and some of them in one thread only. A map
/// on the heap goes through the same changes.
fn programs<A: Map, B: Map>(name: &str) {
  fn program(map: &impl Map, same: &impl Map, rng: &mut Random) {
    assert_eq!(map.rows(), same.rows());
    for _ in 0..200 {
      let change = change(rng);
      map.put(&change).unwrap();
      same.put(&change).unwrap();
    }
    assert_eq!(map.rows(), same.rows());
  }

  let dir = Dir::new(name);
  let path = dir.file("map");
  let options = Options::new(CAPACITY);
  let (same, mut rng) = (A::alloc(), Random(1));

  let (map, found) = A::write(options, &path).unwrap();
  assert_eq!(found, Found::New);
  program(&map, &same, &mut rng);
  assert_eq!(map.check(), Ok(State::Unflushed));
  drop(map);

  // It has never been flushed, and it is all there.
  let (map, found) = B::write(options, &path).unwrap();
  assert_eq!(found, Found::Unflushed);
  program(&map, &same, &mut rng);
  map.flush().unwrap();
  assert_eq!(map.check(), Ok(State::Flushed));
  drop(map);

  // Two read it at the same time. What the builder wants for a capacity means nothing to them.
  let readers = [(); 2].map(|()| A::read(Options::new(0), &path).unwrap());
  for map in &readers {
    assert_eq!(map.check(), Ok(State::Flushed));
    assert_eq!(map.rows(), same.rows());
  }
  drop(readers);

  let (map, found) = A::write(options, &path).unwrap();
  assert_eq!(found, Found::Flushed);
  // To open a file is no change.
  assert_eq!(map.check(), Ok(State::Flushed));
  program(&map, &same, &mut rng);
  assert_eq!(map.check(), Ok(State::Unflushed));
}

#[test]
fn programs_take_the_map_of_one_before() {
  programs::<Plain, unsync::SkipMap<[u8], [u8]>>("programs");
  programs::<Versioned, unsync::versioned::SkipMap<[u8], [u8], Ascend, Ttl>>("programs-versions");
}

#[test]
fn programs_take_maps_in_every_order() {
  type Down<T> = SkipMap<[u8], [u8], Descend, T>;
  type DownAlone<T> = unsync::SkipMap<[u8], [u8], Descend, T>;
  programs::<Down<Ttl>, DownAlone<Ttl>>("programs-down");

  type Values = By<Natural>;
  type Groups = With<Ascend, FirstByte>;
  programs::<versioned::SkipMap<[u8], [u8], Values>, unsync::versioned::SkipMap<[u8], [u8], Values>>(
    "programs-values",
  );
  programs::<SkipMap<[u8], [u8], Groups>, unsync::SkipMap<[u8], [u8], Groups>>("programs-groups");
}

/// A file gets longer if the builder has more room, and never shorter.
#[test]
fn a_map_can_get_more_room() {
  let dir = Dir::new("room");
  let path = dir.file("map");
  let (map, _) = Plain::write(Options::new(4096), &path).unwrap();
  let row = (b"key".to_vec(), 0, Some(b"value".to_vec()), 0);
  map.put(&row).unwrap();
  let left = map.remaining();
  drop(map);
  for (capacity, len) in [(2000, 4096), (10_000, 10_000), (4096, 10_000)] {
    let (map, found) = Plain::write(Options::new(capacity), &path).unwrap();
    assert_eq!(found, Found::Unflushed);
    assert_eq!(map.remaining(), left + len - 4096);
    assert_eq!(map.rows(), std::slice::from_ref(&row));
    drop(map);
    assert_eq!(fs::metadata(&path).unwrap().len(), len as u64);
  }

  // Too little for any map. A file in which there was no room is a new one for the next program.
  for capacity in [0, 1, 50, 100, BLOCK as u32 - 1, BLOCK as u32] {
    let path = dir.file("small");
    let error = Plain::write(Options::new(capacity), &path).map(drop);
    assert!(
      matches!(error, Err(Error::ArenaTooSmall)),
      "{capacity}: {error:?}"
    );
    let (map, found) = Plain::write(Options::new(4096), &path).unwrap();
    assert_eq!(found, Found::New);
    drop(map);
    fs::remove_file(&path).unwrap();
  }
}

/// The bytes of a small file, and how many of them are in use. It has entries of several heights, one
/// without a key, one without a value, and a removal.
fn small<M: Map>(path: &Path) -> (Vec<u8>, usize, Vec<Row>) {
  const SIZE: u32 = 1600;
  let (map, found) = M::write(Options::new(SIZE).with_seed(1), path).unwrap();
  assert_eq!(found, Found::New);
  for (i, key) in ["b", "", "abc", "bce", "a", "ab", "c", "bcd"]
    .iter()
    .enumerate()
  {
    let value = vec![b'v'; i % 4 * 3];
    let row = (key.as_bytes().to_vec(), i as u64 % 3, Some(value), 9);
    map.put(&row).unwrap();
  }
  map.put(&(b"ab".to_vec(), 2, None, 9)).unwrap();
  let (used, rows) = (SIZE as usize - map.remaining(), map.rows());
  drop(map);
  (fs::read(path).unwrap(), used, rows)
}

/// What has come of a file with other bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
  /// Nobody can open it.
  Refused,
  /// `check` has found the damage.
  Found,
  /// The map reads as before.
  Same,
  /// One entry is another one: these bytes were its key, its value, or one of its numbers.
  Another,
}

/// Opens what was made of a file, and reads it whole if `check` finds nothing.
fn outcome<M: Map>(map: Result<M, Error>, before: &[Row], place: usize) -> Outcome {
  let Ok(map) = map else {
    return Outcome::Refused;
  };
  if map.check().is_err() {
    return Outcome::Found;
  }
  let rows = map.rows();
  assert_eq!(rows.len(), before.len(), "byte {place}");
  assert!(rows.iter().all(|row| map.has(&row.0)), "byte {place}");
  match rows.iter().zip(before).filter(|(a, b)| a != b).count() {
    0 => Outcome::Same,
    1 => Outcome::Another,
    _ => panic!("byte {place}: {rows:?}"),
  }
}

/// Changes each byte of a file three times.
fn changed_bytes<M: Map>(name: &str) {
  let dir = Dir::new(name);
  let path = dir.file("map");
  let (whole, used, rows) = small::<M>(&path);
  let mut came = [0; 4];
  for place in 0..whole.len() {
    for flip in [0x01, 0x80, 0xff] {
      let mut bytes = whole.clone();
      bytes[place] ^= flip;
      fs::write(&path, &bytes).unwrap();
      let outcome = outcome(M::read(Options::new(0), &path), &rows, place);
      came[outcome as usize] += 1;
      if place >= used {
        assert_eq!(outcome, Outcome::Same, "byte {place} of {used}");
      }
    }
  }
  // Each of the four has to happen, or this shows nothing.
  assert!(came.iter().all(|&count| count > 0), "{came:?}");

  // Who opens a file for writing looks at the list in the same way, and the tests of the list change
  // every byte of that. Before it, the file has the numbers of the arena.
  for place in 0..256 {
    let mut bytes = whole.clone();
    bytes[place] ^= 0xff;
    fs::write(&path, &bytes).unwrap();
    let map = M::write(Options::new(1000), &path).map(|(map, _)| map);
    outcome(map, &rows, place);
  }
}

#[test]
fn every_changed_byte_is_found_or_does_no_harm() {
  changed_bytes::<Plain>("bytes");
  changed_bytes::<Versioned>("bytes-versions");
}

#[test]
fn a_file_that_was_cut_short_is_refused() {
  let dir = Dir::new("short");
  let path = dir.file("map");
  let (whole, used, rows) = small::<Versioned>(&path);
  let expected = |len| match len {
    len if len < used => Outcome::Refused,
    // Nothing is missing but free memory.
    _ => Outcome::Same,
  };
  for len in 0..=whole.len() {
    fs::write(&path, &whole[..len]).unwrap();
    let map = Versioned::read(Options::new(0), &path);
    assert_eq!(outcome(map, &rows, len), expected(len), "{len} of {used}");
  }
  // A file of zeros is a new one, and so is one of nothing at all. The first bytes of a map are zeros.
  let zeros = whole.iter().take_while(|&&byte| byte == 0).count();
  for len in 0..=zeros {
    fs::write(&path, &whole[..len]).unwrap();
    let (map, found) = Versioned::write(Options::new(4096), &path).unwrap();
    assert_eq!(found, Found::New);
    assert_eq!(map.rows(), []);
  }
  let some = (zeros + 1..whole.len()).step_by(61);
  for len in some.chain([used - 1, used, used + 1]) {
    fs::write(&path, &whole[..len]).unwrap();
    // The file gets longer by this, but not before somebody has looked whether it is whole.
    let map = Versioned::write(Options::new(4096), &path).map(|(map, _)| map);
    assert_eq!(outcome(map, &rows, len), expected(len), "{len} of {used}");
  }
}

/// An order of [`By`] or [`With`] gets keys as their type. So bytes that are no key must not come to
/// it: who decodes them without asking would panic.
#[test]
fn bytes_that_are_no_key_are_found_before_the_order_sees_them() {
  fn damaged<M: Map>(name: &str, part: &[u8]) {
    let dir = Dir::new(name);
    let path = dir.file("map");
    let (map, _) = M::write(Options::new(4096), &path).unwrap();
    for key in [b"alpha", b"gamma", b"omega"] {
      map
        .put(&(key.to_vec(), 1, Some(b"value".to_vec()), 9))
        .unwrap();
    }
    drop(map);

    let mut bytes = fs::read(&path).unwrap();
    let place = bytes.windows(5).rposition(|bytes| bytes == part).unwrap();
    bytes[place] = b'?';
    fs::write(&path, &bytes).unwrap();
    let map = M::read(Options::new(0), &path).unwrap();
    assert!(matches!(map.check(), Err(Damage::Invalid { .. })), "{name}");
    drop(map);
    let (map, _) = M::write(Options::new(4096), &path).unwrap();
    assert!(matches!(map.check(), Err(Damage::Invalid { .. })), "{name}");
  }
  damaged::<SkipMap<RejectingKey, [u8]>>("keys", b"gamma");
  damaged::<SkipMap<RejectingKey, [u8], By<Natural>>>("keys-by", b"gamma");
  damaged::<SkipMap<RejectingKey, [u8], With<Ascend, FirstByte>>>("keys-with", b"alpha");
  damaged::<versioned::SkipMap<RejectingKey, [u8], By<Natural>, Ttl>>("keys-versions", b"omega");
  damaged::<SkipMap<[u8], RejectingKey>>("values", b"value");
}

/// A program ends in the middle of a change. The file is copied at that moment, and another program
/// opens the copy.
#[test]
fn a_program_can_end_at_any_moment() {
  fn ends<M: Map>(name: &str) {
    let dir = Dir::new(name);
    let (path, copy) = (dir.file("map"), dir.file("copy"));
    // With a seed the heights are always the same, and so it always comes to each of the moments.
    let options = Options::new(CAPACITY).with_seed(1);
    let (map, _) = M::write(options, &path).unwrap();
    let moments = [
      Moment::Found,
      Moment::Placed,
      Moment::Linked,
      Moment::Below(1),
      Moment::Below(2),
      Moment::Changed,
    ];
    let (mut rng, mut came) = (Random(3), [0; 6]);
    for _ in 0..300 {
      let which = rng.below(moments.len());
      let (from, to) = (path.clone(), copy.clone());
      at(moments[which], move || {
        fs::write(to, fs::read(from).unwrap()).unwrap()
      });
      let (mut change, before) = (change(&mut rng), map.rows());
      if rng.below(2) == 0 {
        // Most likely a new key. A few of these are on several levels.
        change.0.push(rng.below(256) as u8);
      }
      map.put(&change).unwrap();
      forget();
      // It does not come to every moment.
      if !copy.exists() {
        continue;
      }
      came[which] += 1;
      let expected = if which < 2 { before } else { map.rows() };

      let left = M::read(options, &copy).unwrap();
      assert_eq!(left.check(), Ok(State::Unflushed));
      assert_eq!(left.rows(), expected, "{:?}", moments[which]);
      drop(left);
      let (next, found) = M::write(options, &copy).unwrap();
      assert_eq!(found, Found::Unflushed);
      assert_eq!(next.check(), Ok(State::Unflushed));
      assert_eq!(next.rows(), expected);
      next.put(&change).unwrap();
      assert_eq!(next.check(), Ok(State::Unflushed));
      drop(next);
      fs::remove_file(&copy).unwrap();
    }
    assert!(came.iter().all(|&count| count > 0), "{came:?}");
  }
  ends::<Plain>("ends");
  ends::<Versioned>("ends-versions");
}

/// What a writer and a batch have put into the map is in the file, and what they have not is not.
#[test]
fn a_program_can_end_with_a_writer_and_a_batch() {
  let dir = Dir::new("writer");
  let (path, copy) = (dir.file("map"), dir.file("copy"));
  let options = Options::new(CAPACITY);
  let (map, _) = Plain::write(options, &path).unwrap();
  let keys: Vec<[u8; 1]> = (0..200).map(|i| [i]).collect();
  let (first, second) = keys.split_at(100);

  let mut writer = map.writer();
  for key in first {
    writer.insert(key, b"writer").unwrap();
  }
  let batch = second.iter().map(|key| (&key[..], Some(&b"batch"[..])));
  let reserved = map.reserve(batch).unwrap();
  let copied = |rows: usize| {
    fs::write(&copy, fs::read(&path).unwrap()).unwrap();
    let (left, found) = Plain::write(options, &copy).unwrap();
    assert_eq!(found, Found::Unflushed);
    assert_eq!(left.check(), Ok(State::Unflushed));
    assert_eq!(left.rows(), map.rows());
    assert_eq!(left.len(), rows);
  };
  copied(100);
  reserved.insert();
  copied(200);
  drop(writer);
  copied(200);
}

#[test]
fn a_map_for_reading_refuses_every_change() {
  fn read_only<E>(answer: Result<E, Error>) -> bool {
    matches!(answer, Err(Error::Arena(ArenaError::ReadOnly)))
  }

  let dir = Dir::new("reading");
  let path = dir.file("map");
  let (map, _) = Plain::write(Options::new(4096), &path).unwrap();
  map.insert(b"a", b"1").unwrap();
  map.set_user_word(1, 7).unwrap();
  drop(map);
  let before = fs::read(&path).unwrap();

  let map = Plain::read(Options::new(0), &path).unwrap();
  for key in [&b"a"[..], b"new"] {
    assert!(read_only(map.insert(key, b"2")));
    assert!(read_only(map.insert_with(key, 1, |mut out| out.put(b"2"))));
    assert!(read_only(map.reserve([(key, Some(&b"2"[..]))])));
  }
  assert!(read_only(map.get_or_insert(b"new", b"2")));
  assert!(read_only(map.set_user_word(1, 8)));
  assert!(read_only(map.remove_with_trailer(b"a", ())));
  assert!(catch_unwind(AssertUnwindSafe(|| map.remove(b"a").is_some())).is_err());
  assert!(catch_unwind(AssertUnwindSafe(|| drop(map.writer()))).is_err());
  assert!(catch_unwind(AssertUnwindSafe(|| drop(map.writer_owned()))).is_err());

  // These would change nothing.
  assert!(map.get_or_insert(b"a", b"2").unwrap().is_some());
  assert!(map.remove(b"new").is_none());
  map.flush().unwrap();
  assert_eq!(map.user_word(1), 7);
  assert_eq!(map.get(b"a").unwrap().value(), b"1");
  drop(map);
  assert_eq!(fs::read(&path).unwrap(), before);

  let path = dir.file("versions");
  let (map, _) = Versioned::write(Options::new(4096), &path).unwrap();
  map.insert_with_trailer(1, b"a", b"1", Ttl(9)).unwrap();
  drop(map);
  let map = Versioned::read(Options::new(0), &path).unwrap();
  for version in [0, 1, 2] {
    assert!(read_only(map.insert_with_trailer(
      version,
      b"a",
      b"2",
      Ttl(9)
    )));
    assert!(read_only(map.remove_with_trailer(version, b"a", Ttl(9))));
  }
  assert_eq!(map.at(5).get(b"a").unwrap().value(), b"1");
}

/// A number of the user's own says what the bytes of the keys and values mean. A program that has
/// another number does not get the map.
#[test]
fn another_magic_version_is_refused() {
  let dir = Dir::new("magic");
  let path = dir.file("map");
  let options = Options::new(CAPACITY);
  drop(Plain::write(options.with_magic_version(3), &path).unwrap());
  for version in [0, 2, 4, u16::MAX] {
    let other = options.with_magic_version(version);
    let answers = [
      Plain::read(other, &path).map(drop),
      Plain::write(other, &path).map(drop),
    ];
    for error in answers.map(Result::unwrap_err) {
      assert!(matches!(error, Error::Mismatch(Mismatch::MagicVersion(3))));
      assert!(error.to_string().contains("magic version 3"), "{error}");
    }
  }
  Plain::read(options.with_magic_version(3), &path).unwrap();
  // Without one, a map has the number 0, as every new map that nobody has given one.
  let path = dir.file("none");
  drop(Plain::write(options, &path).unwrap());
  Plain::read(options.with_magic_version(0), &path).unwrap();
}

#[test]
fn another_kind_of_map_is_refused() {
  fn differs<M: Map>(path: &Path) -> Mismatch {
    match M::read(Options::new(0), path).map(drop) {
      Err(Error::Mismatch(how)) => how,
      other => panic!("{other:?}"),
    }
  }

  let dir = Dir::new("kinds");
  let path = dir.file("map");
  drop(Plain::write(Options::new(4096), &path).unwrap());
  let found = differs::<versioned::SkipMap<[u8], [u8]>>(&path);
  assert_eq!(found, Mismatch::Versions);
  let found = differs::<SkipMap<[u8], [u8], Ascend, Ttl>>(&path);
  assert_eq!(found, Mismatch::Trailer(0));
  let bytes = Mismatch::Order(Some("bytes".into()));
  assert_eq!(differs::<SkipMap<[u8], [u8], Descend>>(&path), bytes);
  assert_eq!(differs::<SkipMap<[u8], [u8], By<Natural>>>(&path), bytes);
  // Only how readers group the keys is different here, and a file has nothing of that.
  SkipMap::<[u8], [u8], With<Ascend, FirstByte>>::read(Options::new(0), &path).unwrap();

  let path = dir.file("by");
  drop(SkipMap::<[u8], [u8], By<Natural>>::write(Options::new(4096), &path).unwrap());
  assert_eq!(differs::<Plain>(&path), Mismatch::Order(None));
}

#[test]
fn what_is_no_file_of_a_map_is_refused() {
  let dir = Dir::new("others");
  let missing = dir.file("missing");
  let error = Plain::read(Options::new(4096), &missing).map(drop);
  assert!(matches!(error, Err(Error::IO(error)) if error.kind() == io::ErrorKind::NotFound));
  assert!(!missing.exists());

  let text = dir.file("text");
  for len in [1, 100, 5000] {
    let bytes = vec![b'x'; len];
    fs::write(&text, &bytes).unwrap();
    let answers = [
      Plain::read(Options::new(4096), &text).map(drop),
      Plain::write(Options::new(4096), &text).map(drop),
    ];
    for error in answers {
      assert!(matches!(error, Err(Error::IO(_))), "{len}: {error:?}");
    }
    assert_eq!(fs::read(&text).unwrap(), bytes);
  }
  let error = Plain::write(Options::new(4096), &dir.0).map(drop);
  assert!(matches!(error, Err(Error::IO(_))), "{error:?}");
}

/// Whether there is a free list is in the file, and who only reads need not know. What it has is there
/// for the next program.
#[test]
fn a_file_has_a_free_list_or_none() {
  let dir = Dir::new("free");
  let none = Options::new(4096);
  let some = none.with_freelist(Freelist::Optimistic);
  for (i, (made, other)) in [(none, some), (some, none)].into_iter().enumerate() {
    let path = dir.file(&format!("map-{i}"));
    drop(Plain::write(made, &path).unwrap());
    let error = Plain::write(other, &path).map(drop);
    assert!(matches!(error, Err(Error::IO(_))), "{error:?}");
    drop(Plain::write(made, &path).unwrap());
    Plain::read(other, &path).unwrap();
  }

  // The map is full, and then a batch gives its memory back. Others stand behind it, so it is free.
  let path = dir.file("full");
  let (map, _) = Plain::write(some, &path).unwrap();
  let reserved = map.reserve([(&b"large"[..], Some(&[0; 200][..]))]).unwrap();
  let mut count = 0_u16;
  while map
    .insert_at_height(1, &count.to_be_bytes(), b"", ())
    .is_ok()
  {
    count += 1;
  }
  drop(reserved);
  let (left, len) = (map.remaining(), map.len());
  drop(map);

  // Another kind of free list goes through the same pieces.
  let (map, _) = Plain::write(some.with_freelist(Freelist::Pessimistic), &path).unwrap();
  assert_eq!((map.remaining(), map.len()), (left, len));
  map.insert(b"new", b"value").unwrap();
  assert_eq!((map.remaining(), map.len()), (left, len + 1));
  assert_eq!(map.check(), Ok(State::Unflushed));
}

#[test]
fn a_map_is_flushed_while_others_insert() {
  let dir = Dir::new("flushed");
  let path = dir.file("map");
  let (map, _) = Plain::write(Options::new(1 << 20), &path).unwrap();
  thread::scope(|scope| {
    for id in 0..2_u8 {
      let map = &map;
      scope.spawn(move || {
        for i in 0..1000_u16 {
          let key = [id, (i >> 8) as u8, i as u8];
          map.insert(&key, b"value").unwrap();
        }
      });
    }
    scope.spawn(|| {
      for _ in 0..20 {
        map.flush().unwrap();
      }
    });
  });
  // Nobody writes any more, so the next flush is one that counts.
  map.flush().unwrap();
  assert_eq!(map.check(), Ok(State::Flushed));
  assert_eq!(map.len(), 2000);
  drop(map);
  let (map, found) = Plain::write(Options::new(1 << 20), &path).unwrap();
  assert_eq!(found, Found::Flushed);
  assert_eq!(map.len(), 2000);
}

/// What is written while a flush runs can be on the disk or not. So that flush must not say that the
/// disk has everything, even if another one has begun in between.
#[test]
fn a_flush_marks_nothing_that_it_has_not_seen() {
  let dir = Dir::new("meanwhile");
  let (map, _) = Plain::write(Options::new(CAPACITY), &dir.file("map")).unwrap();
  let map = Arc::new(map);
  let state = |map: &Plain| map.check().unwrap();

  let same = map.clone();
  at(Moment::Written, move || {
    same.insert(b"a", b"1").unwrap();
  });
  map.flush().unwrap();
  assert_eq!(state(&map), State::Unflushed);
  map.flush().unwrap();
  assert_eq!(state(&map), State::Flushed);

  let (begun, go_on) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
  let first = thread::spawn({
    let (map, begun, go_on) = (map.clone(), begun.clone(), go_on.clone());
    move || {
      at(Moment::Written, move || {
        begun.wait();
        go_on.wait();
      });
      map.flush().unwrap();
    }
  });
  begun.wait();
  map.insert(b"b", b"2").unwrap();
  let same = map.clone();
  at(Moment::Written, move || {
    go_on.wait();
    first.join().unwrap();
    assert_eq!(state(&same), State::Unflushed);
  });
  map.flush().unwrap();
  assert_eq!(state(&map), State::Flushed);
}

/// A program can end in the middle of an insert, and the file is then as the insert has left it. What
/// is in memory ends with the program, so there this is damage.
#[test]
fn something_undone_is_damage_in_memory_only() {
  fn halfway(map: Plain) -> Result<State, Damage> {
    let (map, seen) = (Rc::new(map), Rc::new(Cell::new(None)));
    map.insert(b"a", b"1").unwrap();
    let (same, to) = (map.clone(), seen.clone());
    at(Moment::Linked, move || to.set(Some(same.check())));
    map.insert(b"b", b"2").unwrap();
    assert!(map.check().is_ok());
    seen.take().unwrap()
  }
  let dir = Dir::new("halfway");
  let (map, _) = Plain::write(Options::new(4096), &dir.file("map")).unwrap();
  assert_eq!(halfway(map), Ok(State::Unflushed));
  let found = halfway(Plain::alloc());
  assert!(matches!(found, Err(Damage::Back { .. })), "{found:?}");
}

/// What stays in memory has a flag in what Linux says about the memory of a process.
#[cfg(target_os = "linux")]
#[test]
fn the_first_page_stays_in_memory() {
  fn stays(path: &Path) -> bool {
    let name = path.to_str().unwrap();
    let all = fs::read_to_string("/proc/self/smaps").unwrap();
    // The pieces of a file stand there in the order of their addresses, so this is the first page.
    let mut lines = all.lines().skip_while(|line| !line.ends_with(name));
    let flags = lines.find_map(|line| line.strip_prefix("VmFlags:"));
    flags.unwrap().split_whitespace().any(|flag| flag == "lo")
  }

  let dir = Dir::new("locked");
  let path = dir.file("map");
  let options = Options::new(CAPACITY);
  let (map, _) = Plain::write(options, &path).unwrap();
  assert!(!stays(&path));
  drop(map);
  let (map, _) = Plain::write(options.with_lock_meta(true), &path).unwrap();
  assert!(stays(&path));
  drop(map);
  let map = Plain::read(options.with_lock_meta(true), &path).unwrap();
  assert!(stays(&path));
  drop(map);
}

/// Ending a process mid-insert across map writes, writers, and reserved batches leaves version
/// bounds that enclose every entry visible after reopening the file.
#[test]
fn version_bounds_hold_across_process_ends_with_writers_and_batches() {
  fn check_snapshot(options: Options, copy: &Path) {
    let ro = Versioned::read(options, copy).unwrap();
    assert_eq!(ro.check(), Ok(State::Unflushed));
    let entries: Vec<u64> = ro.all().iter().map(|e| e.version()).collect();
    if !entries.is_empty() {
      let min = ro.minimum_version().expect("non-empty map has min version");
      let max = ro.maximum_version().expect("non-empty map has max version");
      assert!(min <= max);
      for &v in &entries {
        assert!(min <= v && v <= max, "version {v} outside [{min}, {max}]");
      }
    }
    drop(ro);

    let (rw, found) = Versioned::write(options, copy).unwrap();
    assert_eq!(found, Found::Unflushed);
    assert_eq!(rw.check(), Ok(State::Unflushed));
    let entries: Vec<u64> = rw.all().iter().map(|e| e.version()).collect();
    if !entries.is_empty() {
      let min = rw.minimum_version().expect("non-empty map has min version");
      let max = rw.maximum_version().expect("non-empty map has max version");
      assert!(min <= max);
      for &v in &entries {
        assert!(min <= v && v <= max, "version {v} outside [{min}, {max}]");
      }
      if max < u64::MAX {
        let next = max + 1;
        rw.insert_with_trailer(next, b"after-crash", b"v", Ttl(9))
          .unwrap();
        assert_eq!(rw.maximum_version(), Some(next));
      }
    }
  }

  let dir = Dir::new("version-bounds");
  let (path, copy) = (dir.file("map"), dir.file("copy"));
  let options = Options::new(CAPACITY).with_seed(1);

  let (map, found) = Versioned::write(options, &path).unwrap();
  assert_eq!(found, Found::New);
  assert_eq!((map.minimum_version(), map.maximum_version()), (None, None));
  drop(map);

  // An empty file opened read-only and read-write still reports `None`.
  let ro = Versioned::read(Options::new(0), &path).unwrap();
  assert_eq!((ro.minimum_version(), ro.maximum_version()), (None, None));
  drop(ro);

  let (map, _) = Versioned::write(options, &path).unwrap();
  let moments = [
    Moment::Found,
    Moment::Placed,
    Moment::Linked,
    Moment::Below(1),
    Moment::Below(2),
    Moment::Changed,
  ];
  let mut rng = Random(7);
  let mut came = [0usize; 6];
  let mut writer = map.writer();

  for step in 0..180_u64 {
    let which = rng.below(moments.len());
    let key = format!("k-{:02}", rng.below(12));
    let version = match step {
      0 => 50,
      1 => 0,
      179 => u64::MAX,
      _ => [10, 20, 30, 50, 120, 250][rng.below(6)],
    };

    match step % 3 {
      0 => {
        let (from, to) = (path.clone(), copy.clone());
        at(moments[which], move || {
          if !to.exists() {
            fs::write(&to, fs::read(&from).unwrap()).unwrap();
          }
        });
        if step % 6 == 0 {
          map
            .insert_with_trailer(version, key.as_bytes(), b"map", Ttl(9))
            .unwrap();
        } else {
          map
            .remove_with_trailer(version, key.as_bytes(), Ttl(9))
            .unwrap();
        }
      }
      1 => {
        let (from, to) = (path.clone(), copy.clone());
        at(moments[which], move || {
          if !to.exists() {
            fs::write(&to, fs::read(&from).unwrap()).unwrap();
          }
        });
        if step % 2 == 1 {
          writer
            .insert_with_trailer(version, key.as_bytes(), b"writer", Ttl(9))
            .unwrap();
        } else {
          writer
            .remove_with_trailer(version, key.as_bytes(), Ttl(9))
            .unwrap();
        }
      }
      _ => {
        let k1 = format!("b-{:02}", rng.below(12));
        let k2 = format!("b-{:02}", rng.below(12));
        let v2 = version.saturating_add(5);
        let batch = [
          (version, k1.as_bytes(), Some(&b"batch"[..]), Ttl(9)),
          (v2, k2.as_bytes(), None, Ttl(9)),
        ];
        let reserved = map.reserve_with_trailer(batch).unwrap();
        // Ending after `reserve` and before `insert` leaves bounds consistent too.
        fs::write(&copy, fs::read(&path).unwrap()).unwrap();
        check_snapshot(options, &copy);
        fs::remove_file(&copy).unwrap();

        let (from, to) = (path.clone(), copy.clone());
        at(moments[which], move || {
          if !to.exists() {
            fs::write(&to, fs::read(&from).unwrap()).unwrap();
          }
        });
        reserved.insert();
      }
    }
    forget();

    if copy.exists() {
      came[which] += 1;
      check_snapshot(options, &copy);
      fs::remove_file(&copy).unwrap();
    }
  }
  drop(writer);
  assert!(came.iter().all(|&count| count > 0), "{came:?}");
  assert_eq!(
    (map.minimum_version(), map.maximum_version()),
    (Some(0), Some(u64::MAX))
  );
}
