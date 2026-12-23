//! Orders and equalities of one's own, on views and on bytes.

use core::cmp::{Ordering, Reverse};
use std::sync::Arc;

use keyway::{
  Ascend, Comparator, Descend, Entry, Equivalentor, Invalid, Key, Kind, Natural, Out, Stamp,
  Stored, check,
};
use users::memory::{By, Keys, List, Map, With};

/// A person, by number and name.
struct Person;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct PersonRef<'a> {
  id: u64,
  name: &'a str,
}

impl Stored for Person {
  type View<'a> = PersonRef<'a>;
  const ORDERED: bool = true;

  fn size(view: &PersonRef<'_>) -> usize {
    8 + view.name.len()
  }

  fn encode(view: &PersonRef<'_>, mut out: Out<'_>) -> Result<(), Invalid> {
    u64::encode(&view.id, out.reborrow())?;
    str::encode(&view.name, out)
  }

  fn decode(bytes: &[u8]) -> Result<PersonRef<'_>, Invalid> {
    let (id, name) = bytes.split_at_checked(8).ok_or(Invalid::new("no number"))?;
    Ok(PersonRef {
      id: u64::decode(id)?,
      name: str::decode(name)?,
    })
  }
}

const fn person(id: u64, name: &str) -> PersonRef<'_> {
  PersonRef { id, name }
}

const ADA: PersonRef<'_> = person(7, "Ada");
const BOB: PersonRef<'_> = person(7, "Bob");
const CLEO: PersonRef<'_> = person(9, "Cleo");
const PEOPLE: [PersonRef<'_>; 5] = [CLEO, BOB, person(2, "Bob"), ADA, person(1, "")];

/// People by name. Which way round is known when the program runs.
struct ByName {
  backwards: bool,
}

impl Equivalentor<PersonRef<'_>> for ByName {
  fn equivalent(&self, a: PersonRef<'_>, b: PersonRef<'_>) -> bool {
    a == b
  }
}

impl Comparator<PersonRef<'_>> for ByName {
  fn compare(&self, a: PersonRef<'_>, b: PersonRef<'_>) -> Ordering {
    let side = a.name.cmp(b.name).then(a.id.cmp(&b.id));
    if self.backwards { side.reverse() } else { side }
  }
}

#[test]
fn an_order_of_views_with_a_state() -> Result<(), Invalid> {
  for backwards in [false, true] {
    let order = ByName { backwards };
    assert_eq!(check::comparator(&order, &PEOPLE), Ok(()));
    let mut map = Map::<Person, u8, _>::new(By(order));
    for person in PEOPLE {
      map.insert(person, 0)?;
    }
    let mut names: Vec<(&str, u64)> = map.range(..)?.map(|(key, _)| (key.name, key.id)).collect();
    if backwards {
      names.reverse();
    }
    assert_eq!(
      names,
      [("", 1), ("Ada", 7), ("Bob", 2), ("Bob", 7), ("Cleo", 9)]
    );
    assert_eq!(map.get(BOB), Some(0));
    assert_eq!(map.get(person(8, "Bob")), None);
  }
  Ok(())
}

/// People by number and name. Those with the same number are the same.
#[derive(Clone, Copy)]
struct ById;

impl Equivalentor<PersonRef<'_>> for ById {
  fn equivalent(&self, a: PersonRef<'_>, b: PersonRef<'_>) -> bool {
    a.id == b.id
  }
}

impl Comparator<PersonRef<'_>> for ById {
  fn compare(&self, a: PersonRef<'_>, b: PersonRef<'_>) -> Ordering {
    a.cmp(&b)
  }
}

#[test]
fn an_equality_that_is_coarser_than_the_order() -> Result<(), Invalid> {
  assert_eq!(check::comparator(&ById, &PEOPLE), Ok(()));

  let mut map = Map::<Person, u8, _>::new(By(ById));
  for (value, person) in (1..).zip([BOB, CLEO, ADA]) {
    map.insert(person, value)?;
  }
  // The first of that number from the name on.
  assert_eq!(map.get(person(7, "")), Some(3));
  assert_eq!(map.get(person(7, "B")), Some(1));
  assert_eq!(map.get(person(7, "C")), None);
  // One for each number, the same ones from both ends.
  assert!(map.range(..)?.eq([(ADA, 3), (CLEO, 2)]));
  assert!(map.range(..)?.rev().eq([(CLEO, 2), (ADA, 3)]));
  assert!(map.range(person(7, "B")..)?.eq([(BOB, 1), (CLEO, 2)]));
  let mut both = map.range(..)?;
  assert_eq!(both.next_back(), Some((CLEO, 2)));
  assert_eq!(both.next(), Some((ADA, 3)));
  assert_eq!(both.next_back(), None);
  drop(both);
  // The first entry speaks for the number, also when it is a removal. Bob stands behind it.
  map.remove(ADA)?;
  assert_eq!(map.get(person(7, "")), None);
  assert_eq!(map.get(person(7, "B")), Some(1));
  assert!(map.range(..)?.eq([(CLEO, 2)]));
  assert!(map.range(..)?.rev().eq([(CLEO, 2)]));
  assert_eq!(map.query(7_u64), None);
  map.insert(ADA, 4)?;
  assert!(map.range(..)?.eq([(ADA, 4), (CLEO, 2)]));
  Ok(())
}

/// The same with the order of the bytes, which is that of the views here. Only `equivalent` is asked.
#[test]
fn a_fast_order_with_an_equality_of_ones_own() -> Result<(), Invalid> {
  let mut map = Map::<Person, u8, _>::new(With(Ascend, ById));
  for (value, person) in (1..).zip([BOB, CLEO, ADA]) {
    map.insert(person, value)?;
  }
  assert_eq!(map.get(person(7, "")), Some(3));
  assert_eq!(map.get(person(7, "B")), Some(1));
  assert!(map.range(..)?.eq([(ADA, 3), (CLEO, 2)]));
  assert!(map.range(..)?.rev().eq([(CLEO, 2), (ADA, 3)]));
  Ok(())
}

/// A name and a time, of each name the newest first: a key with a version of its own.
struct Versioned;

impl Stored for Versioned {
  type View<'a> = (&'a str, Reverse<u64>);

  fn size((name, _): &(&str, Reverse<u64>)) -> usize {
    name.len() + 8
  }

  fn encode((name, Reverse(time)): &(&str, Reverse<u64>), mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(name.as_bytes())?;
    u64::encode(time, out)
  }

  fn decode(bytes: &[u8]) -> Result<(&str, Reverse<u64>), Invalid> {
    let (name, time) = bytes
      .split_last_chunk::<8>()
      .ok_or(Invalid::new("no time"))?;
    Ok((str::decode(name)?, Reverse(u64::decode(time)?)))
  }
}

struct Newest;

impl Equivalentor<(&str, Reverse<u64>)> for Newest {
  fn equivalent(&self, a: (&str, Reverse<u64>), b: (&str, Reverse<u64>)) -> bool {
    a.0 == b.0
  }
}

impl Comparator<(&str, Reverse<u64>)> for Newest {
  fn compare(&self, a: (&str, Reverse<u64>), b: (&str, Reverse<u64>)) -> Ordering {
    a.cmp(&b)
  }
}

#[test]
fn a_version_in_the_key() -> Result<(), Invalid> {
  fn as_of<'m>(map: &'m Map<Versioned, str, By<Newest>>, name: &str, time: u64) -> Option<&'m str> {
    map.get((name, Reverse(time)))
  }

  let mut map = Map::<Versioned, str, _>::new(By(Newest));
  for (name, time, value) in [
    ("a", 3, "a3"),
    ("ab", 1, "ab1"),
    ("a", 8, "a8"),
    ("a", 5, "a5"),
  ] {
    map.insert((name, Reverse(time)), value)?;
  }
  assert_eq!(as_of(&map, "a", 7), Some("a5"));
  assert_eq!(as_of(&map, "a", 8), Some("a8"));
  assert_eq!(as_of(&map, "a", 2), None);
  assert_eq!(as_of(&map, "ab", u64::MAX), Some("ab1"));
  assert!(map.range(..)?.map(|(_, value)| value).eq(["a8", "ab1"]));

  // Gone from 6 on, until it is written again. No entry had this time.
  map.remove(("a", Reverse(6)))?;
  let found = [5, 6, 7, 8].map(|time| as_of(&map, "a", time));
  assert_eq!(found, [Some("a5"), None, None, Some("a8")]);
  map.remove(("a", Reverse(9)))?;
  assert!(map.range(..)?.map(|(_, value)| value).eq(["ab1"]));
  assert!(map.range(..)?.rev().map(|(_, value)| value).eq(["ab1"]));
  Ok(())
}

/// Names without regard to case.
struct NoCase;

impl Equivalentor<&str> for NoCase {
  fn equivalent(&self, a: &str, b: &str) -> bool {
    self.compare(a, b).is_eq()
  }
}

impl Comparator<&str> for NoCase {
  fn compare(&self, a: &str, b: &str) -> Ordering {
    let a = a.chars().flat_map(char::to_lowercase);
    a.cmp(b.chars().flat_map(char::to_lowercase))
  }
}

#[test]
fn keys_with_other_bytes_can_be_the_same() -> Result<(), Invalid> {
  assert_eq!(
    check::comparator(&NoCase, &["Ada", "ADA", "bob", ""]),
    Ok(())
  );
  let mut map = Map::<str, u8, _>::new(By(NoCase));
  map.insert("Ada", 1)?;
  map.insert("bob", 2)?;
  // It takes the place of the first, which keeps its spelling.
  map.insert("ADA", 3)?;
  assert_eq!(map.get("ada"), Some(3));
  assert!(map.range(..)?.eq([("Ada", 3), ("bob", 2)]));
  Ok(())
}

/// One can look for a number alone.
impl Equivalentor<PersonRef<'_>, u64> for ById {
  fn equivalent(&self, person: PersonRef<'_>, id: u64) -> bool {
    person.id == id
  }
}

impl Comparator<PersonRef<'_>, u64> for ById {
  fn compare(&self, person: PersonRef<'_>, id: u64) -> Ordering {
    person.id.cmp(&id)
  }
}

/// Names that begin like this.
#[derive(Clone, Copy)]
struct Prefix<'a>(&'a str);

impl Equivalentor<PersonRef<'_>, Prefix<'_>> for ByName {
  fn equivalent(&self, person: PersonRef<'_>, prefix: Prefix<'_>) -> bool {
    person.name.starts_with(prefix.0)
  }
}

impl Comparator<PersonRef<'_>, Prefix<'_>> for ByName {
  fn compare(&self, person: PersonRef<'_>, prefix: Prefix<'_>) -> Ordering {
    if self.equivalent(person, prefix) {
      return Ordering::Equal;
    }
    let side = person.name.cmp(prefix.0);
    if self.backwards { side.reverse() } else { side }
  }
}

#[test]
fn a_search_with_a_type_of_ones_own() -> Result<(), Invalid> {
  assert_eq!(
    check::query(&ById, &PEOPLE, &[0_u64, 1, 2, 7, 9, 10]),
    Ok(())
  );
  let mut map = Map::<Person, u8, _>::new(By(ById));
  for person in PEOPLE {
    map.insert(person, 0)?;
  }
  assert_eq!(map.query(7_u64), Some((ADA, 0)));
  assert_eq!(map.query(8_u64), None);
  let ids = |range: core::ops::RangeInclusive<u64>| -> Vec<u64> {
    map.query_range(range).map(|(key, _)| key.id).collect()
  };
  assert_eq!(ids(2..=7), [2, 7]);
  assert!(ids(3..=6).is_empty());

  let prefixes = ["", "A", "B", "Bob", "Bobby", "D"].map(Prefix);
  for backwards in [false, true] {
    let order = ByName { backwards };
    assert_eq!(check::query(&order, &PEOPLE, &prefixes), Ok(()));
    let mut map = Map::<Person, u8, _>::new(By(order));
    for person in PEOPLE {
      map.insert(person, 0)?;
    }
    let bobs = map.query_range(Prefix("B")..=Prefix("B"));
    let mut bobs: Vec<u64> = bobs.map(|(key, _)| key.id).collect();
    bobs.sort_unstable();
    assert_eq!(bobs, [2, 7]);
  }
  Ok(())
}

/// Without a type, for one search, and on a map with a fast order too.
#[test]
fn a_search_with_a_closure() -> Result<(), Invalid> {
  let mut map = Map::<Person, u8>::new(Ascend);
  for person in PEOPLE {
    map.insert(person, 0)?;
  }
  let id = |id: u64| move |person: PersonRef<'_>| person.id.cmp(&id);
  assert_eq!(map.get_by(id(7)), Some((ADA, 0)));
  assert_eq!(map.get_by(id(8)), None);
  assert!(map.range_by(id(7)).eq([(ADA, 0), (BOB, 0)]));
  assert!(map.range_by(id(7)).rev().eq([(BOB, 0), (ADA, 0)]));
  Ok(())
}

#[test]
fn a_comparator_is_chosen_while_the_program_runs() -> Result<(), Invalid> {
  type Chosen = Arc<dyn for<'a> Comparator<&'a [u8]> + Send + Sync>;

  fn first(chosen: Chosen) -> Result<Vec<u8>, Invalid> {
    let mut map = Map::<[u8], [u8], _>::new(By(chosen));
    map.insert(b"a", b"1")?;
    map.insert(b"B", b"2")?;
    map.insert(b"A", b"3")?;
    let (key, value) = map.range(..)?.next().ok_or(Invalid::new("nothing"))?;
    Ok([key, value].concat())
  }

  assert_eq!(first(Arc::new(Ascend))?, b"A3");
  assert_eq!(first(Arc::new(Descend))?, b"a1");
  assert_eq!(first(Arc::new(BytesNoCase))?, b"a3");

  // On views the same way.
  let people: Box<dyn for<'a> Comparator<PersonRef<'a>>> = Box::new(ByName { backwards: true });
  let mut map = Map::<Person, (), _>::new(By(people));
  for person in PEOPLE {
    map.insert(person, ())?;
  }
  assert_eq!(map.range(..)?.next(), Some((CLEO, ())));
  Ok(())
}

struct BytesNoCase;

impl Equivalentor<&[u8]> for BytesNoCase {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a.eq_ignore_ascii_case(b)
  }
}

impl Comparator<&[u8]> for BytesNoCase {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.to_ascii_lowercase().cmp(&b.to_ascii_lowercase())
  }
}

/// `Natural` is slow and always right.
#[test]
fn views_have_an_order_themselves() -> Result<(), Invalid> {
  assert_eq!(check::comparator(&Natural, &PEOPLE), Ok(()));
  let mut map = Map::<Person, u8, _>::new(By(Natural));
  for person in PEOPLE {
    map.insert(person, 0)?;
  }
  let mut sorted = PEOPLE;
  sorted.sort();
  assert!(map.range(..)?.map(|(key, _)| key).eq(sorted));
  Ok(())
}

/// Keys of two bytes in the order of the bytes. What `WHAT` says decides which are the same.
struct Two<const WHAT: u8>;

impl<const WHAT: u8> Keys for Two<WHAT> {
  fn side(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    match WHAT {
      // The first byte.
      0 => a[0] == b[0],
      // Lies: never, always, and one way only.
      1 => false,
      2 => true,
      _ => a[1] < b[1],
    }
  }
}

/// Numbers that look random and are the same each time.
fn random(state: &mut u64, end: usize) -> usize {
  *state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
  ((*state >> 33) % end as u64) as usize
}

fn list<const WHAT: u8>(state: &mut u64, writes: u64) -> List<Two<WHAT>> {
  let mut list = List::new(Two);
  for seq in 1..=writes {
    let key = [random(state, 3) as u8, random(state, 3) as u8];
    let kind = [Kind::Set, Kind::Set, Kind::Delete, Kind::DeleteSized][random(state, 4)];
    list.insert(Key::new(&key, Stamp::new(seq, kind).unwrap()), &[]);
  }
  list
}

fn has_value(entry: &Entry<'_>) -> bool {
  entry.key().stamp().kind() == Some(Kind::Set)
}

/// What a reader has to see of entries that stand in their order: said once more, in another way.
fn seen<'l>(entries: &[Entry<'l>], seq: u64) -> Vec<Entry<'l>> {
  let old_enough = |entry: &&Entry<'_>| entry.key().stamp().seq() <= seq;
  let mut there: Vec<Entry<'l>> = entries.iter().filter(old_enough).copied().collect();
  // The first with each first byte speaks for all of them.
  there.dedup_by_key(|entry| entry.key().bytes()[0]);
  there.retain(has_value);
  there
}

/// Several entries can be the same key, each with several versions, and the range can begin and end in
/// the middle of them.
#[test]
fn a_walk_gives_one_entry_for_each_key() {
  let mut state = 1;
  for round in 0..if cfg!(miri) { 60 } else { 3000 } {
    let writes = round % 24;
    let list = list::<0>(&mut state, writes);
    let all: Vec<Entry<'_>> = list.entries().collect();
    let from = random(&mut state, all.len() + 1);
    let to = from + random(&mut state, all.len() - from + 1);
    let seq = random(&mut state, 26) as u64;
    let expected = seen(&all[from..to], seq);

    let walk = || list.walk(from..to, seq);
    assert!(walk().eq(expected.iter().copied()));
    assert!(walk().rev().eq(expected.iter().rev().copied()));
    // From both ends in turn: nothing twice, and nothing is left out.
    let mut both = walk();
    let (mut front, mut back) = (Vec::new(), Vec::new());
    loop {
      let next = if random(&mut state, 2) == 0 {
        both.next().map(|entry| front.push(entry))
      } else {
        both.next_back().map(|entry| back.push(entry))
      };
      if next.is_none() {
        break;
      }
    }
    front.extend(back.into_iter().rev());
    assert_eq!(front, expected);

    // A search finds what a walk from there finds first, if it is the same key.
    let key = [random(&mut state, 3) as u8, random(&mut state, 4) as u8];
    let place = all.partition_point(|entry| {
      let (bytes, stamp) = (entry.key().bytes(), entry.key().stamp());
      bytes < &key[..] || bytes == &key[..] && stamp > Stamp::as_of(seq)
    });
    let found = list.get(&key, seq).filter(has_value);
    let first = seen(&all[place..], seq).into_iter().next();
    assert_eq!(
      found,
      first.filter(|entry| entry.key().bytes()[0] == key[0])
    );
  }
}

/// Whatever an equality says, a walk ends, and gives no entry twice.
#[test]
fn an_equality_that_lies() {
  fn walk<const WHAT: u8>() {
    let list = list::<WHAT>(&mut 3, 200);
    let mut keys: Vec<Key<'_>> = Vec::new();
    let mut walk = list.walk(0..200, 200);
    while let Some(entry) = walk.next() {
      keys.push(entry.key());
      keys.extend(walk.next_back().map(|entry| entry.key()));
    }
    let count = keys.len();
    keys.sort_by_key(Key::stamp);
    keys.dedup();
    assert_eq!(keys.len(), count);
    assert_eq!(list.get(&[1, 1], 200).is_some(), WHAT == 2);
  }
  walk::<1>();
  walk::<2>();
  walk::<3>();
}
