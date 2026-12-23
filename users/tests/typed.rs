//! What goes into a typed map, and what comes out.

use keyway::{Ascend, Descend, Invalid, Natural, Out, Stored, check};
use users::memory::Map;

/// A person, by number and name: what a user of the crates writes for a key of two parts.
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

#[test]
fn a_map_of_strings_takes_every_string() -> Result<(), Invalid> {
  let mut map = Map::<String, u64>::new(Ascend);
  let owned = String::from("abd");
  let boxed: Box<str> = "abe".into();
  map.insert("abc", 1)?;
  map.insert(&owned, 2)?;
  map.insert(&boxed, 3)?;
  assert_eq!(map.get("abc"), Some(1));
  assert_eq!(map.get(&owned), Some(2));
  assert_eq!(map.get(&String::from("abe")), Some(3));
  assert_eq!(map.get("ab"), None);
  let keys: Vec<&str> = map.range("abc".."abe")?.map(|(key, _)| key).collect();
  assert_eq!(keys, ["abc", "abd"]);
  Ok(())
}

#[test]
fn bytes_go_in_and_come_out_without_a_detour() -> Result<(), Invalid> {
  let mut map = Map::<[u8], [u8]>::new(Ascend);
  map.insert(b"key", b"value")?;
  map.insert(&vec![0, 1], &[])?;
  map.insert("text".as_bytes(), b"")?;
  let value: Option<&[u8]> = map.get(b"key");
  assert_eq!(value, Some(&b"value"[..]));
  assert_eq!(map.get(&[0, 1]), Some(&[][..]));
  assert_eq!(map.range(..)?.count(), 3);
  Ok(())
}

#[test]
fn numbers_stand_in_their_order() -> Result<(), Invalid> {
  let mut map = Map::<i32, str, Descend>::new(Descend);
  for (number, name) in [
    (1, "one"),
    (-1, "minus one"),
    (256, "256"),
    (-256, "minus 256"),
  ] {
    map.insert(number, name)?;
  }
  let numbers: Vec<i32> = map.range(..)?.map(|(number, _)| number).collect();
  assert_eq!(numbers, [256, 1, -1, -256]);
  assert_eq!(map.get(-1), Some("minus one"));
  Ok(())
}

#[test]
fn a_key_of_two_parts() -> Result<(), Invalid> {
  let ada = PersonRef { id: 1, name: "Ada" };
  let bob = PersonRef { id: 1, name: "Bob" };
  let cleo = PersonRef { id: 300, name: "" };
  let people = [bob, cleo, ada];
  assert_eq!(check::stored::<Person>(&people), Ok(()));
  assert_eq!(check::ordered::<Person>(&people), Ok(()));

  let mut map = Map::<Person, ()>::new(Ascend);
  for person in people {
    map.insert(person, ())?;
  }
  assert!(
    map
      .range(..)?
      .map(|(person, ())| person)
      .eq([ada, bob, cleo])
  );
  assert_eq!(map.get(bob), Some(()));
  let from = PersonRef { id: 2, name: "" };
  assert_eq!(map.range(from..)?.count(), 1);
  Ok(())
}

/// A number that is written with its lowest byte first, so its bytes stand in another order.
struct Little;

impl Stored for Little {
  type View<'a> = u16;

  fn size(_: &u16) -> usize {
    2
  }

  fn encode(view: &u16, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(&view.to_le_bytes())
  }

  fn decode(bytes: &[u8]) -> Result<u16, Invalid> {
    let bytes = bytes.try_into().map_err(|_| Invalid::new("no two bytes"))?;
    Ok(u16::from_le_bytes(bytes))
  }
}

#[test]
fn natural_is_for_types_without_an_order_of_their_bytes() -> Result<(), Invalid> {
  assert!(check::ordered::<Little>(&[1, 256]).is_ok());
  let mut map = Map::<Little, u8, _>::new(Natural::<Little>::new("little"));
  for number in [256, 1, 2, 511] {
    map.insert(number, 0)?;
  }
  let numbers: Vec<u16> = map.range(2..)?.map(|(number, _)| number).collect();
  assert_eq!(numbers, [2, 256, 511]);
  Ok(())
}

#[test]
fn a_value_is_written_into_its_place() -> std::io::Result<()> {
  let mut map = Map::<str, [u8]>::new(Ascend);
  // From something that is read: the closure is called once and can change what it holds.
  let mut source: &[u8] = b"from a file";
  map.insert_with("a", source.len(), |mut out| {
    let room = out.room();
    std::io::Read::read_exact(&mut source, out.zeros(room)?)
  })?;
  assert_eq!(map.get("a"), Some(&b"from a file"[..]));

  // With a serializer that knows `io::Write`, and less than it said.
  map.insert_with("b", 100, |mut out| {
    std::io::Write::write_fmt(&mut out, format_args!("{}", 42))
  })?;
  assert_eq!(map.get("b"), Some(&b"42"[..]));

  // More than it said: nothing is inserted, even if the closure does not mind.
  let error = map.insert_with("c", 1, |mut out| -> Result<(), Invalid> {
    let _ = out.put(b"42");
    Ok(())
  });
  assert!(error.is_err());
  assert_eq!(map.get("c"), None);
  Ok(())
}

/// A text that lies about its size, and one that writes no text.
struct Bad<const WHAT: u8>;

impl<const WHAT: u8> Stored for Bad<WHAT> {
  type View<'a> = &'a str;

  fn size(view: &&str) -> usize {
    if WHAT == 0 { usize::MAX } else { view.len() }
  }

  fn encode(_: &&str, mut out: Out<'_>) -> Result<(), Invalid> {
    out.zeros(1)?[0] = 0xff;
    Ok(())
  }

  fn decode(bytes: &[u8]) -> Result<&str, Invalid> {
    str::decode(bytes)
  }

  unsafe fn decode_unchecked(bytes: &[u8]) -> &str {
    // SAFETY: `decode` takes only UTF-8, and it has taken these bytes.
    unsafe { str::from_utf8_unchecked(bytes) }
  }
}

#[test]
fn a_type_that_lies_does_not_get_in() {
  let mut map = Map::<u8, Bad<0>>::new(Ascend);
  assert_eq!(
    map.insert(1, "a"),
    Err(Invalid::new("there is no memory for its size"))
  );
  let mut map = Map::<u8, Bad<1>>::new(Ascend);
  // `encode` writes no UTF-8, and `decode_unchecked` would take it for granted.
  assert_eq!(map.insert(1, "a"), Err(Invalid::new("no UTF-8")));
  assert_eq!(map.get(1), None);
}
