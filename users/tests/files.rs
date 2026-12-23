//! A log record and a filter.

use keyway::{Checksum, Crc32c, Entry, Invalid, Key, Kind, Out, Stamp, Stored, Value, fill};
use users::{filter::Filter, log};

fn key(bytes: &[u8], seq: u64, kind: Kind) -> Key<'_> {
  Key::new(bytes, Stamp::new(seq, kind).unwrap())
}

fn append<V: Stored + ?Sized, C: Checksum>(
  log: &mut Vec<u8>,
  checksum: &C,
  key: Key<'_>,
  value: &V::View<'_>,
) -> Result<(), Invalid> {
  let size = log::size::<C>(key, V::size(value)).ok_or(Invalid::new("it is too long"))?;
  log.reserve(size);
  let write = |out: Out<'_>| log::write(checksum, key, |out| V::encode(value, out), out);
  let len = fill(&mut log.spare_capacity_mut()[..size], write)?.len();
  // SAFETY: `fill` has written so many bytes behind the ones that were there.
  unsafe { log.set_len(log.len() + len) };
  Ok(())
}

#[test]
fn records_come_back() -> Result<(), Invalid> {
  let mut bytes = Vec::new();
  append::<str, _>(&mut bytes, &Crc32c, key(b"a", 1, Kind::Set), &"one")?;
  append::<u64, _>(&mut bytes, &Crc32c, key(b"b", 2, Kind::Set), &7)?;
  append::<(), _>(&mut bytes, &Crc32c, key(b"a", 3, Kind::Delete), &())?;

  let (first, rest) = log::read(&Crc32c, &bytes).unwrap();
  assert_eq!(first.key(), key(b"a", 1, Kind::Set));
  assert_eq!(first.value(), Some(Value::Set(b"one")));
  let (second, rest) = log::read(&Crc32c, rest).unwrap();
  assert_eq!(u64::decode(second.bytes()), Ok(7));
  let (third, rest) = log::read(&Crc32c, rest).unwrap();
  assert_eq!(
    (third.key().stamp().seq(), third.value()),
    (3, Some(Value::Delete))
  );
  assert!(rest.is_empty() && log::read(&Crc32c, rest).is_none());
  Ok(())
}

#[test]
fn a_damaged_record_is_none() -> Result<(), Invalid> {
  let mut bytes = Vec::new();
  append::<str, _>(&mut bytes, &Crc32c, key(b"key", 1, Kind::Set), &"value")?;
  for i in 0..bytes.len() {
    for bit in 0..8 {
      bytes[i] ^= 1 << bit;
      assert!(log::read(&Crc32c, &bytes).is_none(), "byte {i}, bit {bit}");
      bytes[i] ^= 1 << bit;
    }
    assert!(log::read(&Crc32c, &bytes[..i]).is_none(), "cut off at {i}");
  }
  assert!(log::read(&Crc32c, &bytes).is_some());
  Ok(())
}

/// A checksum of 16 bytes, and one whose length is not the one of its type.
struct Wide;

impl Checksum for Wide {
  type Sum = [u8; 16];

  fn name(&self) -> &str {
    "wide"
  }

  fn sum(&self, parts: &[&[u8]]) -> [u8; 16] {
    let four = Crc32c.sum(parts);
    core::array::from_fn(|i| four[i % 4])
  }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Short([u8; 4]);

impl AsRef<[u8]> for Short {
  fn as_ref(&self) -> &[u8] {
    &self.0[..1]
  }
}

struct Lies;

impl Checksum for Lies {
  type Sum = Short;

  fn name(&self) -> &str {
    "lies"
  }

  fn sum(&self, parts: &[&[u8]]) -> Short {
    Short(Crc32c.sum(parts))
  }
}

#[test]
fn a_checksum_has_its_own_width() -> Result<(), Invalid> {
  let mut bytes = Vec::new();
  append::<str, _>(&mut bytes, &Wide, key(b"key", 1, Kind::Set), &"value")?;
  assert_eq!(bytes.len(), 16 + 16 + 3 + 5);
  assert_eq!(log::read(&Wide, &bytes).unwrap().0.bytes(), b"value");
  assert!(log::read(&Crc32c, &bytes).is_none());

  let mut bytes = Vec::new();
  append::<str, _>(&mut bytes, &Lies, key(b"key", 1, Kind::Set), &"value")?;
  assert!(log::read(&Lies, &bytes).is_none());
  Ok(())
}

#[test]
fn a_filter_knows_what_it_was_given() {
  let keys: Vec<Vec<u8>> = (0..1000_u32).map(|i| i.to_be_bytes().to_vec()).collect();
  let filter = Filter::new(keys.iter().map(Vec::as_slice));
  assert!(keys.iter().all(|key| filter.can_have(key)));
  let wrong = (1000..11_000_u32)
    .filter(|i| filter.can_have(&i.to_be_bytes()))
    .count();
  assert!(wrong < 500, "{wrong} of 10,000");
}

#[test]
fn a_stamp_is_one_word() {
  assert_eq!(size_of::<Stamp>(), 8);
  let stamp = Stamp::new(Stamp::MAX_SEQ, Kind::Pointer).unwrap();
  assert_eq!(
    (stamp.seq(), stamp.kind()),
    (Stamp::MAX_SEQ, Some(Kind::Pointer))
  );
  assert_eq!(Stamp::new(Stamp::MAX_SEQ + 1, Kind::Set), None);
  assert!(Stamp::as_of(5) > Stamp::new(5, Kind::Pointer).unwrap());
  assert!(Stamp::as_of(5) < Stamp::new(6, Kind::Delete).unwrap());
  assert_eq!(Stamp::as_of(Stamp::MAX_SEQ), Stamp::NEWEST);
  let newer = Entry::new(Key::new(b"k", Stamp::from_bits(0x0177)), b"?");
  assert_eq!(newer.value(), None);
}

/// The numbers stand in files, so none of them ever changes.
#[test]
fn every_kind_has_its_number() {
  let kinds = [
    (0, Kind::Delete, Value::Delete),
    (1, Kind::Set, Value::Set(b"x")),
    (2, Kind::Pointer, Value::Pointer(b"x")),
    (3, Kind::DeleteRange, Value::DeleteRange(b"x")),
    (7, Kind::DeleteSized, Value::DeleteSized(b"x")),
  ];
  for (number, kind, value) in kinds {
    assert_eq!((Kind::from_u8(number), kind as u8), (Some(kind), number));
    let entry = Entry::new(Key::new(b"k", Stamp::new(9, kind).unwrap()), b"x");
    assert_eq!((entry.value(), value.kind()), (Some(value), kind));
    assert_eq!(kind.is_delete(), number == 0 || number == 7);
  }
  assert_eq!((0..=u8::MAX).filter_map(Kind::from_u8).count(), kinds.len());
}

/// What skl does with a summary of 64 bits: its links have room for 32.
const fn shorten(summary: u64) -> u32 {
  let bits = 64 - summary.leading_zeros();
  if bits <= 27 {
    return summary as u32;
  }
  let dropped = bits - 27;
  ((dropped + 1) << 26) | ((summary >> dropped) as u32 & ((1 << 26) - 1))
}

#[test]
fn a_shorter_summary_does_not_contradict_the_order_either() {
  let mut last = 0;
  for bit in 0..64 {
    for summary in [1 << bit, (1 << bit) + 1, (1 << bit) | (1 << bit) >> 1] {
      let (summary, short): (u64, u32) = (summary, shorten(summary));
      assert!(last <= short || summary <= 2, "{summary:#x}");
      last = short;
    }
  }
  assert!(shorten(0) == 0 && shorten((1 << 27) - 1) == (1 << 27) - 1);
  assert!(shorten(1 << 27) > shorten((1 << 27) - 1));
  assert!(shorten(u64::MAX) >= shorten(u64::MAX - 1));
}
