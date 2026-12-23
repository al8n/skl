//! Holds implementations of the traits against their contracts. For tests.
//!
//! Each function returns the first rule that is broken.

use crate::{Direction, Invalid, Order, Stored, with_bytes};

/// Holds an order against its contract, for every two and every three of `keys`.
///
/// Give it keys that are hard to tell apart: empty ones, prefixes of each other, zeros at the end.
pub fn order<O: Order>(order: &O, keys: &[&[u8]]) -> Result<(), &'static str> {
  if !(1..=255).contains(&order.name().len()) {
    return Err("its name has not 1 to 255 bytes");
  }
  for &a in keys {
    for &b in keys {
      let side = order.compare(a, b);
      if order.compare(b, a) != side.reverse() {
        return Err("two keys stand on the same side of each other");
      }
      if side.is_eq() != (a == b) {
        return Err("only keys with the same bytes are equal");
      }
      match O::BYTES {
        Some(Direction::Up) if side != a.cmp(b) => return Err("it is not the order of the bytes"),
        Some(Direction::Down) if side != b.cmp(a) => {
          return Err("it is not the order of the bytes, turned round");
        }
        _ => {}
      }
      if side.is_lt() {
        if order.summary(a) > order.summary(b) {
          return Err("the summary contradicts the order");
        }
        let separator = order.separator(a, b);
        if order.compare(a, separator).is_ge() || order.compare(separator, b).is_gt() {
          return Err("the separator does not part the keys");
        }
      }
      if side.is_le()
        && keys
          .iter()
          .any(|c| order.compare(b, c).is_le() && order.compare(a, c).is_gt())
      {
        return Err("three keys go round in a circle");
      }
    }
  }
  Ok(())
}

/// Holds a type against its contract, for every one of `views`.
pub fn stored<K: Stored + ?Sized>(views: &[K::View<'_>]) -> Result<(), &'static str> {
  for view in views {
    let checked = written::<K, _>(view, |bytes| {
      if bytes.len() > K::size(view) {
        return Err("a view has more bytes than its size");
      }
      if K::as_bytes(view).is_some_and(|other| other != bytes) {
        return Err("`as_bytes` is not what `encode` writes");
      }
      let Ok(read) = K::decode(bytes) else {
        return Err("`decode` refuses what `encode` has written");
      };
      match written::<K, _>(&read, |again| again == bytes) {
        Ok(true) => Ok(()),
        _ => Err("`decode` gives another view than `encode` got"),
      }
    });
    checked.map_err(|_| "a view cannot be written")??;
  }
  Ok(())
}

/// Looks whether the encodings stand in the same order as the views, for every two of `views`.
pub fn ordered<'v, K>(views: &[K::View<'v>]) -> Result<(), &'static str>
where
  K: Stored + ?Sized,
  K::View<'v>: Ord,
{
  for a in views {
    for b in views {
      let side = with_bytes::<K, _>(a, |a| with_bytes::<K, _>(b, |b| a.cmp(b)));
      let Ok(Ok(side)) = side else {
        return Err("a view cannot be written");
      };
      if K::ORDERED && side != a.cmp(b) {
        return Err("the bytes stand in another order than the views");
      }
      if side.is_eq() != a.cmp(b).is_eq() {
        return Err("two views have the same bytes, or one has two encodings");
      }
    }
  }
  Ok(())
}

/// Calls `f` with what `encode` writes, even if the view has its bytes already.
fn written<K: Stored + ?Sized, R>(
  view: &K::View<'_>,
  f: impl FnOnce(&[u8]) -> R,
) -> Result<R, Invalid> {
  let mut buffer = [core::mem::MaybeUninit::uninit(); 1024];
  Ok(f(crate::fill(&mut buffer, |out| K::encode(view, out))?))
}

/// Walks along a cursor in all ways and compares what it finds.
///
/// Put a cursor that has to wait into a [`Blocking`](crate::Blocking) first.
#[cfg(any(feature = "std", feature = "alloc"))]
#[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
pub fn cursor<C, O>(cursor: &mut C, order: &O) -> Result<(), &'static str>
where
  C: crate::Cursor<Need = core::convert::Infallible>,
  O: Order,
{
  use std::vec::Vec;

  use crate::{Entry, Key, Trailer};

  type Row = (Vec<u8>, Trailer, Vec<u8>);

  const FAILED: &str = "it fails";

  let row = |entry: Entry<'_>| -> Row {
    let key = entry.key();
    (key.bytes().to_vec(), key.trailer(), entry.bytes().to_vec())
  };
  let stands_on = |cursor: &C, row: Option<&Row>| -> bool {
    let entry = cursor.entry();
    entry.map(|entry| (entry.key().bytes(), entry.key().trailer(), entry.bytes()))
      == row.map(|(key, trailer, bytes)| (key.as_slice(), *trailer, bytes.as_slice()))
  };

  let mut rows = Vec::new();
  cursor.first().map_err(|_| FAILED)?;
  while let Some(entry) = cursor.entry() {
    rows.push(row(entry));
    cursor.next().map_err(|_| FAILED)?;
  }
  let key = |i: usize| Key::new(&rows[i].0, rows[i].1);
  if (1..rows.len()).any(|i| key(i - 1).compare(&key(i), order).is_gt()) {
    return Err("`next` goes back");
  }

  cursor.next().map_err(|_| FAILED)?;
  if !stands_on(cursor, None) {
    return Err("`next` leaves the end");
  }
  for row in rows.iter().rev() {
    cursor.prev().map_err(|_| FAILED)?;
    if !stands_on(cursor, Some(row)) {
      return Err("`prev` does not go back where `next` came from");
    }
  }
  for _ in 0..2 {
    cursor.prev().map_err(|_| FAILED)?;
    if !stands_on(cursor, None) {
      return Err("`prev` leaves the front");
    }
  }
  cursor.next().map_err(|_| FAILED)?;
  if !stands_on(cursor, rows.first()) {
    return Err("`next` does not go from the front to the first entry");
  }
  cursor.last().map_err(|_| FAILED)?;
  if !stands_on(cursor, rows.last()) {
    return Err("`last` does not go to the last entry");
  }

  for i in 0..rows.len() {
    // Entries that are the same in all but their bytes are one place.
    let from = (0..=i)
      .rev()
      .take_while(|&j| key(j) == key(i))
      .last()
      .unwrap_or(i);
    cursor.seek_lt(key(i)).map_err(|_| FAILED)?;
    if !stands_on(cursor, from.checked_sub(1).map(|before| &rows[before])) {
      return Err("`seek_lt` does not go to the last entry before the key");
    }
    cursor.seek_ge(key(i)).map_err(|_| FAILED)?;
    if !stands_on(cursor, rows.get(from)) {
      return Err("`seek_ge` does not go to the first entry that is not before the key");
    }
    // Back and forth from here: a cursor over several has to turn all of them.
    cursor.prev().map_err(|_| FAILED)?;
    cursor.next().map_err(|_| FAILED)?;
    cursor.next().map_err(|_| FAILED)?;
    cursor.prev().map_err(|_| FAILED)?;
    if !stands_on(cursor, rows.get(from)) {
      return Err("a step forth and a step back do not end where they began");
    }
  }
  Ok(())
}

#[cfg(all(test, feature = "std"))]
mod tests {
  use std::vec::Vec;

  use super::{order, ordered, stored};
  use crate::{Ascend, Descend, Direction, Invalid, Natural, Order, Out, Stored};

  fn strange_keys() -> Vec<Vec<u8>> {
    let letters: [&[u8]; 5] = [b"", b"\0", b"a", b"b", b"\xff"];
    let mut keys = Vec::new();
    for a in letters {
      for b in letters {
        for c in letters {
          keys.push([a, b, c].concat());
        }
      }
    }
    keys.extend([
      b"common prefix 1".to_vec(),
      b"common prefix 12".to_vec(),
      b"common 9".to_vec(),
    ]);
    keys.sort();
    keys.dedup();
    keys
  }

  fn holds<O: Order>(which: &O) -> Result<(), &'static str> {
    let keys = strange_keys();
    let keys: Vec<&[u8]> = keys.iter().map(Vec::as_slice).collect();
    order(which, &keys)
  }

  #[test]
  fn the_orders_of_the_crate_are_orders() {
    assert_eq!(holds(&Ascend), Ok(()));
    assert_eq!(holds(&Descend), Ok(()));
    assert_eq!(holds(&&Descend), Ok(()));
    assert_eq!(holds(&Natural::<str>::new("names")), Ok(()));
    assert_eq!(holds(&Natural::<u8>::new("bytes")), Ok(()));
  }

  #[test]
  fn separators_are_short() {
    let up = |a: &'static str, b: &'static str| Ascend.separator(a.as_bytes(), b.as_bytes());
    assert_eq!(up("user:0041", "user:0107"), b"user:01");
    assert_eq!(up("abc", "abcd"), b"abcd");
    assert_eq!(up("a", "b"), b"b");
    let down = |a: &'static str, b: &'static str| Descend.separator(a.as_bytes(), b.as_bytes());
    assert_eq!(down("user:0107", "user:0041"), b"user:01");
    assert_eq!(down("user:01", "user:0041"), b"user:0041");
    assert_eq!(down("abcd", "abc"), b"abc");
  }

  /// Does not tell apart the case of letters, and says so in the wrong place.
  struct NoCase;

  impl Order for NoCase {
    fn name(&self) -> &str {
      "no case"
    }

    fn compare(&self, a: &[u8], b: &[u8]) -> core::cmp::Ordering {
      let lower = |key: &[u8]| key.to_ascii_lowercase();
      lower(a).cmp(&lower(b))
    }
  }

  struct Wrong<const WHAT: u8>;

  impl<const WHAT: u8> Order for Wrong<WHAT> {
    const BYTES: Option<Direction> = if WHAT == 0 {
      Some(Direction::Down)
    } else {
      None
    };

    fn name(&self) -> &str {
      if WHAT == 1 { "" } else { "wrong" }
    }

    fn compare(&self, a: &[u8], b: &[u8]) -> core::cmp::Ordering {
      a.cmp(b)
    }

    fn summary(&self, key: &[u8]) -> u64 {
      if WHAT == 2 { !(key.len() as u64) } else { 0 }
    }

    fn separator<'k>(&self, a: &'k [u8], b: &'k [u8]) -> &'k [u8] {
      if WHAT == 3 { a } else { b }
    }
  }

  #[test]
  fn wrong_orders_are_found() {
    assert_eq!(
      order(&NoCase, &[b"AB", b"ab"]),
      Err("only keys with the same bytes are equal")
    );
    assert_eq!(
      holds(&Wrong::<0>),
      Err("it is not the order of the bytes, turned round")
    );
    assert_eq!(holds(&Wrong::<1>), Err("its name has not 1 to 255 bytes"));
    assert_eq!(holds(&Wrong::<2>), Err("the summary contradicts the order"));
    assert_eq!(
      holds(&Wrong::<3>),
      Err("the separator does not part the keys")
    );
    assert_eq!(holds(&Wrong::<4>), Ok(()));
  }

  macro_rules! numbers {
    ($($number:ident),+) => {$({
      let numbers = [$number::MIN, $number::MIN + 1, 0, 1, 2, 63, 64, $number::MAX - 1, $number::MAX];
      assert_eq!(stored::<$number>(&numbers), Ok(()));
      assert_eq!(ordered::<$number>(&numbers), Ok(()));
    })+};
  }

  #[test]
  fn the_types_of_the_crate_keep_their_order() {
    numbers!(u8, u16, u32, u64, u128, i8, i16, i32, i64, i128);
    assert_eq!(ordered::<i64>(&[-1, -2, -256, 255, 256]), Ok(()));
    let words = ["", "a", "a\0", "ab", "b", "é", "漢", "😀"];
    assert_eq!(stored::<str>(&words), Ok(()));
    assert_eq!(ordered::<str>(&words), Ok(()));
    assert_eq!(ordered::<String>(&words), Ok(()));
    assert_eq!(ordered::<[u8; 2]>(&[b"ab", b"aa", b"b\0"]), Ok(()));
    let bytes: [&[u8]; 3] = [b"ab", b"a", b""];
    assert_eq!(ordered::<Vec<u8>>(&bytes), Ok(()));
    assert_eq!(ordered::<bool>(&[true, false]), Ok(()));
    assert_eq!(stored::<()>(&[()]), Ok(()));
  }

  #[test]
  fn floats_stand_in_their_total_order() {
    let mut numbers = [
      0.0,
      -0.0,
      1.5,
      -1.5,
      f64::MIN,
      f64::MAX,
      f64::INFINITY,
      -f64::INFINITY,
    ];
    assert_eq!(stored::<f64>(&numbers), Ok(()));
    assert_eq!(stored::<f64>(&[f64::NAN, -f64::NAN]), Ok(()));
    numbers.sort_by(f64::total_cmp);
    let bytes = |view: f64| crate::with_bytes::<f64, _>(&view, <[u8]>::to_vec).unwrap();
    assert!(numbers.windows(2).all(|two| bytes(two[0]) < bytes(two[1])));
    let bytes = |view: f32| crate::with_bytes::<f32, _>(&view, <[u8]>::to_vec).unwrap();
    assert!(bytes(-1.0) < bytes(-0.5) && bytes(-0.0) < bytes(0.0) && bytes(0.5) < bytes(1.0));
    assert_eq!(stored::<f32>(&[-1.0, -0.0, 0.0, 7.25]), Ok(()));
  }

  #[test]
  fn foreign_bytes_are_refused() {
    assert!(u32::decode(b"abc").is_err() && u32::decode(b"abcde").is_err());
    assert!(str::decode(b"\xff").is_err());
    assert!(bool::decode(&[2]).is_err());
    assert!(<()>::decode(b"a").is_err());
    assert!(<[u8; 3]>::decode(b"ab").is_err());
  }

  /// Each number breaks one rule.
  struct Liar<const WHAT: u8>;

  impl<const WHAT: u8> Stored for Liar<WHAT> {
    type View<'a> = u8;

    fn size(_: &u8) -> usize {
      if WHAT == 0 { 0 } else { 1 }
    }

    fn encode(view: &u8, mut out: Out<'_>) -> Result<(), Invalid> {
      // It hides that there was no room.
      let _ = out.put(&[*view]);
      Ok(())
    }

    fn decode(bytes: &[u8]) -> Result<u8, Invalid> {
      match WHAT {
        1 => Err(Invalid::new("never")),
        2 => Ok(bytes[0].wrapping_add(1)),
        _ => Ok(bytes[0]),
      }
    }

    fn as_bytes<'v>(_: &'v u8) -> Option<&'v [u8]> {
      if WHAT == 3 { Some(b"x") } else { None }
    }
  }

  #[test]
  fn wrong_types_are_found() {
    assert_eq!(
      stored::<Liar<0>>(&[7]),
      Err("a view has more bytes than its size")
    );
    assert_eq!(
      stored::<Liar<1>>(&[7]),
      Err("`decode` refuses what `encode` has written")
    );
    assert_eq!(
      stored::<Liar<2>>(&[7]),
      Err("`decode` gives another view than `encode` got")
    );
    assert_eq!(
      stored::<Liar<3>>(&[7]),
      Err("`as_bytes` is not what `encode` writes")
    );
    assert_eq!(stored::<Liar<4>>(&[7]), Ok(()));
    // Whoever hides that there was no room is found out by the one who gave the buffer.
    assert!(crate::with_bytes::<Liar<0>, _>(&7, |_| ()).is_err());
  }
}
