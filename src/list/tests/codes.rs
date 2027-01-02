//! What a link knows: held against a table that `codes.py` writes, and the rules of `Code` for
//! every three keys of that table.

use core::cmp::Ordering;
use std::vec::Vec;

use crate::list::{
  node::{compare, Code, Direction, Link, Node, Shape, Value, MAX_HEIGHT, MAX_KEY, MOST},
  order::{code, Ascend, Descend, Key, Probe},
};

struct Row {
  key: Vec<u8>,
  /// The codes of the keys behind this one if the smallest stands first, of the next one first.
  up: Vec<u32>,
  /// The codes of the keys behind this one if the largest stands first, of the smallest one first.
  down: Vec<u32>,
}

/// Reads parts with `+` between them. Each is bytes in hex, or `hh*n` for `n` equal bytes.
fn read(text: &str) -> Vec<u8> {
  let mut key = Vec::new();
  if text == "-" {
    return key;
  }
  for part in text.split('+') {
    let (bytes, times) = part.split_once('*').unwrap_or((part, "1"));
    for _ in 0..times.parse().unwrap() {
      for i in (0..bytes.len()).step_by(2) {
        key.push(u8::from_str_radix(&bytes[i..i + 2], 16).unwrap());
      }
    }
  }
  key
}

/// The lines of the table, without what stands above it.
fn lines() -> impl Iterator<Item = &'static str> {
  include_str!("codes.txt")
    .lines()
    .filter(|line| !line.starts_with('#'))
}

fn table() -> Vec<Row> {
  let codes = |text: &str| {
    text
      .split_whitespace()
      .map(|code| u32::from_str_radix(code, 16).unwrap())
      .collect()
  };
  lines()
    .map(|line| {
      let mut parts = line.split('|');
      Row {
        key: read(parts.next().unwrap()),
        up: codes(parts.next().unwrap()),
        down: codes(parts.next().unwrap()),
      }
    })
    .collect()
}

/// Keys that are hard to tell apart, the smallest first.
pub(super) fn strange_keys() -> Vec<Vec<u8>> {
  // Many tests ask for them, and Miri would take half a minute each time to read the codes as well.
  lines()
    .map(|line| read(line.split('|').next().unwrap()))
    .collect()
}

/// The code of `key` relative to `base`, which stands before it.
fn code_of(key: &[u8], base: &[u8], direction: Direction) -> Code {
  let (_, shared) = compare(base, key, 0);
  Code::new(key, shared, direction)
}

#[test]
fn codes_are_those_of_the_table() {
  let rows = table();
  assert!(rows.windows(2).all(|pair| pair[0].key < pair[1].key));
  for (i, row) in rows.iter().enumerate() {
    let (before, behind) = (&rows[..i], &rows[i + 1..]);
    assert_eq!((before.len(), behind.len()), (row.down.len(), row.up.len()));
    for (other, &wanted) in behind.iter().zip(&row.up) {
      let code = code_of(&other.key, &row.key, Direction::Up);
      assert_eq!(code, Code(wanted), "{:x?} behind {:x?}", other.key, row.key);
    }
    for (other, &wanted) in before.iter().zip(&row.down) {
      let code = code_of(&other.key, &row.key, Direction::Down);
      assert_eq!(code, Code(wanted), "{:x?} behind {:x?}", other.key, row.key);
    }
  }
}

#[test]
fn a_comparison_can_begin_where_the_keys_are_known_to_part() {
  let keys = strange_keys();
  for a in &keys {
    for b in &keys {
      let (side, shared) = compare(a, b, 0);
      assert_eq!(side, a.cmp(b));
      assert_eq!(compare(b, a, 0), (side.reverse(), shared));
      for known in [1, 2, shared / 2, shared.saturating_sub(1), shared] {
        if known <= shared {
          assert_eq!(compare(a, b, known), (side, shared));
        }
      }
      let probe = Key::new(b, &Descend);
      assert_eq!(probe.compare(a, shared), (side.reverse(), shared));
    }
  }
}

/// Holds the codes of two keys behind the same node against the keys themselves.
#[test]
fn the_larger_code_is_the_earlier_key() {
  let mut keys = strange_keys();
  if cfg!(miri) {
    keys = keys.into_iter().step_by(5).collect();
  }
  let mut decided = 0;
  for direction in [Direction::Up, Direction::Down] {
    if direction == Direction::Down {
      keys.reverse();
    }
    for (i, a) in keys.iter().enumerate() {
      for (j, b) in keys.iter().enumerate().skip(i) {
        for k in &keys[j..] {
          let (code_b, code_k) = (code_of(b, a, direction), code_of(k, a, direction));
          assert!(code_b >= code_k, "{b:x?} before {k:x?}, behind {a:x?}");
          if code_b > code_k {
            decided += 1;
            assert_eq!(code_of(k, b, direction), code_k, "{k:x?} at {b:x?}");
          } else {
            // The comparison that has to decide can begin behind what the codes say.
            let (_, shared) = compare(b, k, 0);
            assert!(
              code_b.columns() <= shared,
              "{b:x?} and {k:x?}, behind {a:x?}"
            );
          }
        }
      }
    }
  }
  assert!(decided > 0);
}

/// The order of numbers in little endian, of which the links know the upper half.
struct Numbers;

impl keyway::Comparator<&[u8]> for Numbers {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    number(a).cmp(&number(b))
  }
}

byte_order!(
  Numbers,
  fn summary(&self, key: &[u8]) -> u64 {
    number(key)
  }
);

fn number(key: &[u8]) -> u64 {
  u64::from_le_bytes(key.try_into().unwrap())
}

#[test]
fn another_order_can_bring_a_summary() {
  let numbers = [0, 1, 255, 256, 1 << 32, (1 << 32) + 1, 1 << 40, u64::MAX];
  let keys = numbers.map(u64::to_le_bytes);
  for (i, a) in keys.iter().enumerate() {
    for b in &keys[i + 1..] {
      let (code_a, code_b) = (code(&Numbers, a, 0), code(&Numbers, b, 7));
      assert!(code_a >= code_b);
      assert_eq!(code_a > code_b, number(a) >> 32 < number(b) >> 32);
      let probe = Key::new(b, &Numbers);
      assert_eq!(probe.compare(a, 0), (Ordering::Less, 0));
      assert_eq!(probe.code(3), code_b);
    }
  }
}

#[test]
fn the_ends_of_the_codes() {
  // Nothing is behind the end of a list, so no code is smaller than its code, in both directions.
  assert_eq!(code(&Ascend, b"\xff\xff\xff\xff", 0), Code::END);
  assert_eq!(code(&Descend, b"", 0), Code::END);
  assert_eq!(code(&Descend, b"\0\0\0\x01", 0), Code::END);
  // Two keys with a code between them that is not `SAME` are not the same.
  assert_eq!(code_of(b"ab\0", b"ab", Direction::Up), Code::SAME);
  assert_eq!(code_of(b"ab", b"ab", Direction::Down), Code::SAME);
  assert!(code_of(b"ab\0\x01", b"ab", Direction::Up) < Code::SAME);
  assert!(Code::new(&[7; 765], MOST - 1, Direction::Up) < Code::SAME);
  assert_eq!(Code::new(&[7; 768], MOST, Direction::Up), Code::SAME);
}

#[test]
fn words_keep_what_they_are_given() {
  let link = Link::new(Node(0xfff8_1238), Code(0x12fe_dcba));
  assert_eq!(
    (link.to(), link.code()),
    (Node(0xfff8_1238), Code(0x12fe_dcba))
  );
  for (len, height) in [(0, 1), (MAX_KEY, MAX_HEIGHT), (77, 3)] {
    let shape = Shape::new(len, height);
    assert_eq!((shape.key_len(), shape.height()), (len, height));
  }
  let value = Value::new(u32::MAX, u32::MAX - 1);
  assert_eq!(
    (value.offset(), value.len()),
    (u32::MAX, u32::MAX as usize - 1)
  );
  assert!(!value.is_removed() && Value::REMOVED.is_removed());
  assert_eq!(Value::REMOVED.len(), 0);
}
