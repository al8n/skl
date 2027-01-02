//! What a link knows: the summary code of every key and the layout of packed node words.

use core::cmp::Ordering;
use std::vec::Vec;

use crate::list::{
  node::{Code, Link, Node, Shape, Value, MAX_HEIGHT, MAX_KEY},
  order::{code, Ascend, Descend, Key, Probe},
};

/// Keys that are hard to tell apart: empty, runs of zeros and `0xff`, shared prefixes across word
/// boundaries, and adjacent suffixes.
const STRANGE: &str = "\
- 00 0000 000000 00000000 00*9 00*765 00*766 00*768 00*765+01 000001 0001 00ff 01 0100 010000 010001
61 6100 610000 61000000 6161 616161 61616100 61616161 6162 616200 61620000 616263 61626364 616264
75*3+30*12 75*3+30*11+31 75*3+30*10+31+30 75*3+30*9+313233 75*3+30*9+313234
78*762 78*764 78*765 78*765+00 78*765+0001 78*766 78*765+7900 78*768 78*771 78*764+79
ff ff00 ffff ffff00 ffffff ffffff00 ffffff01 ffffffff ff*12 ff*765 ff*766 feffff";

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

/// Keys that are hard to tell apart, the smallest first.
pub(super) fn strange_keys() -> Vec<Vec<u8>> {
  let mut keys: Vec<Vec<u8>> = STRANGE.split_whitespace().map(read).collect();
  keys.sort();
  keys.dedup();
  keys
}

/// The first four bytes of a key, padded with zeros on the right.
fn prefix(key: &[u8]) -> [u8; 4] {
  let mut head = [0u8; 4];
  let len = key.len().min(4);
  head[..len].copy_from_slice(&key[..len]);
  head
}

/// Holds the codes of two keys against the keys themselves, in both byte orders.
#[test]
fn the_larger_code_is_the_earlier_key() {
  let keys = strange_keys();
  assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));

  let mut decided = 0;
  for (i, a) in keys.iter().enumerate() {
    for b in &keys[i..] {
      let (up_a, up_b) = (code(&Ascend, a), code(&Ascend, b));
      assert!(up_a >= up_b, "ascend: {a:x?} before {b:x?}");
      assert_eq!(up_a > up_b, prefix(a) < prefix(b));
      if up_a > up_b {
        decided += 1;
      }

      let (down_b, down_a) = (code(&Descend, b), code(&Descend, a));
      assert!(down_b >= down_a, "descend: {b:x?} before {a:x?}");
      assert_eq!(down_b > down_a, prefix(b) > prefix(a));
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
      let (code_a, code_b) = (code(&Numbers, a), code(&Numbers, b));
      assert!(code_a >= code_b);
      assert_eq!(code_a > code_b, number(a) >> 32 < number(b) >> 32);
      let probe = Key::new(b, &Numbers);
      assert_eq!(probe.compare(a), Ordering::Less);
      assert_eq!(probe.code(), code_b);
    }
  }
}

#[test]
fn the_ends_of_the_codes() {
  // Nothing is behind the end of a list, so no code is smaller than its code, in both directions.
  assert_eq!(code(&Ascend, b"\xff\xff\xff\xff"), Code::END);
  assert_eq!(code(&Ascend, b"\xff\xff\xff\xff\x01"), Code::END);
  assert_eq!(code(&Descend, b""), Code::END);
  assert_eq!(code(&Descend, b"\0\0\0\0"), Code::END);
  assert_eq!(code(&Descend, b"\0\0\0\0\x01"), Code::END);
  assert!(code(&Descend, b"\0\0\0\x01") > Code::END);
  assert_eq!(code(&Ascend, b""), Code(u32::MAX));
  assert_eq!(code(&Descend, b"\xff\xff\xff\xff"), Code(u32::MAX));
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
