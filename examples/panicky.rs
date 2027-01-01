//! Walks over maps whose order or trailer can panic, to count what each step costs. Only for a look.

use std::{env, hint::black_box, ops::Bound};

use skl::{Ascend, Builder, By, Equivalentor, Natural, SkipMap, Trailer, With};

/// The same first four bytes. Panics for a shorter key.
#[derive(Clone, Copy, Debug)]
struct Four;

impl Equivalentor<&[u8]> for Four {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a[..4] == b[..4]
  }
}

#[derive(Clone, Copy, Debug)]
struct Until(u64);

impl Trailer for Until {
  const SIZE: usize = 8;
  type Now = u64;

  fn now() -> u64 {
    1
  }

  fn is_valid(&self, now: u64) -> bool {
    assert!(self.0 != 77, "no such time");
    now < self.0
  }

  fn encode(&self, out: &mut [u8]) {
    out.copy_from_slice(&self.0.to_le_bytes());
  }

  fn decode(bytes: &[u8]) -> Self {
    Self(u64::from_le_bytes(bytes.try_into().unwrap()))
  }
}

const N: u64 = 1_000;

fn key(i: u64) -> String {
  format!("{:04}/key/{:04}", i % 250, i)
}

macro_rules! walks {
  ($map:expr, $way:expr, $from:expr, $to:expr, $len:ident) => {{
    let map = $map;
    let range = (Bound::Included($from), Bound::Excluded($to));
    let sum = |sum: u64, entry: u64| sum.rotate_left(1).wrapping_add(entry);
    match $way {
      "iter" => map.iter().map(|e| e.value().$len() as u64).fold(0, sum),
      "back" => map
        .iter()
        .rev()
        .map(|e| e.value().$len() as u64)
        .fold(0, sum),
      "range" => map
        .range(range)
        .map(|e| e.value().$len() as u64)
        .fold(0, sum),
      "range_back" => map
        .range(range)
        .rev()
        .map(|e| e.value().$len() as u64)
        .fold(0, sum),
      _ => unreachable!(),
    }
  }};
}

fn main() {
  let args: Vec<String> = env::args().collect();
  let (map, way) = args[1].split_once('-').unwrap();
  let times: u64 = args[2].parse().unwrap();

  let by = Builder::with_comparator(1 << 20, By(Natural))
    .with_seed(42)
    .alloc::<SkipMap<str, [u8], _>>()
    .unwrap();
  let with = Builder::with_comparator(1 << 20, With(Ascend, Four))
    .with_seed(42)
    .alloc::<SkipMap<[u8], [u8], _>>()
    .unwrap();
  let until: SkipMap<[u8], [u8], Ascend, Until> =
    Builder::new(1 << 20).with_seed(42).alloc().unwrap();
  for i in 0..N {
    let key = key(i * 7 % N);
    by.insert(key.as_str(), key.as_bytes()).unwrap();
    with.insert(key.as_bytes(), key.as_bytes()).unwrap();
    until
      .insert_with_trailer(key.as_bytes(), key.as_bytes(), Until(9))
      .unwrap();
  }
  let (from, to) = (key(10), key(200));
  let mut sum = 0_u64;
  for _ in 0..times {
    sum = sum.wrapping_add(match map {
      "by" => walks!(black_box(&by), way, from.as_str(), to.as_str(), len),
      "with" => walks!(black_box(&with), way, from.as_bytes(), to.as_bytes(), len),
      "until" => walks!(black_box(&until), way, from.as_bytes(), to.as_bytes(), len),
      _ => unreachable!(),
    });
  }
  println!("{sum:016x}");
}
