//! Tests for `SkipMap`, `versioned::SkipMap`, and their `unsync` counterparts.

use core::cmp::Ordering;
use std::{format, vec::Vec};

use keyway::{Comparable, Comparator, Equivalent, Equivalentor, Invalid, Out, Stored};

use crate::Trailer;

/// What an entry has. The maps have types of their own for entries, so this is a macro.
macro_rules! row {
  ($entry:expr) => {
    ($entry.key(), $entry.value(), $entry.trailer())
  };
  (versions $entry:expr) => {
    (
      $entry.key(),
      $entry.version(),
      $entry.value(),
      $entry.trailer(),
    )
  };
}

/// Returns everything in a map, also what is removed, and looks at it from both ends.
macro_rules! rows {
  ($($versions:ident)? => $map:expr) => {{
    let all = $map.all();
    let rows: Vec<_> = all.iter().map(|entry| row!($($versions)? entry)).collect();
    let mut back: Vec<_> = all.iter().rev().map(|entry| row!($($versions)? entry)).collect();
    back.reverse();
    assert_eq!(rows, back);
    rows
  }};
}

#[cfg(all(
  feature = "memmap",
  target_pointer_width = "64",
  not(target_family = "wasm"),
  not(miri)
))]
mod file;
mod model;
mod unit;
mod versioned;
mod walks;
mod writer;

pub(super) const ARENA_SIZE: u32 = 1 << 20;

pub(super) fn key(i: usize) -> Vec<u8> {
  format!("{i:05}").into_bytes()
}

#[cfg(feature = "std")]
pub(super) fn int_key(i: usize) -> Vec<u8> {
  format!("{i}").into_bytes()
}

pub(super) fn new_value(i: usize) -> Vec<u8> {
  format!("{i:05}").into_bytes()
}

pub(super) fn make_value(i: usize) -> Vec<u8> {
  format!("v{i:05}").into_bytes()
}

/// Deterministic xorshift64* PRNG for model and walk tests.
pub(super) struct Random(pub(super) u64);

impl Random {
  pub(super) fn next(&mut self) -> u64 {
    self.0 = crate::splitmix64(self.0.wrapping_add(0x9e37_79b9_7f4a_7c15));
    self.0
  }

  pub(super) fn below(&mut self, n: usize) -> usize {
    (self.next() as usize) % n
  }
}

/// A `u64` encoded in little-endian bytes (`ORDERED = false`), requiring `By(Natural)`.
pub(super) struct LeU64;

impl Stored for LeU64 {
  type View<'a> = u64;
  const ORDERED: bool = false;

  fn size(_: &u64) -> usize {
    8
  }

  fn encode(v: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(&v.to_le_bytes())
  }

  fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
    bytes
      .try_into()
      .map(u64::from_le_bytes)
      .map_err(|_| Invalid::new("expected 8 bytes"))
  }
}

/// Case-insensitive ordering over `&str` for `By(NoCase)`.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct NoCase;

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

/// Coarser reader equivalence over byte slices: keys with the same first byte are equivalent.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct FirstByte;

impl Equivalentor<&[u8]> for FirstByte {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a.first() == b.first()
  }
}

/// Prefix query over `&str` keys that agrees with `Ascend`, `Descend`, `With`, and `By(Natural)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Prefix<'a>(pub(super) &'a str);

impl Equivalent<Prefix<'_>> for &str {
  fn equivalent(&self, prefix: &Prefix<'_>) -> bool {
    self.starts_with(prefix.0)
  }
}

impl Comparable<Prefix<'_>> for &str {
  fn compare(&self, prefix: &Prefix<'_>) -> Ordering {
    let n = prefix.0.len().min(self.len());
    self.as_bytes()[..n].cmp(prefix.0.as_bytes())
  }
}

/// Coarser reader equivalence over `&str`: keys with the same first three bytes are equivalent.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct FirstThree;

impl Equivalentor<&str> for FirstThree {
  fn equivalent(&self, a: &str, b: &str) -> bool {
    a.as_bytes()[..a.len().min(3)] == b.as_bytes()[..b.len().min(3)]
  }
}

impl Equivalentor<&str, Prefix<'_>> for FirstThree {
  fn equivalent(&self, key: &str, prefix: Prefix<'_>) -> bool {
    key.starts_with(prefix.0)
  }
}

/// A typed record view stored as big-endian `id` followed by UTF-8 `name`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Person<'a> {
  pub(super) id: u64,
  pub(super) name: &'a str,
}

pub(super) struct PersonStore;

impl Stored for PersonStore {
  type View<'a> = Person<'a>;
  const ORDERED: bool = true;

  fn size(view: &Person<'_>) -> usize {
    8 + view.name.len()
  }

  fn encode(view: &Person<'_>, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(&view.id.to_be_bytes())?;
    out.put(view.name.as_bytes())
  }

  fn decode(bytes: &[u8]) -> Result<Person<'_>, Invalid> {
    let (id, name) = bytes
      .split_first_chunk::<8>()
      .ok_or(Invalid::new("missing id"))?;
    Ok(Person {
      id: u64::from_be_bytes(*id),
      name: str::decode(name)?,
    })
  }
}

impl Equivalent<u64> for Person<'_> {
  fn equivalent(&self, id: &u64) -> bool {
    self.id == *id
  }
}

impl Comparable<u64> for Person<'_> {
  fn compare(&self, id: &u64) -> Ordering {
    self.id.cmp(id)
  }
}

/// Comparator ordering `Person` by `(id, name)` and supporting direct `u64` queries via `*_by`.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ByPersonId;

impl Equivalentor<Person<'_>> for ByPersonId {
  fn equivalent(&self, a: Person<'_>, b: Person<'_>) -> bool {
    a == b
  }
}

impl Comparator<Person<'_>> for ByPersonId {
  fn compare(&self, a: Person<'_>, b: Person<'_>) -> Ordering {
    a.id.cmp(&b.id).then(a.name.cmp(b.name))
  }
}

impl Equivalentor<Person<'_>, u64> for ByPersonId {
  fn equivalent(&self, person: Person<'_>, id: u64) -> bool {
    person.id == id
  }
}

impl Comparator<Person<'_>, u64> for ByPersonId {
  fn compare(&self, person: Person<'_>, id: u64) -> Ordering {
    person.id.cmp(&id)
  }
}

/// Deterministic 8-byte expiry trailer driven by `valid_at(now)` (works in `no_std` and Miri).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ttl(pub(super) u64);

impl Trailer for Ttl {
  const SIZE: usize = 8;
  type Now = u64;

  fn now() -> u64 {
    0
  }

  fn is_valid(&self, now: u64) -> bool {
    now < self.0
  }

  fn encode(&self, out: &mut [u8]) {
    out.copy_from_slice(&self.0.to_le_bytes());
  }

  fn decode(bytes: &[u8]) -> Self {
    Self(u64::from_le_bytes(bytes.try_into().unwrap()))
  }
}

/// A trailer whose clock goes on by one each time that somebody looks at it. Each thread has its own.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ticking(pub(super) u64);

#[cfg(feature = "std")]
std::thread_local! {
  static TICKS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

#[cfg(feature = "std")]
impl Ticking {
  /// What the clock says next. Asking here does not move it.
  pub(super) fn next() -> u64 {
    TICKS.get()
  }
}

#[cfg(feature = "std")]
impl Trailer for Ticking {
  const SIZE: usize = 8;
  type Now = u64;

  fn now() -> u64 {
    TICKS.replace(TICKS.get() + 1)
  }

  fn is_valid(&self, now: u64) -> bool {
    now < self.0
  }

  fn encode(&self, out: &mut [u8]) {
    out.copy_from_slice(&self.0.to_le_bytes());
  }

  fn decode(bytes: &[u8]) -> Self {
    Self(u64::from_le_bytes(bytes.try_into().unwrap()))
  }
}

/// Key codec that rejects keys starting with `b'!'` in `encode` and keys starting with `b'?'` in
/// `decode`, for testing invalid-key handling.
pub(super) struct RejectingKey;

impl Stored for RejectingKey {
  type View<'a> = &'a [u8];
  const ORDERED: bool = true;

  fn size(view: &&[u8]) -> usize {
    view.len()
  }

  fn encode(view: &&[u8], mut out: Out<'_>) -> Result<(), Invalid> {
    if view.first() == Some(&b'!') {
      return Err(Invalid::new("unencodable key"));
    }
    out.put(view)
  }

  fn decode(bytes: &[u8]) -> Result<&[u8], Invalid> {
    if bytes.first() == Some(&b'?') {
      return Err(Invalid::new("undecodable key"));
    }
    Ok(bytes)
  }
}

/// Non-`as_bytes` value codec that rejects `u64::MAX` in `encode` and `u64::MAX - 1` in `decode`.
pub(super) struct RejectingVal;

impl Stored for RejectingVal {
  type View<'a> = u64;
  const ORDERED: bool = false;

  fn size(_: &u64) -> usize {
    8
  }

  fn encode(v: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
    if *v == u64::MAX {
      return Err(Invalid::new("unencodable value"));
    }
    out.put(&v.to_le_bytes())
  }

  fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
    let raw: [u8; 8] = bytes
      .try_into()
      .map_err(|_| Invalid::new("expected 8 bytes"))?;
    let v = u64::from_le_bytes(raw);
    if v == u64::MAX - 1 {
      return Err(Invalid::new("undecodable value"));
    }
    Ok(v)
  }
}
