#![deny(unsafe_code)]

//! Configuring maps with `Options` and `Builder`, custom orders (`By`, `With`), and `Expires`.

use core::cmp::Ordering;

use skl::{
  unsync, Ascend, Builder, By, Comparator, Equivalentor, Expires, Freelist, Options, SkipMap, With,
};

#[derive(Clone, Copy, Debug, Default)]
struct CaseInsensitive;

impl Equivalentor<&str> for CaseInsensitive {
  fn equivalent(&self, a: &str, b: &str) -> bool {
    self.compare(a, b).is_eq()
  }
}

impl Comparator<&str> for CaseInsensitive {
  fn compare(&self, a: &str, b: &str) -> Ordering {
    a.chars()
      .flat_map(char::to_lowercase)
      .cmp(b.chars().flat_map(char::to_lowercase))
  }
}

#[derive(Clone, Copy, Debug, Default)]
struct FirstByte;

impl Equivalentor<&[u8]> for FirstByte {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a.first() == b.first()
  }
}

fn main() -> Result<(), skl::Error> {
  // Configure arena options explicitly via `Options` and `Builder`.
  let opts = Options::new(64 * 1024)
    .with_maximum_alignment(4096)
    .with_reserved(16)
    .with_freelist(Freelist::Pessimistic)
    .with_magic_version(1);

  let map: SkipMap<str, u64> = Builder::from(opts).alloc()?;
  map.insert("ada", 36)?;
  map.insert("grace", 85)?;
  assert_eq!(map.get("ada").map(|e| e.value()), Some(36));

  let local: unsync::SkipMap<str, u64> = Builder::from(opts).alloc()?;
  local.insert("alan", 41)?;
  assert_eq!(local.get("alan").map(|e| e.value()), Some(41));

  // Custom decoded comparator with `By`.
  let names =
    Builder::with_comparator(64 * 1024, By(CaseInsensitive)).alloc::<SkipMap<str, u64, _>>()?;
  names.insert("Ada", 1)?;
  let replaced = names.insert("ADA", 2)?.unwrap();
  assert_eq!(replaced.key(), "Ada");
  assert_eq!(replaced.value(), 1);
  assert_eq!(names.get("ada").map(|e| e.value()), Some(2));

  // Coarser reader equivalence with `With` while keeping byte-coded links.
  let grouped =
    Builder::with_comparator(64 * 1024, With(Ascend, FirstByte))
      .alloc::<SkipMap<[u8], [u8], _>>()?;
  grouped.insert(b"a1", b"first")?;
  grouped.insert(b"a2", b"second")?;
  grouped.insert(b"b1", b"third")?;
  let visible: Vec<_> = grouped.iter().map(|e| (e.key(), e.value())).collect();
  assert_eq!(
    visible,
    [
      (b"a1".as_slice(), b"first".as_slice()),
      (b"b1".as_slice(), b"third".as_slice())
    ]
  );

  // Value trailers with deterministic `valid_at` expiration checks.
  let ttl: SkipMap<str, u64, Ascend, Expires> = Builder::new(64 * 1024).alloc()?;
  ttl.insert_with_trailer("session", 1, Expires::at(100))?;
  ttl.insert_with_trailer("pinned", 2, Expires::never())?;
  assert_eq!(ttl.valid_at(50).get("session").map(|e| e.value()), Some(1));
  assert!(ttl.valid_at(100).get("session").is_none());
  assert_eq!(ttl.valid_at(100).get("pinned").map(|e| e.value()), Some(2));
  assert!(!ttl.all().valid_at(100).get("session").unwrap().is_valid());

  Ok(())
}
