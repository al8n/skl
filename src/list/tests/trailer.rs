//! A reader sees the first member of an equivalent group in range, including when it hides the rest.

use core::{cell::Cell, cmp::Reverse, ops::Bound, sync::atomic::Ordering::Relaxed};
use std::{
  collections::BTreeMap,
  panic::{catch_unwind, AssertUnwindSafe},
  vec::Vec,
};

use among::Among;
use keyway::{Equivalentor, Order};
use rarena_allocator::offset::Allocator;

use crate::{
  error::Error,
  list::{
    memory::Word,
    node::Value,
    order::{Grouped, Policy},
    Ascend, Damage, Descend, Edge, Entry, Existing, Fill, Key, List, Local, Memory, Put, Shared,
    Trailer, Walk,
  },
};

use super::{arena, at, build::height, search::Plain, Moment};

#[derive(Clone, Copy)]
struct ById;

impl Equivalentor<&[u8]> for ById {
  fn equivalent(&self, key: &[u8], query: &[u8]) -> bool {
    key.first() == query.first()
  }
}

std::thread_local! {
  static READS: Cell<usize> = const { Cell::new(0) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Until(pub(super) u64);

impl Trailer for Until {
  const SIZE: usize = 8;
  type Now = u64;

  fn now() -> u64 {
    READS.set(READS.get() + 1);
    4
  }

  fn is_valid(&self, now: u64) -> bool {
    now < self.0
  }

  fn encode(&self, out: &mut [u8]) {
    assert_eq!(&*out, &[0; 8]);
    assert_ne!(self.0, u64::MAX, "encoder failed");
    out.copy_from_slice(&self.0.to_le_bytes());
  }

  fn decode(bytes: &[u8]) -> Self {
    Self(u64::from_le_bytes(bytes.try_into().unwrap()))
  }
}

fn put<'a, O: Policy, M: Memory, const V: bool>(
  list: &'a List<O, M, V, Until>,
  key: &[u8],
  version: u64,
  until: u64,
  value: Option<&[u8]>,
  existing: Existing,
) -> Put<'a, O, M, V, Until> {
  let payload = (Until(until), value);
  let height = height(list.len());
  // SAFETY: The reservation comes from this list's arena.
  let result =
    unsafe { list.insert_with_trailer(&mut list.arena(), height, version, key, payload, existing) };
  list.check().unwrap();
  result.unwrap()
}

// The model orders by key and then by decreasing version. Grouping is a separate pass over the
// visible rows, independent of the list's comparator and trailer hooks.
type Row = ([u8; 4], u64, u64, bool);
type BoundKey = Bound<&'static [u8]>;

fn row<O, M: Memory, const V: bool>(entry: Entry<'_, O, M, V, Until>) -> Row {
  let version = entry.version();
  if let Some(bytes) = entry.value() {
    assert_eq!(bytes, version.to_le_bytes());
  }
  (
    entry.key().try_into().unwrap(),
    version,
    entry.trailer().0,
    entry.value().is_some(),
  )
}

fn in_bound(order: &impl Order, key: &[u8], bound: BoundKey, lower: bool) -> bool {
  let (Bound::Included(edge) | Bound::Excluded(edge)) = bound else {
    return true;
  };
  let side = order.compare(key, edge);
  if side.is_eq() {
    matches!(bound, Bound::Included(_))
  } else {
    lower == side.is_gt()
  }
}

fn range<O: Order, M: Memory, const V: bool, const ALL: bool>(
  list: &List<Grouped<O, ById>, M, V, Until>,
  rows: &[Row],
  version: u64,
  bounds: (BoundKey, BoundKey),
  seek: BoundKey,
) {
  let order = &list.order().0;
  let expected = |from, to| {
    let mut group = None;
    rows
      .iter()
      .copied()
      .filter(|&(key, v, until, live)| {
        v <= version
          && in_bound(order, &key, bounds.0, true)
          && in_bound(order, &key, bounds.1, false)
          && in_bound(order, &key, from, true)
          && in_bound(order, &key, to, false)
          && (ALL || group.replace(key[0]) != Some(key[0]) && live && until > 4)
      })
      .collect::<Vec<_>>()
  };

  let probe = |key| Key::new(key, list.order());
  let start = Edge::start(bounds.0.map(probe));
  let end = Edge::end(bounds.1.map(probe));
  let (start, end) = (start.as_ref(), end.as_ref());
  let new = Walk::<_, _, V, ALL, _>::new(list, version);
  let check = |walk: Walk<'_, Grouped<O, ById>, M, V, ALL, Until>, wanted: &[Row]| {
    for pattern in [0_u8, 255, 0b1010_0101] {
      let mut walk = walk;
      let mut left = wanted;
      for step in 0..wanted.len() {
        let (entry, (next, rest)) = if pattern & (1 << (step % 8)) == 0 {
          (walk.next(start, end), left.split_first().unwrap())
        } else {
          (walk.next_back(start, end), left.split_last().unwrap())
        };
        assert_eq!(
          entry.map(row),
          Some(*next),
          "{bounds:?} at {version}, all={ALL}"
        );
        left = rest;
      }
      assert!(walk.next(start, end).is_none());
      assert!(walk.next_back(start, end).is_none());
    }
  };
  let wanted = expected(Bound::Unbounded, Bound::Unbounded);
  check(new, &wanted);

  let mut walk = new;
  walk.next_back(start, end);
  let from = expected(seek, Bound::Unbounded);
  let edge = Edge::start(seek.map(probe));
  let first = walk.seek_forward(edge.as_ref(), start, end).map(row);
  assert_eq!(first.as_ref(), from.first());
  check(walk, from.get(1..).unwrap_or_default());

  let to = expected(Bound::Unbounded, seek);
  let edge = Edge::end(seek.map(probe));
  let last = walk.seek_backward(edge.as_ref(), start, end).map(row);
  assert_eq!(last.as_ref(), to.last());
  let rest = last.map_or(&[][..], |found| {
    let i = wanted.iter().position(|row| *row == found).unwrap();
    &wanted[i + 1..]
  });
  check(walk, rest);
}

fn groups<O: Order, M: Memory, const V: bool>(order: O) {
  use Bound::{Excluded, Included, Unbounded};
  let list: List<_, M, V, Until> = List::new_in(arena::<M>(8192), Grouped(order, ById)).unwrap();
  let mut model = BTreeMap::new();
  // At 4 the backward walk must cross a002@9 to reach a001@2. The removal and the expired
  // version each hide another live key, unless the lower bound excludes the first member.
  let data: [Row; 13] = [
    (*b"a002", 3, 8, true),
    (*b"a001", 2, 9, true),
    (*b"a002", 9, 6, true),
    (*b"b002", 1, 8, true),
    (*b"b001", 2, 7, false),
    (*b"c001", 1, 9, true),
    (*b"c001", 2, 4, true),
    (*b"c002", 3, 8, true),
    (*b"d100", 9, 8, true),
    (*b"d101", 7, 9, true),
    (*b"d200", 1, 7, true),
    (*b"e001", 4, 8, true),
    (*b"e002", 3, 7, true),
  ];
  for (key, v, until, live) in data {
    let v = if V { v } else { 0 };
    let bytes = v.to_le_bytes();
    put(
      &list,
      &key,
      v,
      until,
      live.then_some(&bytes[..]),
      Existing::Replace,
    );
    model.insert((key, Reverse(v)), (until, live));
  }
  assert_eq!(list.len(), model.len());
  let mut rows: Vec<Row> = model
    .into_iter()
    .map(|((key, Reverse(v)), (until, live))| (key, v, until, live))
    .collect();
  let order = &list.order().0;
  rows.sort_by(|a, b| order.compare(&a.0, &b.0));

  let edges: [BoundKey; 10] = [
    Unbounded,
    Included(b"a002"),
    Excluded(b"a001"),
    Included(b"c001"),
    Excluded(b"c001"),
    Included(b"b002"),
    Excluded(b"d100"),
    Included(b"d10"),
    Excluded(b"e001"),
    Included(b"e002"),
  ];
  let versions: &[u64] = if !V || cfg!(miri) {
    &[4]
  } else {
    &[0, 2, 4, 9]
  };
  for &version in versions {
    for key in [
      &b"a"[..],
      b"a001",
      b"a002",
      b"b001",
      b"c001",
      b"d",
      b"d10",
      b"d199",
      b"e003",
      b"z",
    ] {
      let first = rows
        .iter()
        .find(|(k, v, _, _)| k[0] == key[0] && order.compare(k, key).is_ge() && *v <= version);
      let probe = Key::new(key, list.order());
      assert_eq!(list.get(&probe, version).map(row).as_ref(), first);
      let visible = first.filter(|(_, _, until, live)| *live && *until > 4);
      assert_eq!(list.get_visible(&probe, version).map(row).as_ref(), visible);
    }
    for (i, &start) in edges.iter().enumerate() {
      for (j, &end) in edges.iter().enumerate() {
        if cfg!(miri) && i > 0 && j > 0 {
          continue;
        }
        let seek = edges[(3 * i + 7 * j + 1) % edges.len()];
        range::<_, _, V, false>(&list, &rows, version, (start, end), seek);
        range::<_, _, V, true>(&list, &rows, version, (start, end), seek);
      }
    }
  }
}

#[test]
fn equivalent_keys_follow_the_range() {
  groups::<_, Shared, true>(Ascend);
  groups::<_, Local, true>(Descend);
  groups::<_, Local, false>(Ascend);
  groups::<_, Shared, false>(Descend);
  groups::<_, Shared, true>(Plain);
}

#[test]
fn expiry_hides_older_versions() {
  let list: List<_, Local, true, Until> = List::new_in(arena::<Local>(4096), Ascend).unwrap();
  for (key, v, until) in [(b"a", 1, 10), (b"a", 2, 4), (b"b", 1, 9), (b"c", 1, 8)] {
    put(&list, key, v, until, Some(key), Existing::Replace);
  }
  let probe = Key::new(b"a", list.order());
  READS.set(0);
  assert!(list.get_visible(&probe, 0).is_none());
  assert_eq!(READS.get(), 0);
  assert!(list.get_visible(&probe, 2).is_none());
  assert_eq!(READS.get(), 1);
  assert_eq!(list.get_visible(&probe, 1).unwrap().version(), 1);
  assert_eq!(READS.get(), 2);

  let edge: Option<&Edge<Key<'_, Ascend>>> = None;
  let mut walk = Walk::<_, _, true, false, _>::new(&list, 2);
  assert_eq!(walk.next(edge, edge).unwrap().key(), b"b");
  assert_eq!(walk.next_back(edge, edge).unwrap().key(), b"c");
  assert!(walk.next_back(edge, edge).is_none());
  assert_eq!(walk.seek_forward(edge, edge, edge).unwrap().key(), b"b");
  assert_eq!(walk.seek_backward(edge, edge, edge).unwrap().key(), b"c");
  walk.reset();
  assert_eq!(walk.next_back(edge, edge).unwrap().key(), b"c");
  assert_eq!(walk.next_back(edge, edge).unwrap().key(), b"b");
  assert!(walk.next_back(edge, edge).is_none());
  assert_eq!(READS.get(), 3);

  let mut earlier = Walk::<_, _, true, false, _>::at(&list, 2, 3);
  assert_eq!(earlier.next(edge, edge).unwrap().version(), 2);
  let mut all = Walk::<_, _, true, true, _>::at(&list, 2, 4);
  let expired = all.next(edge, edge).unwrap();
  assert_eq!(expired.trailer(), Until(4));
  assert!(!expired.is_valid(4));
  assert_eq!(expired.value(), Some(&b"a"[..]));
  assert_eq!(all.next(edge, edge).unwrap().version(), 1);
  assert_eq!(READS.get(), 3);
}

#[test]
fn one_word_keeps_a_snapshot_and_accounts_for_every_trailer() {
  let list: List<_, Shared, false, Until> = List::new_in(arena::<Shared>(4096), Ascend).unwrap();
  let old = Some(&b"old"[..]);
  let probe = Key::new(b"k", list.order());
  put(&list, b"k", 0, 3, old, Existing::Replace);
  let saved = list.get(&probe, 0).unwrap();
  assert_eq!(saved.value.len(), 8 + 3);
  let before = list.arena().discarded();
  let replaced = put(&list, b"k", 0, 8, Some(b""), Existing::Keep);
  assert!(matches!(replaced, Put::Replaced(entry) if entry.value == saved.value));
  let empty = list.get_visible(&probe, 0).unwrap();
  assert_eq!(empty.value(), Some(&b""[..]));
  assert_eq!(empty.trailer(), Until(8));
  put(&list, b"k", 0, 9, None, Existing::Replace);
  let removed = list.get(&probe, 0).unwrap();
  assert_eq!(removed.value(), None);
  assert_ne!(removed.value.offset(), 0);
  assert_eq!(removed.trailer(), Until(9));
  assert!(list.get_visible(&probe, 0).is_none());
  let revived = put(&list, b"k", 0, 12, Some(b"new"), Existing::Keep);
  assert!(matches!(revived, Put::Replaced(entry) if entry.value == removed.value));
  assert_eq!(list.arena().discarded() - before, 8 + 3 + 8 + 8);
  assert_eq!((saved.trailer(), saved.value()), (Until(3), old));
  assert_eq!(removed.trailer(), Until(9));
  let new = list.get_visible(&probe, 0).unwrap();
  assert_eq!((new.trailer(), new.value()), (Until(12), Some(&b"new"[..])));
}

#[test]
fn a_losing_insert_keeps_the_whole_payload() {
  for removing in [true, false] {
    let list: List<_, Local, false, Until> = List::new_in(arena::<Local>(4096), Ascend).unwrap();
    let other = list.clone();
    at(Moment::Placed, move || {
      put(&other, b"k", 0, 3, Some(b"first"), Existing::Replace);
    });
    let value = if removing {
      None
    } else {
      Some(&[0x5a; 128][..])
    };
    let existing = if removing {
      Existing::Replace
    } else {
      Existing::Keep
    };
    let result = put(&list, b"k", 0, 8, value, existing);
    assert!(matches!(result, Put::Replaced(entry) if entry.trailer() == Until(3)));
    let entry = list.get(&Key::new(b"k", list.order()), 0).unwrap();
    assert_eq!((entry.trailer(), entry.value()), (Until(8), value));
    assert_eq!(list.len(), 1);
  }
}

#[test]
fn a_conditional_insert_rechecks_the_winning_word() {
  for (until, value) in [(9, Some(&b"live"[..])), (1, Some(&b"old"[..])), (7, None)] {
    let list: List<_, Shared, false, Until> = List::new_in(arena::<Shared>(4096), Ascend).unwrap();
    put(&list, b"k", 0, 2, Some(b"expired"), Existing::Replace);
    let other = list.clone();
    at(Moment::Found, move || {
      put(&other, b"k", 0, until, value, Existing::Replace);
    });
    READS.set(0);
    let mine = Some(&b"mine"[..]);
    let result = put(&list, b"k", 0, 12, mine, Existing::Keep);
    assert_eq!(READS.get(), 1);
    let current = list.get(&Key::new(b"k", list.order()), 0).unwrap();
    let live = value.is_some() && until > 4;
    let old = match result {
      Put::Kept(entry) if live => entry,
      Put::Replaced(entry) if !live => entry,
      _ => panic!("wrong winner"),
    };
    assert_eq!((old.trailer(), old.value()), (Until(until), value));
    let wanted = if live {
      (Until(until), value)
    } else {
      (Until(12), mine)
    };
    assert_eq!((current.trailer(), current.value()), wanted);
  }
}

#[test]
fn a_bad_size_or_encoder_cannot_publish() {
  let list: List<_, Local, false, Until> = List::new_in(arena::<Local>(4096), Ascend).unwrap();
  put(&list, b"k", 0, 8, Some(b"kept"), Existing::Replace);
  let before = list.arena().remaining();
  for key in [&b"k"[..], b"new"] {
    for size in [u32::MAX as usize - Until::SIZE, usize::MAX] {
      let fill = |_: &mut [u8]| -> Result<usize, ()> { panic!("oversize value was written") };
      let payload = (Until(9), Some(Fill { size, fill }));
      // SAFETY: The reservation comes from this list's arena.
      let result = unsafe {
        list.insert_with_trailer(&mut list.arena(), 1, 0, key, payload, Existing::Replace)
      };
      assert!(matches!(
        result,
        Err(Among::Right(Error::ValueTooLarge { .. }))
      ));
      assert_eq!(list.arena().remaining(), before);
      list.check().unwrap();
    }
    let encode = || {
      put(&list, key, 0, u64::MAX, Some(b"new"), Existing::Replace);
    };
    assert!(catch_unwind(AssertUnwindSafe(encode)).is_err());
    assert_eq!(list.arena().remaining(), before);
    assert_eq!(list.len(), 1);
    list.check().unwrap();
  }
  let entry = list.get_visible(&Key::new(b"k", list.order()), 0).unwrap();
  assert_eq!(
    (entry.trailer(), entry.value()),
    (Until(8), Some(&b"kept"[..]))
  );
}

#[test]
fn a_removal_needs_only_its_trailer() {
  let list: List<_, Shared, false, Until> = List::new_in(arena::<Shared>(4096), Ascend).unwrap();
  put(&list, b"k", 0, 8, Some(b"old"), Existing::Replace);
  let arena = list.arena();
  let remaining = arena.remaining() as u32;
  arena.alloc_uninit(remaining - 7).unwrap().commit();
  let payload = (Until(9), None::<&[u8]>);
  // SAFETY: The reservation comes from this list's arena.
  let result = unsafe {
    list.insert_with_trailer(
      &mut list.arena(),
      1,
      0,
      &b"k"[..],
      payload,
      Existing::Replace,
    )
  };
  assert!(matches!(result, Err(Among::Right(Error::Arena(_)))));
  let kept = list.get_visible(&Key::new(b"k", list.order()), 0).unwrap();
  assert_eq!(
    (kept.trailer(), kept.value()),
    (Until(8), Some(&b"old"[..]))
  );
  list.check().unwrap();

  let plain: List<_, Shared, false> = super::list(4096, Ascend);
  let arena = plain.arena();
  let key = &b"k"[..];
  // SAFETY: Both inserts use this list's arena.
  unsafe { plain.insert(&mut plain.arena(), 1, 0, key, Some(key), Existing::Replace) }.unwrap();
  arena
    .alloc_uninit(arena.remaining() as u32)
    .unwrap()
    .commit();
  assert_eq!(arena.remaining(), 0);
  // SAFETY: The key was inserted into this arena above.
  let result = unsafe {
    plain.insert(
      &mut plain.arena(),
      1,
      0,
      key,
      None::<&[u8]>,
      Existing::Replace,
    )
  };
  assert!(matches!(result, Ok(Put::Replaced(_))));
  let removed = plain.get(&Key::new(key, plain.order()), 0).unwrap();
  assert_eq!(removed.value, Value::REMOVED);
  plain.check().unwrap();
}

#[test]
fn check_rejects_short_or_misplaced_trailers() {
  let list: List<_, Local, false, Until> = List::new_in(arena::<Local>(4096), Ascend).unwrap();
  put(&list, b"k", 0, 8, Some(b"v"), Existing::Replace);
  let entry = list.get(&Key::new(b"k", list.order()), 0).unwrap();
  let short = list.arena().allocated() as u32 - 7;
  for word in [
    Value::new(entry.value.offset(), 7),
    Value::new(short, 8),
    Value::removed(short),
    Value::removed(u32::MAX),
    Value::REMOVED,
  ] {
    // SAFETY: This is the only handle. Only the bounds check sees the damaged word.
    let slot = unsafe { list.value(entry.node) };
    slot.store(word.0, Relaxed);
    assert_eq!(list.check(), Err(Damage::Bytes { node: entry.node.0 }));
    slot.store(entry.value.0, Relaxed);
    list.check().unwrap();
  }
}
