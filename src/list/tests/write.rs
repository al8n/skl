//! Inserts and removals, alone and in the middle of each other.

use core::{cell::RefCell, cmp::Ordering, num::NonZeroU32};
use std::{
  boxed::Box,
  panic::{catch_unwind, AssertUnwindSafe},
  rc::Rc,
  vec::Vec,
};

use rarena_allocator::segment::{AnySegment, SubBump};

use crate::{
  error::Error,
  list::{
    node::key_at, Ascend, Descend, Entry, Existing, Fill, Key, List, Local, Memory, Order, Put,
    PutError, Shared, Space, MAX_HEIGHT, MAX_KEY,
  },
};

use super::{
  at, list,
  model::{left, Answer, Given, Model, Operation, Random},
  search::{some_strange_keys, FirstByte, Plain},
  Moment,
};

fn random_operations<O: Order, M: Memory, const VERSIONS: bool>(order: O, seed: u64) {
  let steps = if cfg!(miri) { 80 } else { 1_500 };
  let keys = some_strange_keys();
  let list: List<O, M, VERSIONS> = list(1 << 20, order);
  let mut chunk = list
    .arena()
    .sub_bump(NonZeroU32::new(4096).unwrap())
    .unwrap();
  let mut model = Model::default();
  let random = Random::new(seed);
  for step in 0..steps {
    let operation = Operation::random(&random, &keys, VERSIONS);
    let answer = if random.one_in(2) {
      operation.run(&list, &mut chunk)
    } else {
      operation.run(&list, &mut list.arena())
    };
    assert_eq!(answer, model.run(&operation), "step {step}: {operation:?}");
    if step % 10 == 0 {
      model.check(&list);
    }
  }
  model.check(&list);
}

#[test]
fn a_list_does_what_a_map_does() {
  random_operations::<_, Shared, false>(Ascend, 1);
  random_operations::<_, Shared, true>(Ascend, 2);
  random_operations::<_, Local, true>(Descend, 3);
  random_operations::<_, Shared, true>(Plain, 4);
  random_operations::<_, Local, false>(FirstByte, 5);
}

/// An operation, and one that comes in its middle, and so on.
struct Nested {
  operation: Operation,
  then: Option<(Moment, Box<Nested>)>,
}

impl Nested {
  fn random(random: &Random, keys: &[Vec<u8>], versions: bool) -> Self {
    let moments = [
      Moment::Placed,
      Moment::Placed,
      Moment::Linked,
      Moment::Below(1),
      Moment::Below(2),
    ];
    let moment = moments[random.below(moments.len())];
    Self {
      operation: Operation::random(random, keys, versions),
      then: (!random.one_in(4)).then(|| (moment, Box::new(Self::random(random, keys, versions)))),
    }
  }

  /// Runs the operation. Writes all that were run to `done`, in the order in which they took effect:
  /// what came before an entry was linked was before it, and what came later was behind it.
  fn run<O, M, const VERSIONS: bool>(self, list: &List<O, M, VERSIONS>, done: &Done)
  where
    O: Order + Clone + 'static,
    M: Memory + 'static,
  {
    let Self { operation, then } = self;
    let inner = Rc::new(RefCell::new(Vec::new()));
    let mut before = false;
    if let Some((moment, nested)) = then {
      let (list, inner) = (list.clone(), inner.clone());
      before = moment == Moment::Placed;
      at(moment, move || nested.run(&list, &inner));
    }
    let answer = operation.run(list, &mut list.arena());
    // It has not come to that moment if there was such an entry, or if it is not that high.
    super::forget();

    let mut inner = inner.take();
    let mut done = done.borrow_mut();
    if before {
      done.append(&mut inner);
    }
    done.push((operation, answer));
    done.append(&mut inner);
  }
}

type Done = Rc<RefCell<Vec<(Operation, Answer)>>>;

fn interleaved<O, M, const VERSIONS: bool>(order: O, seed: u64) -> usize
where
  O: Order + Clone + 'static,
  M: Memory + 'static,
{
  let rounds = if cfg!(miri) { 12 } else { 400 };
  // Few keys, so that they often meet. Some of them stand side by side.
  let keys: Vec<Vec<u8>> = [
    &b"a"[..],
    b"b",
    b"ba",
    b"bb",
    b"bb\0",
    b"bbbb",
    b"\xff\xff\xff\xff",
  ]
  .map(<[u8]>::to_vec)
  .to_vec();
  let random = Random::new(seed);
  let mut nested = 0;
  for _ in 0..rounds {
    let list: List<O, M, VERSIONS> = list(1 << 14, order.clone());
    let mut model = Model::default();
    for _ in 0..8 {
      let done = Done::default();
      Nested::random(&random, &keys, VERSIONS).run(&list, &done);
      nested += done.borrow().len() - 1;
      for (operation, answer) in done.take() {
        assert_eq!(answer, model.run(&operation), "{operation:?}");
      }
      model.check(&list);
    }
  }
  nested
}

/// One thread stops at a moment and another one goes on: every such case with one insert in the
/// middle of the other, and with a third one in the middle of that.
#[test]
fn inserts_in_the_middle_of_each_other_are_one_after_the_other() {
  let mut nested = 0;
  nested += interleaved::<_, Shared, false>(Ascend, 1);
  nested += interleaved::<_, Shared, true>(Ascend, 2);
  nested += interleaved::<_, Local, true>(Descend, 3);
  nested += interleaved::<_, Local, false>(Plain, 4);
  nested += interleaved::<_, Shared, true>(FirstByte, 5);
  assert!(nested > 0);
}

/// Inserts with the arena of the list.
fn put<'a, O: Order, M: Memory, const VERSIONS: bool>(
  list: &'a List<O, M, VERSIONS>,
  height: usize,
  key: &[u8],
  value: Option<&[u8]>,
  existing: Existing,
) -> Put<'a, O, M, VERSIONS> {
  list.put(height, 0, key, ((), value), existing).unwrap()
}

/// Another thread changes the value between the moment when it is read and the one when it is
/// replaced.
#[test]
fn a_value_that_changes_meanwhile_is_not_lost() {
  // What is there, what this insert does, what the other one does, and what comes of it.
  type Case = (
    Option<&'static [u8]>,
    (Option<&'static [u8]>, Existing),
    Option<&'static [u8]>,
    Answer,
    Option<&'static [u8]>,
  );
  let (old, mine, other) = (Some(&b"old"[..]), Some(&b"mine"[..]), Some(&b"other"[..]));
  let value = |bytes: Option<&[u8]>| bytes.map(<[u8]>::to_vec);
  let cases: [Case; 6] = [
    // A removed entry gets a value from the other one first. That one stays.
    (
      None,
      (mine, Existing::Keep),
      other,
      Answer::Kept(value(other)),
      other,
    ),
    // It takes the place of whatever is there.
    (
      old,
      (mine, Existing::Replace),
      other,
      Answer::Replaced(value(other)),
      mine,
    ),
    (
      old,
      (mine, Existing::Replace),
      None,
      Answer::Replaced(None),
      mine,
    ),
    (
      None,
      (mine, Existing::Replace),
      other,
      Answer::Replaced(value(other)),
      mine,
    ),
    // A removal is of the value that was read, and of no other.
    (
      old,
      (None, Existing::Replace),
      other,
      Answer::Kept(value(other)),
      other,
    ),
    (
      old,
      (None, Existing::Replace),
      None,
      Answer::Kept(None),
      None,
    ),
  ];
  for (there, (new, existing), others, answer, end) in cases {
    let list: List<_, Shared, false> = list(1 << 12, Ascend);
    put(&list, 1, b"k", there, Existing::Replace);
    let same = list.clone();
    at(Moment::Found, move || {
      put(&same, 1, b"k", others, Existing::Replace);
    });
    let done = match put(&list, 1, b"k", new, existing) {
      Put::New(_) => Answer::New,
      Put::Replaced(entry) => Answer::Replaced(value(entry.value())),
      Put::Kept(entry, _) => Answer::Kept(value(entry.value())),
    };
    super::forget();
    assert_eq!(done, answer, "{there:?} {new:?} {existing:?} {others:?}");
    let now = list.get(&Key::new(b"k", &Ascend), 0).unwrap().value();
    assert_eq!(now, end);
    list.check().unwrap();
  }
}

/// The place of an insert changes between the search and the link, in every way that it can.
#[test]
fn a_place_that_changes_is_found_again() {
  let around: [&'static [&'static [u8]]; 6] = [
    &[b"ma"],
    &[b"mz"],
    &[b"ma", b"mb"],
    &[b"mz", b"my"],
    &[b"ma", b"mz"],
    // Behind the key, and with a code as small as that of the end.
    &[b"\xff\xff\xff\xff", b"\xff\xff\xff\xfe"],
  ];
  for key in [&b"mm"[..], b"\xff\xff\xff"] {
    for others in around {
      for (height, other_height) in [(1, 1), (3, 1), (3, 3), (2, 5), (5, 2)] {
        let list: List<_, Shared, false> = list(1 << 13, Ascend);
        put(&list, 2, b"c", Some(b"1"), Existing::Replace);
        put(&list, 4, b"x", Some(b"2"), Existing::Replace);
        let same = list.clone();
        at(Moment::Placed, move || {
          for other in others {
            put(&same, other_height, other, Some(other), Existing::Replace);
          }
        });
        let done = put(&list, height, key, Some(b"3"), Existing::Replace);
        assert!(matches!(done, Put::New(_)));
        list.check().unwrap();
        assert_eq!(list.len(), 3 + others.len());
      }
    }
  }
}

fn has<O, M: Memory, const VERSIONS: bool>(entry: Entry<'_, O, M, VERSIONS>, value: &[u8]) -> bool {
  entry.value() == Some(value)
}

fn gives_back<M: Memory + 'static>() {
  const NOTHING: Option<&[u8]> = None;
  let list: List<_, M, false> = list(1 << 13, Ascend);
  put(&list, 3, b"there", Some(b"value"), Existing::Replace);
  put(&list, 1, b"gone", NOTHING, Existing::Replace);
  let mut chunk = list
    .arena()
    .sub_bump(NonZeroU32::new(1024).unwrap())
    .unwrap();
  // It has its chunk from here on.
  drop(Space::reserve(&mut chunk, 1, 1).unwrap());

  let free = (left(&list), chunk.remaining());
  let arena = &mut list.arena();
  // SAFETY of all blocks here: Both are of the arena of the list.
  unsafe {
    // The key is there, and that is known only after it was written.
    let (key, value) = (Given::Later(b"there"), Some(Given::Later(b"other")));
    let kept = list.insert(arena, 4, 0, key, value, Existing::Keep);
    assert!(matches!(kept, Ok(Put::Kept(entry, _)) if has(entry, b"value")));
    let kept = list.insert(&mut chunk, 4, 0, key, value, Existing::Keep);
    assert!(matches!(kept, Ok(Put::Kept(..))));
    let kept = list.insert(
      &mut chunk,
      4,
      0,
      Given::Later(b"gone"),
      NOTHING,
      Existing::Replace,
    );
    assert!(matches!(kept, Ok(Put::Kept(entry, _)) if entry.value().is_none()));
    assert_eq!((left(&list), chunk.remaining()), free);

    // The function that writes the key or the value fails, or it panics.
    let fails = |size| Fill {
      size,
      fill: |_: &mut [u8]| Err::<usize, _>("no bytes"),
    };
    let failed = list.insert(arena, 2, 0, fails(9), NOTHING, Existing::Replace);
    assert!(matches!(failed, Err(PutError::Key("no bytes"))));
    for key in [&b"new"[..], b"there"] {
      let failed = list.insert(&mut chunk, 2, 0, key, Some(fails(9)), Existing::Replace);
      assert!(matches!(failed, Err(PutError::Value("no bytes"))));
      let panics = Fill {
        size: 9,
        fill: |_: &mut [u8]| -> Result<usize, ()> { panic!("on purpose") },
      };
      let insert = || {
        list
          .insert(arena, 2, 0, key, Some(panics), Existing::Replace)
          .is_ok()
      };
      assert!(catch_unwind(AssertUnwindSafe(insert)).is_err());
    }
    let lies = Fill {
      size: 3,
      fill: |_: &mut [u8]| Ok::<_, ()>(4),
    };
    let insert = || {
      list
        .insert(arena, 2, 0, lies, NOTHING, Existing::Replace)
        .is_ok()
    };
    assert!(catch_unwind(AssertUnwindSafe(insert)).is_err());

    // Too large, for a key, a value and an arena.
    let failed = list.insert(arena, 2, 0, fails(MAX_KEY + 1), NOTHING, Existing::Replace);
    assert!(matches!(
      failed,
      Err(PutError::List(Error::KeyTooLarge { .. }))
    ));
    if usize::BITS > 32 {
      let failed = list.insert(
        arena,
        2,
        0,
        &b"k"[..],
        Some(fails(u32::MAX as usize)),
        Existing::Keep,
      );
      assert!(matches!(
        failed,
        Err(PutError::List(Error::ValueTooLarge { .. }))
      ));
      let most = u32::MAX as usize - 1;
      let failed = list.insert(arena, 2, 0, &b"k"[..], Some(fails(most)), Existing::Keep);
      assert!(matches!(
        failed,
        Err(PutError::List(Error::EntryTooLarge { .. }))
      ));
    }
    let failed = list.insert(arena, 2, 0, &b"k"[..], Some(fails(1 << 20)), Existing::Keep);
    assert!(matches!(failed, Err(PutError::List(Error::Full { .. }))));
    let failed = list.insert(
      arena,
      2,
      0,
      &b"there"[..],
      Some(fails(1 << 20)),
      Existing::Replace,
    );
    assert!(matches!(failed, Err(PutError::List(Error::Full { .. }))));
  }
  assert_eq!((left(&list), chunk.remaining()), free);
  assert_eq!(list.len(), 2);
  list.check().unwrap();

  // What was reserved and not used goes back as well.
  let base = list.base.addr().get();
  let padding = |chunk: &SubBump<'_, M::Arena>| {
    let next = base + chunk.stats().cursor() as usize;
    next.next_multiple_of(8) - next
  };
  let (before, unused) = (chunk.remaining() as usize, padding(&chunk));
  // SAFETY: As above.
  let new = unsafe {
    let (key, value) = (Given::Later(b"12345"), Some(Given::Later(b"67")));
    list.insert(&mut chunk, 1, 0, key, value, Existing::Keep)
  };
  assert!(matches!(new, Ok(Put::New(entry)) if has(entry, b"67")));
  let taken = before - chunk.remaining() as usize;
  assert_eq!(taken, unused + key_at(false) + 5 + 2);

  // Another thread is first with the same key, so only the value is kept.
  let same = list.clone();
  at(Moment::Placed, move || {
    put(&same, 1, b"twice", Some(b"first"), Existing::Replace);
  });
  let (before, unused) = (chunk.remaining() as usize, padding(&chunk));
  // SAFETY: As above.
  let second = unsafe {
    let value = Some(&b"the second"[..]);
    list.insert(&mut chunk, 5, 0, &b"twice"[..], value, Existing::Replace)
  };
  assert!(matches!(second, Ok(Put::Replaced(entry)) if has(entry, b"first")));
  assert_eq!(before - chunk.remaining() as usize, unused + 10);
  let probe = Key::new(b"twice", &Ascend);
  assert!(list
    .get(&probe, 0)
    .is_some_and(|entry| has(entry, b"the second")));
  list.check().unwrap();
}

#[test]
fn what_an_insert_does_not_need_goes_back() {
  gives_back::<Shared>();
  gives_back::<Local>();
}

#[test]
fn heights_halve() {
  let mut counts = [0_usize; MAX_HEIGHT + 1];
  let all = if cfg!(miri) { 512 } else { 1 << 14 };
  let list: List<_, Local, false> = list((all * 96 + 4096) as u32, Ascend);
  for i in (0..all as u64).rev() {
    let key = i.to_be_bytes();
    let height = list.height();
    counts[height] += 1;
    let put = list.put(height, 0, &key[..], ((), Some(&key[..])), Existing::Replace);
    assert!(put.is_ok());
  }
  assert_eq!(counts[0], 0);
  for height in 1..5 {
    let wanted = all >> height;
    assert!(counts[height].abs_diff(wanted) < wanted / 4, "{counts:?}");
  }
  list.check().unwrap();
}

#[test]
fn a_full_arena_keeps_what_it_has() {
  let list: List<_, Shared, false> = list(2_000, Ascend);
  let mut model = Model::default();
  let random = Random::new(9);
  let keys: Vec<Vec<u8>> = (0..99_u8).map(|i| [i; 9].to_vec()).collect();
  let mut full = 0;
  while full < 20 {
    let operation = Operation::random(&random, &keys, false);
    let (key, value) = (operation.key.as_slice(), operation.value.as_deref());
    let (height, existing) = (operation.height, operation.existing);
    // SAFETY: This is the arena of the list.
    match unsafe { list.insert(&mut list.arena(), height, 0, key, value, existing) } {
      Ok(_) => {
        model.run(&operation);
      }
      Err(PutError::List(Error::Full { .. })) => full += 1,
      Err(error) => panic!("{error:?}"),
    }
    model.check(&list);
  }
}

/// Orders bytes, until it has done so often enough.
#[derive(Debug, Clone)]
pub(super) struct Fuse(pub(super) Rc<core::cell::Cell<usize>>);

byte_order!(Fuse);

impl keyway::Comparator<&[u8]> for Fuse {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    let left = self.0.get();
    assert!(left > 0, "on purpose");
    self.0.set(left - 1);
    a.cmp(b)
  }
}

/// An order panics at every comparison that an insert makes, while another insert gets in its way on
/// every level that the list had. The new entry would be the tallest one.
#[test]
fn an_order_that_panics_leaves_a_list() {
  let fuse = Fuse(Rc::new(core::cell::Cell::new(usize::MAX)));
  let mut panics = 0;
  for comparisons in 0.. {
    fuse.0.set(usize::MAX);
    let list: List<_, Local, false> = list(1 << 13, fuse.clone());
    for i in 0..10_u8 {
      put(
        &list,
        1 + i as usize % 4,
        &[10 * i],
        Some(&[i]),
        Existing::Replace,
      );
    }
    let (same, burning) = (list.clone(), fuse.clone());
    at(Moment::Placed, move || {
      let left = burning.0.replace(usize::MAX);
      put(&same, 4, &[53], Some(b"between"), Existing::Replace);
      put(&same, 4, &[57], Some(b"between"), Existing::Replace);
      burning.0.set(left);
    });

    fuse.0.set(comparisons);
    let insert = || {
      put(&list, 6, &[55], Some(b"new"), Existing::Replace);
    };
    let done = catch_unwind(AssertUnwindSafe(insert)).is_ok();
    super::forget();
    fuse.0.set(usize::MAX);
    list.check().unwrap();
    if done {
      assert_eq!(list.len(), 13);
      break;
    }
    panics += 1;
    // The list still works.
    put(&list, MAX_HEIGHT, &[55], Some(b"again"), Existing::Replace);
    put(&list, 3, &[56], Some(b"too"), Existing::Replace);
    list.check().unwrap();
  }
  assert!(panics > 8, "{panics}");
}

/// An insert ends before it has linked its entry on all levels, and before it has raised the height.
/// The list is sound: a search begins lower, and finds everything.
#[test]
fn an_insert_that_ends_halfway_leaves_a_list() {
  for level in 1..4 {
    let list: List<_, Shared, true> = list(1 << 12, Ascend);
    for key in [b"a", b"c"] {
      put(&list, 1, key, Some(b"before"), Existing::Replace);
    }
    at(Moment::Below(level), || panic!("on purpose"));
    let insert = || {
      put(&list, 4, b"b", Some(b"new"), Existing::Replace);
    };
    assert!(catch_unwind(AssertUnwindSafe(insert)).is_err());

    assert_eq!(list.inspect(|_| true, |_| true), Ok(None));
    assert_eq!(list.levels(), 1);
    assert_eq!(list.len(), 3);
    for key in [b"a", b"b", b"c"] {
      assert!(list.get(&Key::new(key, &Ascend), 0).is_some());
    }
    put(&list, 2, b"bb", Some(b"again"), Existing::Replace);
    assert_eq!(list.inspect(|_| true, |_| true), Ok(None));
    put(&list, 5, b"bc", Some(b"the tallest"), Existing::Replace);
    list.check().unwrap();
  }
}

fn empty_value_over_concurrent_insert<M: Memory + 'static>() {
  let list: List<_, M, false> = list(1 << 13, Ascend);
  let mut chunk = list
    .arena()
    .sub_bump_owned(NonZeroU32::new(512).unwrap())
    .unwrap();
  drop(Space::reserve(&mut chunk, 1, 1).unwrap());

  // Misalign the arena tail so the next aligned reservation has padding in front.
  put(&list, 1, b"a", Some(b""), Existing::Replace);
  assert_ne!(
    (list.base.addr().get() + list.arena().allocated()) % 8,
    0,
    "expected misaligned arena tail"
  );

  let same = list.clone();
  at(Moment::Placed, move || {
    // SAFETY: `chunk` is a part of this list's arena.
    let res = unsafe {
      same.insert(
        &mut chunk,
        1,
        0,
        &b"k"[..],
        Some(&b"old"[..]),
        Existing::Replace,
      )
    };
    assert!(matches!(res, Ok(Put::New(_))));
  });
  let replaced = put(&list, 1, b"k", Some(b""), Existing::Replace);
  super::forget();
  assert!(matches!(replaced, Put::Replaced(entry) if has(entry, b"old")));
  let entry = list.get(&Key::new(b"k", &Ascend), 0).unwrap();
  assert_eq!(entry.value(), Some(&b""[..]));
  list.check().unwrap();
}

#[test]
fn an_empty_value_over_a_concurrent_insert_passes_check() {
  empty_value_over_concurrent_insert::<Shared>();
  empty_value_over_concurrent_insert::<Local>();
}

fn empty_value_behind_reclaimed_reservation<M: Memory>() {
  let list: List<_, M, false> = list(1 << 13, Ascend);
  put(&list, 1, b"k", Some(b"old"), Existing::Replace);

  let before = list.arena().allocated();
  let held = list.arena().alloc_uninit(64).unwrap();
  assert!(list.arena().allocated() >= before + 64);

  // Reserve a byte behind `held` and write zero bytes into it so `replace` receives a non-zero
  // reservation offset with an empty payload, then reclaim both reservations.
  let replaced = list
    .put(
      1,
      0,
      &b"k"[..],
      (
        (),
        Some(Fill {
          size: 1,
          fill: |_: &mut [u8]| Ok::<usize, ()>(0),
        }),
      ),
      Existing::Replace,
    )
    .unwrap();
  assert!(matches!(replaced, Put::Replaced(entry) if has(entry, b"old")));

  drop(held);
  assert_eq!(list.arena().allocated(), before);
  let entry = list.get(&Key::new(b"k", &Ascend), 0).unwrap();
  assert_eq!(entry.value(), Some(&b""[..]));
  list.check().unwrap();
}

#[test]
fn an_empty_value_with_a_reclaimed_reservation_passes_check() {
  empty_value_behind_reclaimed_reservation::<Shared>();
  empty_value_behind_reclaimed_reservation::<Local>();
}

fn version_bounds_cover_linked_entry<M: Memory + 'static>() {
  let list: List<_, M, true> = list(1 << 13, Ascend);
  for (key, version) in [(&b"b"[..], 5_u64), (&b"a"[..], 2), (&b"c"[..], 9)] {
    let seen = Rc::new(core::cell::Cell::new(false));
    let (same, mark) = (list.clone(), seen.clone());
    at(Moment::Linked, move || {
      assert!(
        same.oldest() <= version && version <= same.newest(),
        "version {version} outside {}..={}",
        same.oldest(),
        same.newest()
      );
      mark.set(true);
    });
    // SAFETY: This is the arena of the list.
    let res = unsafe {
      list.insert(
        &mut list.arena(),
        1,
        version,
        key,
        Some(key),
        Existing::Replace,
      )
    };
    super::forget();
    assert!(matches!(res, Ok(Put::New(_))));
    assert!(seen.get());
    list.check().unwrap();
  }
}

#[test]
fn version_bounds_are_updated_before_linking() {
  version_bounds_cover_linked_entry::<Shared>();
  version_bounds_cover_linked_entry::<Local>();
}
