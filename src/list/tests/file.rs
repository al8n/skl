//! Lists that are taken again from the bytes of an arena, as another process finds them in a file.
//! The arenas here are on the heap, so that Miri sees all of this. What needs a real file stands with
//! the tests of the maps.

use core::{cell::RefCell, cmp::Ordering, mem::offset_of, sync::atomic::Ordering::Relaxed};
use std::{format, rc::Rc, string::String, vec, vec::Vec};

use rarena_allocator::segment::{AnySegment, SegmentOptions};

use crate::{
  error::{Error, Mismatch},
  list::{
    memory::{Header, Word, BLOCK, BLOCK_ALIGN},
    node::{Code, Link, Node},
    Ascend, Damage, Descend, Existing, Found, List, Local, Memory, Order, Policy, Shared, Trailer,
    MAX_HEIGHT,
  },
};

use super::{
  at, forget,
  model::{both_ways, Model, Operation, Random},
  search::{some_strange_keys, FirstByte, Plain},
  trailer::Until,
  Moment,
};

/// An arena in which every byte has a value from the beginning, so that all of them can be copied.
fn arena<M: Memory>(capacity: usize) -> M::Arena {
  SegmentOptions::new()
    .with_capacity(capacity as u32)
    .with_maximum_alignment(BLOCK_ALIGN)
    .with_zeroed(true)
    .alloc()
    .unwrap()
}

/// What the file of an arena has at this moment.
fn bytes(arena: &impl AnySegment) -> Vec<u8> {
  // SAFETY: The arena began with zeros, and no other thread writes to it.
  unsafe { arena.data() }.to_vec()
}

/// The arena of another process that finds these bytes in the file.
fn found<M: Memory>(bytes: &[u8]) -> M::Arena {
  const CAPACITY: usize = 1 << 18;
  let arena = arena::<M>(CAPACITY);
  if !bytes.is_empty() {
    let mut all = arena.alloc_uninit(bytes.len() as u32).unwrap();
    all.put_slice(bytes).unwrap();
    all.commit();
  }
  assert_eq!(arena.allocated(), arena.data_offset() + bytes.len());
  arena
}

fn open<O: Policy, M: Memory, const VERSIONS: bool>(
  arena: &M::Arena,
  order: O,
) -> (List<O, M, VERSIONS>, Found) {
  // SAFETY: Only the lists of one test are in an arena, and they have one type.
  unsafe { List::open_in(arena.clone(), order, 0, 0) }.unwrap()
}

/// The list as it lies there. Nothing is put right.
fn as_it_is<O: Policy, M: Memory, const VERSIONS: bool>(
  arena: &M::Arena,
  order: O,
) -> List<O, M, VERSIONS> {
  let start = arena.data_offset().next_multiple_of(BLOCK_ALIGN);
  List::over(arena.clone(), start as u32, order, 0)
}

/// Several processes, one after the other, use the same file, some of them in one thread only.
fn again<O, A, B, const VERSIONS: bool>(order: O, seed: u64)
where
  O: Order + Clone,
  A: Memory,
  B: Memory,
{
  let steps = if cfg!(miri) { 8 } else { 100 };
  let (random, keys) = (Random::new(seed), some_strange_keys());
  let mut model = Model::default();
  let mut file = Vec::new();

  fn process<O: Order, M: Memory, const VERSIONS: bool>(
    order: O,
    file: &mut Vec<u8>,
    model: &mut Model,
    mut operations: impl Iterator<Item = Operation>,
  ) {
    let arena = found::<M>(file);
    let (list, was) = open::<O, M, VERSIONS>(&arena, order);
    let expected = if file.is_empty() {
      Found::New
    } else {
      Found::Unflushed
    };
    assert_eq!(was, expected);
    model.check(&list);
    assert!(operations.all(|one| one.run(&list, &mut list.arena()) == model.run(&one)));
    model.check(&list);
    *file = bytes(&arena);
  }

  for _ in 0..4 {
    let operations = || (0..steps).map(|_| Operation::random(&random, &keys, VERSIONS));
    process::<O, A, VERSIONS>(order.clone(), &mut file, &mut model, operations());
    process::<O, B, VERSIONS>(order.clone(), &mut file, &mut model, operations());
  }
}

#[test]
fn a_list_is_taken_again() {
  again::<_, Shared, Local, false>(Ascend, 1);
  again::<_, Shared, Shared, true>(Ascend, 2);
  again::<_, Local, Shared, true>(Descend, 3);
  again::<_, Local, Local, true>(Plain, 4);
  again::<_, Shared, Local, false>(FirstByte, 5);
}

/// A process ends in the middle of a change. What lags behind then harms nobody who reads, and the
/// next one puts it right. Returns how often it has ended at each of the moments.
fn ends<O, M, const VERSIONS: bool>(order: O, seed: u64) -> [usize; 6]
where
  O: Order + Clone + 'static,
  M: Memory + 'static,
{
  let steps = if cfg!(miri) { 60 } else { 600 };
  let moments = [
    Moment::Found,
    Moment::Placed,
    Moment::Linked,
    Moment::Below(1),
    Moment::Below(2),
    Moment::Changed,
  ];
  let mut came = [0; 6];
  // Few keys, so that many of them are there already.
  let (random, keys) = (Random::new(seed), &some_strange_keys()[..12]);
  let mut model = Model::default();
  let (list, _) = open::<O, M, VERSIONS>(&arena::<M>(1 << 18), order.clone());
  for _ in 0..steps {
    let (which, operation) = (
      random.below(moments.len()),
      Operation::random(&random, keys, VERSIONS),
    );
    let file = Rc::new(RefCell::new(None));
    let (to, from) = (file.clone(), list.arena().clone());
    at(moments[which], move || {
      *to.borrow_mut() = Some(bytes(&from))
    });
    let before = model.clone();
    let answer = operation.run(&list, &mut list.arena());
    // It does not come to every moment.
    forget();
    assert_eq!(answer, model.run(&operation));
    let Some(file) = file.take() else { continue };
    came[which] += 1;

    // One who only reads.
    let arena = found::<M>(&file);
    let left = as_it_is::<O, M, VERSIONS>(&arena, order.clone());
    assert!(left.inspect(|_| true, |_| true).is_ok());
    // One who writes. The change has happened, or it has not.
    let (next, was) = open::<O, M, VERSIONS>(&arena, order.clone());
    assert_eq!(was, Found::Unflushed);
    let mut expected = if which < 2 { before } else { model.clone() };
    expected.check(&next);
    let more = Operation::random(&random, keys, VERSIONS);
    assert_eq!(more.run(&next, &mut next.arena()), expected.run(&more));
    expected.check(&next);
  }
  came
}

#[test]
fn a_process_can_end_in_the_middle_of_a_change() {
  let counts = [
    ends::<_, Shared, false>(Ascend, 1),
    ends::<_, Shared, true>(Descend, 2),
    ends::<_, Local, true>(Plain, 3),
  ];
  for which in 0..6 {
    let came: usize = counts.iter().map(|count| count[which]).sum();
    assert!(came > 0 || cfg!(miri), "{counts:?}");
  }
}

/// The height is raised last. If a process ends before that, a search begins below the highest links
/// of the new entry, and finds the same. Whoever opens the list for writing raises it.
#[test]
fn a_height_that_lags_behind_is_put_right() {
  let made = arena::<Shared>(4096);
  let (list, _) = open::<_, Shared, false>(&made, Ascend);
  let file = Rc::new(RefCell::new(Vec::new()));
  let to = file.clone();
  at(Moment::Below(3), move || *to.borrow_mut() = bytes(&made));
  let put = list.put(4, 0, &b"a"[..], ((), Some(&b"1"[..])), Existing::Keep);
  assert!(put.is_ok());
  forget();

  let arena = found::<Shared>(&file.take());
  let left = as_it_is::<_, Shared, false>(&arena, Ascend);
  assert_eq!((left.levels(), left.tallest()), (1, 3));
  assert_eq!(left.inspect(|_| true, |_| true), Ok(None));
  let (next, _) = open::<_, Shared, false>(&arena, Ascend);
  assert_eq!((next.levels(), next.tallest()), (3, 3));
}

/// A process ends while it makes a list. Some words of the block are written by then, and the rest
/// has zeros. The height is written last.
#[test]
fn a_list_that_was_not_finished_is_made_anew() {
  let made = arena::<Shared>(4096);
  let (_, was) = open::<_, Shared, true>(&made, Ascend);
  assert_eq!(was, Found::New);
  let whole = bytes(&made);
  let start = whole.len() - BLOCK;
  let random = Random::new(1);
  for round in 0..20 {
    let mut file = whole.clone();
    for word in file[start..].as_chunks_mut::<8>().0 {
      if round == 0 || random.one_in(2) {
        word.fill(0);
      }
    }
    file[start + offset_of!(Header<Shared>, height)..][..4].fill(0);

    let arena = found::<Shared>(&file);
    let (list, was) = open::<_, Shared, true>(&arena, Ascend);
    assert_eq!(was, Found::New);
    assert_eq!(bytes(&arena), whole);
    Model::default().check(&list);
  }
}

/// An order with a name of its own.
#[derive(Debug)]
struct Named(String);

impl keyway::Equivalentor<&[u8]> for Named {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a == b
  }
}

impl keyway::Comparator<&[u8]> for Named {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }
}

impl Order for Named {
  fn name(&self) -> &str {
    &self.0
  }
}

fn refused<O: Policy, const VERSIONS: bool, T: Trailer>(
  arena: &<Shared as Memory>::Arena,
  order: O,
  magic_version: u16,
) -> Error {
  // SAFETY: It is not opened.
  let opened =
    unsafe { List::<O, Shared, VERSIONS, T>::open_in(arena.clone(), order, 0, magic_version) };
  opened.map(|(_, was)| was).unwrap_err()
}

#[test]
fn another_kind_of_list_is_refused() {
  fn make<O: Policy, const VERSIONS: bool, T: Trailer>(order: O) -> <Shared as Memory>::Arena {
    let arena = arena::<Shared>(4096);
    // SAFETY: The arena is empty.
    let made = unsafe { List::<O, Shared, VERSIONS, T>::open_in(arena.clone(), order, 0, 7) };
    assert!(matches!(made, Ok((_, Found::New))));
    arena
  }
  fn differs(error: Error) -> Mismatch {
    match error {
      Error::Mismatch(how) => how,
      other => panic!("{other}"),
    }
  }

  let plain = make::<_, false, ()>(Ascend);
  // The same one is taken, and so a refusal below is not for another reason.
  // SAFETY: It has made this list.
  let same = unsafe { List::<_, Shared, false>::open_in(plain.clone(), Ascend, 0, 7) };
  assert!(matches!(same, Ok((_, Found::Unflushed))));

  let found = differs(refused::<_, false, ()>(&plain, Ascend, 8));
  assert_eq!(found, Mismatch::MagicVersion(7));
  let found = differs(refused::<_, true, ()>(&plain, Ascend, 7));
  assert_eq!(found, Mismatch::Versions);
  let found = differs(refused::<_, false, Until>(&plain, Ascend, 7));
  assert_eq!(found, Mismatch::Trailer(0));
  let found = differs(refused::<_, false, ()>(&plain, Descend, 7));
  assert_eq!(found, Mismatch::Order(Some("bytes".into())));
  // It has the same name, but its links say nothing about the keys.
  let found = differs(refused::<_, false, ()>(&plain, Named("bytes".into()), 7));
  assert_eq!(found, Mismatch::Order(Some("bytes".into())));
  // Who knows the number knows what else can be different, so it comes first.
  let found = differs(refused::<_, true, Until>(&plain, Descend, 8));
  assert_eq!(found, Mismatch::MagicVersion(7));

  let versions = make::<_, true, Until>(Descend);
  let found = differs(refused::<_, false, Until>(&versions, Descend, 7));
  assert_eq!(found, Mismatch::Versions);
  let found = differs(refused::<_, true, ()>(&versions, Descend, 7));
  assert_eq!(found, Mismatch::Trailer(8));
  let found = differs(refused::<_, true, Until>(&versions, Ascend, 7));
  assert_eq!(
    found,
    Mismatch::Order(Some("bytes, the largest first".into()))
  );

  // The header has room for 80 bytes of a name. One that differs behind them is another one too. What
  // is shown of it ends before the letter that would be cut in two.
  let long = |end: &str| Named(format!("a{}{end}", "ä".repeat(40)));
  let one = make::<_, false, ()>(long("one"));
  let found = differs(refused::<_, false, ()>(&one, long("two"), 7));
  let shown = format!("a{}", "ä".repeat(39));
  assert_eq!(found, Mismatch::Order(Some(shown.into())));
}

#[test]
fn what_is_no_list_is_refused() {
  let made = arena::<Shared>(4096);
  drop(open::<_, Shared, false>(&made, Ascend));
  let whole = bytes(&made);
  let format = whole.len() - BLOCK + offset_of!(Header<Shared>, format);

  // Each byte of the magic and of the number of the format.
  for byte in 0..12 {
    let mut file = whole.clone();
    file[format + byte] ^= 1;
    let error = refused::<_, false, ()>(&found::<Shared>(&file), Ascend, 0);
    assert!(
      matches!(error, Error::Mismatch(Mismatch::Format)),
      "{error}"
    );
  }
  // Something shorter than a list, zeros that are no block, and noise.
  let others = [
    whole[..whole.len() - 1].to_vec(),
    vec![0; 2 * BLOCK],
    vec![0xa5; whole.len()],
    vec![1],
  ];
  for file in others {
    let error = refused::<_, false, ()>(&found::<Shared>(&file), Ascend, 0);
    assert!(
      matches!(error, Error::Mismatch(Mismatch::Format)),
      "{error}"
    );
  }

  let small = arena::<Shared>(500);
  let error = refused::<_, false, ()>(&small, Ascend, 0);
  assert!(matches!(error, Error::ArenaTooSmall), "{error}");
}

type Damaged<'a> = (&'a List<Ascend, Shared, false>, &'a [Node]);

/// Damages a list of 20 entries, and says why it is not opened.
fn refused_for(how: impl FnOnce(Damaged<'_>)) -> Damage {
  let arena = arena::<Shared>(1 << 14);
  let (list, _) = open::<_, Shared, false>(&arena, Ascend);
  for i in 0..20_u8 {
    let (height, payload) = (1 + usize::from(i) % 3, ((), Some(&b"value"[..])));
    let put = list.put(height, 0, &[i][..], payload, Existing::Keep);
    assert!(put.is_ok());
  }
  let (mut nodes, mut node) = (Vec::new(), list.head());
  loop {
    // SAFETY: The list leads to this node, and it is not the last one.
    node = unsafe { list.next(node, 0) }.to();
    if node == list.tail() {
      break;
    }
    nodes.push(node);
  }
  assert_eq!(nodes.len(), 20);

  how((&list, &nodes));
  match refused::<_, false, ()>(&arena, Ascend, 0) {
    Error::Damaged(damage) => damage,
    other => panic!("{other}"),
  }
}

/// Whoever opens a list for writing goes along its lowest level, and stops where no entry can be.
#[test]
fn a_damaged_list_is_refused() {
  const FLUSHED: u32 = 1;
  // SAFETY of the blocks here: The nodes are entries of the list, and each has the lowest level.

  // A link that leads out of the arena, and one that leads round and round.
  let found = refused_for(|(list, nodes)| unsafe {
    let wrong = Link::new(Node(u32::MAX - 7), Code(1));
    list.link(nodes[3], 0).store(wrong.0, Relaxed);
  });
  assert!(matches!(found, Damage::Node { level: 0, .. }), "{found:?}");
  let found = refused_for(|(list, nodes)| unsafe {
    let wrong = Link::new(nodes[2], Code(1));
    list.link(nodes[9], 0).store(wrong.0, Relaxed);
  });
  assert!(matches!(found, Damage::Order { level: 0, .. }), "{found:?}");

  // A search begins at the height, so a wrong one is found also where nothing is put right.
  for height in [0, MAX_HEIGHT as u32 + 1, u32::MAX] {
    let found = refused_for(|(list, _)| {
      list.header().height.store(height, Relaxed);
      list.header().mark.store(FLUSHED, Relaxed);
    });
    assert!(matches!(found, Damage::Header { .. }), "{found:?}");
  }
}

/// Each byte of a list is another one, and the list is opened for writing. That puts right what can
/// lag behind, and `inspect` finds what is damaged. If it finds nothing, the whole list can be read.
#[test]
fn every_changed_byte_is_found_or_does_no_harm() {
  let made = arena::<Shared>(4096);
  let (list, _) = open::<_, Shared, true>(&made, Ascend);
  for (i, key) in ["b", "", "abc", "bce", "a", "ab", "c", "bcd"]
    .iter()
    .enumerate()
  {
    let value = (i != 5).then(|| &b"a value"[i..]);
    let payload = ((), value);
    let (height, version) = (1 + i % 3, i as u64 % 2);
    let put = list.put(height, version, key.as_bytes(), payload, Existing::Keep);
    assert!(put.is_ok());
  }
  let (whole, before) = (bytes(&made), both_ways(&list));

  // How often the list was refused, was damaged, read as before, and had another entry.
  let mut came = [0; 4];
  for place in (0..whole.len()).step_by(if cfg!(miri) { 19 } else { 1 }) {
    for flip in [0x01, 0x80, 0xff] {
      let mut file = whole.clone();
      file[place] ^= flip;
      let arena = found::<Shared>(&file);
      // SAFETY: `inspect` comes before anything else, and then the list is only read.
      let opened = unsafe { List::<_, Shared, true>::open_in(arena, Ascend, 0, 0) };
      let Ok((list, _)) = opened else {
        came[0] += 1;
        continue;
      };
      if list.inspect(|_| true, |_| true).is_err() {
        came[1] += 1;
        continue;
      }
      let after = both_ways(&list);
      assert_eq!(after.len(), before.len(), "byte {place}");
      // The byte was in the key of an entry, in its value, or in its version.
      let others = after.iter().zip(&before).filter(|(a, b)| a != b).count();
      assert!(others < 2, "byte {place}: {after:?}");
      came[2 + others] += 1;
    }
  }
  assert!(came.iter().all(|&count| count > 0), "{came:?}");
}

/// The user has two words, and a list does nothing with them.
#[test]
fn the_words_of_the_user_are_in_the_file() {
  let first = arena::<Shared>(4096);
  let (list, _) = open::<_, Shared, true>(&first, Ascend);
  assert_eq!([0, 1].map(|index| list.user_word(index)), [0, 0]);
  list.set_user_word(0, 1).unwrap();
  list.set_user_word(1, u64::MAX).unwrap();
  Model::default().check(&list);

  let second = found::<Local>(&bytes(&first));
  let (list, _) = open::<_, Local, true>(&second, Ascend);
  assert_eq!([0, 1].map(|index| list.user_word(index)), [1, u64::MAX]);
}

#[test]
#[should_panic(expected = "index out of bounds")]
fn there_is_no_third_word() {
  let (list, _) = open::<_, Shared, true>(&arena::<Shared>(4096), Ascend);
  list.user_word(2);
}

/// The mark of a flush goes away before the list changes. So a process can end at any time, and no
/// file has the mark and something that the flush has not seen.
#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
#[test]
fn every_change_takes_the_mark_away() {
  use crate::list::{Borrowed, Way};

  const FLUSHED: u32 = 1;
  type Flushed = List<Ascend, Shared, true>;
  type Change = (&'static str, Moment, fn(&Flushed));
  const KEEP: Existing = Existing::Keep;
  const REPLACE: Existing = Existing::Replace;
  fn put(list: &Flushed, key: &[u8], value: Option<&[u8]>, existing: Existing) {
    list.put(2, 1, key, ((), value), existing).unwrap();
  }

  let changes: [Change; 8] = [
    ("new", Moment::Linked, |list| {
      put(list, b"b", Some(b"1"), REPLACE)
    }),
    ("new, removed", Moment::Linked, |list| {
      put(list, b"b", None, KEEP)
    }),
    ("value", Moment::Changed, |list| {
      put(list, b"a", Some(b"2"), REPLACE)
    }),
    ("empty value", Moment::Changed, |list| {
      put(list, b"a", Some(b""), REPLACE)
    }),
    ("removal", Moment::Changed, |list| {
      put(list, b"a", None, REPLACE)
    }),
    ("value again", Moment::Changed, |list| {
      put(list, b"gone", Some(b"3"), KEEP)
    }),
    ("writer", Moment::Linked, |list| {
      let mut writer = Borrowed::new(list);
      let payload = ((), Some(&b"4"[..]));
      writer.way().put(1, 1, &b"c"[..], payload, REPLACE).unwrap();
    }),
    ("writer, value", Moment::Changed, |list| {
      let mut writer = Borrowed::new(list);
      let payload = ((), Some(&b"5"[..]));
      writer.way().put(1, 1, &b"a"[..], payload, REPLACE).unwrap();
    }),
  ];
  let flushed = || {
    let (list, _) = open::<_, Shared, true>(&arena::<Shared>(1 << 14), Ascend);
    put(&list, b"a", Some(b"0"), REPLACE);
    put(&list, b"gone", None, REPLACE);
    list.header().mark.store(FLUSHED, Relaxed);
    assert!(list.is_flushed());
    list
  };
  for (name, moment, change) in changes {
    let list = flushed();
    let marked = Rc::new(RefCell::new(None));
    let (to, same) = (marked.clone(), list.clone());
    at(moment, move || *to.borrow_mut() = Some(same.is_flushed()));
    change(&list);
    forget();
    assert_eq!(marked.take(), Some(false), "{name}");
    assert!(!list.is_flushed(), "{name}");
  }
  let list = flushed();
  list.set_user_word(1, 0).unwrap();
  assert!(!list.is_flushed());

  // These change nothing. An insert can take a mark away for nothing, if others are faster, but it
  // does not when it has found the entry.
  let list = flushed();
  put(&list, b"a", Some(b"6"), KEEP);
  put(&list, b"gone", None, REPLACE);
  assert!(list.is_flushed());
}
