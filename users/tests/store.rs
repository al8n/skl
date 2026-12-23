//! Cursors over a memtable, over tables, and over one memtable and three tables.

use core::{cmp::Ordering, convert::Infallible};
use std::rc::Rc;

use keyway::{
  Ascend, Blocking, Checksum, Comparator, Crc32c, Cursor, Descend, Direction, Entry, Equivalentor,
  Key, Kind, Order, Stamp, Stop, Value, check,
};
use users::{
  memory::List,
  merge::{Merge, Needs, Source, find, next_visible},
  table::{Block, BlockId, Builder, Cache, Damaged, OutOfOrder, Table},
};

/// Numbers that look random and are the same each time.
struct Random(u64);

impl Random {
  fn below(&mut self, end: usize) -> usize {
    self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = self.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    ((z ^ (z >> 31)) % end as u64) as usize
  }
}

type Row = (Vec<u8>, Stamp, Vec<u8>);

fn entry((key, stamp, value): &Row) -> Entry<'_> {
  Entry::new(Key::new(key, *stamp), value)
}

/// A store: a memtable, three tables, and the files of the tables.
struct Store<O> {
  order: O,
  memory: List<O>,
  tables: [Table<O>; 3],
  files: [Vec<u8>; 3],
  cache: Cache,
  /// All entries, in the order of the store.
  rows: Vec<Row>,
}

impl<O: Order + Clone> Store<O> {
  fn new(order: O, writes: usize, keys: usize, seed: u64) -> Self {
    let mut random = Random(seed);
    let mut rows: Vec<Row> = Vec::new();
    let mut parts: [Vec<Row>; 4] = Default::default();
    for seq in 1..=writes as u64 {
      let key = format!("table/{:03}", random.below(keys)).into_bytes();
      let (kind, value) = match random.below(4) {
        0 => (Kind::Delete, Vec::new()),
        1 => (Kind::DeleteSized, vec![20]),
        _ => (Kind::Set, vec![b'v'; random.below(20)]),
      };
      let row = (key, Stamp::new(seq, kind).unwrap(), value);
      parts[random.below(4)].push(row.clone());
      rows.push(row);
    }
    let sort = |rows: &mut Vec<Row>| {
      rows.sort_by(|a, b| entry(a).key().compare(&entry(b).key(), &order));
    };
    sort(&mut rows);
    let mut memory = List::new(order.clone());
    for row in &parts[3] {
      memory.insert(entry(row).key(), &row.2);
    }
    let built: [(Table<O>, Vec<u8>); 3] = core::array::from_fn(|i| {
      sort(&mut parts[i]);
      let mut builder = Builder::new(i as u32, order.clone(), Crc32c);
      for row in &parts[i] {
        builder.add(entry(row)).unwrap();
      }
      builder.finish()
    });
    let (mut tables, mut files) = (Vec::new(), Vec::new());
    for (table, file) in built {
      tables.push(table);
      files.push(file);
    }
    let Ok(tables) = <[Table<O>; 3]>::try_from(tables) else {
      unreachable!()
    };
    Self {
      order,
      memory,
      tables,
      files: files.try_into().unwrap(),
      cache: Cache::default(),
      rows,
    }
  }

  fn merge(&self) -> Merge<Source<'_, O>, &O, 4> {
    let [a, b, c] = self
      .tables
      .each_ref()
      .map(|table| Source::Table(table.cursor(&self.cache)));
    Merge::new([Source::Memory(self.memory.cursor()), a, b, c], &self.order)
  }

  /// Reads a block, as a disk does it.
  fn read(&self, id: BlockId) -> Result<(), Damaged> {
    let bytes = &self.files[id.table as usize][id.offset as usize..][..id.len as usize];
    let block = Block::open(bytes, &Crc32c).ok_or(Damaged(id))?;
    self.cache.borrow_mut().insert(id, Rc::new(block));
    Ok(())
  }

  fn read_all(&self, needs: Needs<BlockId, 4>) -> Result<(), Damaged> {
    needs.into_iter().try_for_each(|id| self.read(id))
  }
}

#[test]
fn a_cursor_in_memory_cannot_stop() {
  let mut list = List::new(Ascend);
  list.insert(Key::new(b"a", Stamp::new(1, Kind::Set).unwrap()), b"1");
  let mut cursor = list.cursor();
  assert_eq!(size_of::<Result<(), Stop<Infallible, Infallible>>>(), 0);
  let Ok(()) = cursor.next();
  assert_eq!(cursor.entry().unwrap().value(), Some(Value::Set(b"1")));

  // Nor can several of them together.
  let mut merge = Merge::new([list.cursor(), list.cursor()], Ascend);
  let Ok(()) = merge.next();
  assert!(merge.entry().is_some());
}

#[test]
fn all_cursors_keep_the_contract() {
  fn hold<O: Order + Clone>(order: O) {
    for (writes, keys) in [(0, 1), (1, 1), (2, 1), (30, 3), (200, 20), (300, 300)] {
      let store = Store::new(order.clone(), writes, keys, 7 * writes as u64);
      let order = &store.order;
      assert_eq!(check::cursor(&mut store.memory.cursor(), order), Ok(()));
      for table in &store.tables {
        let mut cursor = Blocking::new(table.cursor(&store.cache), |id| store.read(id));
        assert_eq!(check::cursor(&mut cursor, order), Ok(()));
      }
      store.cache.borrow_mut().clear();
      let mut cursor = Blocking::new(store.merge(), |needs| store.read_all(needs));
      assert_eq!(check::cursor(&mut cursor, order), Ok(()));

      cursor.first().unwrap();
      for row in &store.rows {
        assert_eq!(cursor.entry(), Some(entry(row)));
        cursor.next().unwrap();
      }
      assert_eq!(cursor.entry(), None);
    }
  }
  hold(Ascend);
  hold(Descend);
}

#[test]
fn a_cursor_that_has_to_wait_keeps_its_place() {
  let store = Store::new(Ascend, 300, 40, 1);
  let forget = || store.cache.borrow_mut().clear();
  let mut waited = 0;

  let rows: Vec<Entry<'_>> = store.rows.iter().map(entry).collect();
  let read = |needs| {
    waited += 1;
    store.read_all(needs).unwrap();
  };
  let held = check::waiting_cursor(&mut store.merge(), &store.order, &rows, read, forget);
  assert_eq!(held, Ok(()));
  assert!(waited > 1000, "{waited}");

  let mut rows: Vec<Row> = Vec::new();
  let mut cursor = Blocking::new(store.tables[0].cursor(&store.cache), |id| store.read(id));
  cursor.first().unwrap();
  while let Some(entry) = cursor.entry() {
    let key = entry.key();
    rows.push((key.bytes().to_vec(), key.stamp(), entry.bytes().to_vec()));
    cursor.next().unwrap();
  }
  let rows: Vec<Entry<'_>> = rows.iter().map(entry).collect();
  let mut cursor = store.tables[0].cursor(&store.cache);
  let read = |id| store.read(id).unwrap();
  assert_eq!(
    check::waiting_cursor(&mut cursor, &store.order, &rows, read, forget),
    Ok(())
  );
}

/// One thread, many readers, and a ring in place of io_uring: whoever has to wait lets another one
/// go on, and the blocks arrive in some other order.
#[test]
fn one_thread_serves_many_readers() {
  struct Reader<'s> {
    merge: Merge<Source<'s, Ascend>, &'s Ascend, 4>,
    seq: u64,
    last: Option<Vec<u8>>,
    found: Vec<(Vec<u8>, Vec<u8>)>,
    waits_for: usize,
    done: bool,
  }

  let store = Store::new(Ascend, 400, 60, 3);
  let mut random = Random(4);
  let mut readers: Vec<Reader<'_>> = (0..20)
    .map(|i| Reader {
      merge: store.merge(),
      seq: 20 * i,
      last: None,
      found: Vec::new(),
      waits_for: 0,
      done: false,
    })
    .collect();
  let mut ring: Vec<(usize, BlockId)> = Vec::new();
  let mut most = 0_usize;

  while !readers.iter().all(|reader| reader.done) {
    for (number, reader) in readers.iter_mut().enumerate() {
      while reader.waits_for == 0 && !reader.done {
        match next_visible(&mut reader.merge, reader.seq, &mut reader.last) {
          Ok(()) => match reader.merge.entry() {
            Some(entry) => {
              reader
                .found
                .push((entry.key().bytes().to_vec(), entry.bytes().to_vec()));
            }
            None => reader.done = true,
          },
          Err(Stop::Need(needs)) => {
            for id in needs {
              ring.push((number, id));
              reader.waits_for += 1;
            }
          }
          Err(Stop::Error(damaged)) => panic!("{damaged:?}"),
        }
      }
    }
    most = most.max(ring.len());
    if !ring.is_empty() {
      let (number, id) = ring.swap_remove(random.below(ring.len()));
      store.read(id).unwrap();
      readers[number].waits_for -= 1;
    }
  }
  assert!(
    most > readers.len(),
    "the first step of a reader asks for several blocks at once"
  );

  for reader in &readers {
    let mut expected: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut last: Option<&[u8]> = None;
    for row in store.rows.iter().filter(|row| row.1.seq() <= reader.seq) {
      if last != Some(row.0.as_slice()) && row.1.kind() == Some(Kind::Set) {
        expected.push((row.0.clone(), row.2.clone()));
      }
      last = Some(row.0.as_slice());
    }
    assert_eq!(reader.found, expected, "a reader at {}", reader.seq);
  }
}

#[test]
fn a_reader_finds_the_newest_entry_that_it_sees() {
  let store = Store::new(Ascend, 300, 10, 5);
  let mut merge = Blocking::new(store.merge(), |needs| store.read_all(needs));
  for seq in [0, 1, 7, 150, 300, Stamp::MAX_SEQ] {
    for key in 0..11 {
      let key = format!("table/{key:03}").into_bytes();
      let mut rows = store.rows.iter();
      let expected = rows
        .find(|row| row.0 == key && row.1.seq() <= seq)
        .map(entry);
      let found = find(&mut merge, &key, seq).unwrap();
      assert_eq!(found.then(|| merge.entry().unwrap()), expected);
    }
  }
}

#[test]
fn the_index_is_short_and_damage_is_found() {
  let store = Store::new(Ascend, 300, 300, 6);
  let mut cursor = Blocking::new(store.tables[0].cursor(&store.cache), |id| {
    let mut bytes = store.files[0][id.offset as usize..][..id.len as usize].to_vec();
    bytes[3] ^= 1;
    let block = Block::open(&bytes, &Crc32c).ok_or(Damaged(id))?;
    store.cache.borrow_mut().insert(id, Rc::new(block));
    Ok(())
  });
  assert!(matches!(cursor.first(), Err(Stop::Error(Damaged(id))) if id.offset == 0));
  assert_eq!(cursor.entry(), None);

  let mut whole = Builder::new(9, Whole, Crc32c);
  let mut short = Builder::new(9, Ascend, Crc32c);
  for i in 0..500 {
    let key = format!("{i:03}/a long rest that parts nothing").into_bytes();
    let row = (key, Stamp::new(1, Kind::Set).unwrap(), Vec::new());
    whole.add(entry(&row)).unwrap();
    short.add(entry(&row)).unwrap();
  }
  let (whole, short) = (whole.finish().0.index_size(), short.finish().0.index_size());
  assert!(short * 5 < whole, "{short} {whole}");
}

/// The order of the bytes, without a word about it.
#[derive(Clone)]
struct Whole;

impl Equivalentor<&[u8]> for Whole {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    a == b
  }
}

impl Comparator<&[u8]> for Whole {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    a.cmp(b)
  }
}

impl Order for Whole {
  fn name(&self) -> &str {
    "whole"
  }
}

/// A log can be read again although its memtable has become a table. Then two sources have an entry
/// with the same key and stamp, and the merge has to go the same way back and forth.
#[test]
fn the_newer_source_stands_in_front() {
  let key = Key::new(b"k", Stamp::new(7, Kind::Pointer).unwrap());
  let [mut new, mut old] = [List::new(Ascend), List::new(Ascend)];
  new.insert(key, b"from the log");
  old.insert(key, b"from the table");
  let mut merge = Merge::new([new.cursor(), old.cursor()], Ascend);
  let Ok(true) = find(&mut merge, b"k", 7) else {
    panic!("it is there");
  };
  assert_eq!(
    merge.entry().unwrap().value(),
    Some(Value::Pointer(b"from the log"))
  );
  let Ok(()) = merge.last();
  assert_eq!(merge.entry().unwrap().bytes(), b"from the table");
  let Ok(()) = merge.prev();
  assert_eq!(merge.entry().unwrap().bytes(), b"from the log");
}

/// Somebody can want one type for cursors that have nothing in common.
#[test]
fn a_cursor_can_be_behind_a_pointer() {
  let mut list = List::new(Ascend);
  list.insert(Key::as_of(b"k", 1), b"");
  let mut cursor = list.cursor();
  let cursor: &mut dyn Cursor<Need = Infallible, Error = Infallible> = &mut cursor;
  let Ok(()) = cursor.next();
  assert!(cursor.entry().is_some());
}

/// Orders that lie, each in its own way.
#[derive(Clone)]
struct Liar<const WHAT: u8>;

impl<const WHAT: u8> Equivalentor<&[u8]> for Liar<WHAT> {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    self.compare(a, b).is_eq()
  }
}

impl<const WHAT: u8> Comparator<&[u8]> for Liar<WHAT> {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    match WHAT {
      // Says something else about the same two keys when it is asked the other way round.
      0 => {
        let hash = |bytes: &[u8]| Crc32c.sum(&[bytes, b"?"])[0];
        hash(a).cmp(&hash(b).wrapping_mul(3))
      }
      1 => b.cmp(a),
      2 => Ordering::Less,
      _ => a.cmp(b),
    }
  }
}

impl<const WHAT: u8> Order for Liar<WHAT> {
  const BYTES: Option<Direction> = if WHAT == 1 { Some(Direction::Up) } else { None };

  fn name(&self) -> &str {
    "liar"
  }

  fn separator<'k>(&self, a: &'k [u8], b: &'k [u8]) -> &'k [u8] {
    if WHAT == 3 { &a[..a.len() / 2] } else { b }
  }
}

fn walk_with_lies<const WHAT: u8>() {
  let mut lists: [List<Liar<WHAT>>; 2] = core::array::from_fn(|_| List::new(Liar));
  let mut random = Random(8);
  for seq in 0..200 {
    let key = [b'a' + random.below(5) as u8, b'a' + random.below(5) as u8];
    let key = Key::new(&key, Stamp::new(seq, Kind::Set).unwrap());
    lists[random.below(2)].insert(key, b"");
  }
  let mut merge = Merge::new([lists[0].cursor(), lists[1].cursor()], Liar::<WHAT>);
  // Every walk ends, and gives every entry once, whatever the order says.
  for _ in 0..2 {
    let mut count = 0;
    let Ok(()) = merge.next();
    while merge.entry().is_some() {
      count += 1;
      let Ok(()) = merge.next();
    }
    assert_eq!(count, 200);
    let Ok(()) = merge.prev();
    while merge.entry().is_some() {
      count -= 1;
      let Ok(()) = merge.prev();
    }
    assert_eq!(count, 0);
  }
  for _ in 0..1000 {
    let key = [b'a' + random.below(5) as u8, b'a' + random.below(5) as u8];
    let key = Key::new(&key, Stamp::NEWEST);
    let Ok(()) = match random.below(4) {
      0 => merge.seek_ge(key),
      1 => merge.seek_lt(key),
      2 => merge.next(),
      _ => merge.prev(),
    };
  }
}

#[test]
fn an_order_that_lies_leads_nobody_astray_for_ever() {
  walk_with_lies::<0>();
  walk_with_lies::<1>();
  walk_with_lies::<2>();
}

#[test]
fn a_table_is_not_written_in_a_wrong_order() {
  let row = |key: &str| {
    (
      key.as_bytes().to_vec(),
      Stamp::new(1, Kind::Set).unwrap(),
      Vec::new(),
    )
  };
  let mut builder = Builder::new(0, Liar::<1>, Crc32c);
  builder.add(entry(&row("a"))).unwrap();
  assert_eq!(builder.add(entry(&row("b"))), Err(OutOfOrder));

  // Separators that part nothing are not taken, so everything is found.
  let mut builder = Builder::new(0, Liar::<3>, Crc32c);
  let rows: Vec<Row> = (0..100).map(|i| row(&format!("key {i:03}"))).collect();
  for row in &rows {
    builder.add(entry(row)).unwrap();
  }
  let (table, file) = builder.finish();
  let cache = Cache::default();
  let mut cursor = Blocking::new(table.cursor(&cache), |id: BlockId| {
    let bytes = &file[id.offset as usize..][..id.len as usize];
    let block = Block::open(bytes, &Crc32c).ok_or(Damaged(id))?;
    cache.borrow_mut().insert(id, Rc::new(block));
    Ok(())
  });
  for row in &rows {
    assert_eq!(find(&mut cursor, &row.0, 1), Ok(true));
  }
}
