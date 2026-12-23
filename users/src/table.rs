//! A table: entries in blocks that are read from a disk one by one, and an index in memory.

use std::{cell::RefCell, collections::HashMap, rc::Rc};

use keyway::{Checksum, Entry, Key, Order, Stop, Trailer};

/// Where a block stands: what a cursor over a table asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BlockId {
  /// The number of the table.
  pub table: u32,
  /// Where the block begins in the file of the table.
  pub offset: u32,
  /// How many bytes it has.
  pub len: u32,
}

/// The block is not what was written there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Damaged(pub BlockId);

/// The blocks that were read. A cursor looks here, and whoever reads puts them here.
pub type Cache = RefCell<HashMap<BlockId, Rc<Block>>>;

/// A block that was read and checked.
///
/// ```text
/// [entry] ... [where each entry begins: 4 each] [number of entries: 4] [checksum]
/// entry: [length of the key: 4] [trailer: 8] [key] [value]
/// ```
#[derive(Debug)]
pub struct Block {
  entries: Vec<u8>,
  offsets: Vec<u32>,
}

impl Block {
  /// Reads a block, `None` if it is damaged.
  pub fn open<C: Checksum>(bytes: &[u8], checksum: &C) -> Option<Self> {
    let body = bytes.len().checked_sub(size_of::<C::Sum>())?;
    let (body, sum) = bytes.split_at_checked(body)?;
    if !checksum.is_sum(sum, &[body]) {
      return None;
    }
    let (body, count) = body.split_last_chunk()?;
    let offsets = (u32::from_le_bytes(*count) as usize).checked_mul(4)?;
    let (entries, offsets) = body.split_at_checked(body.len().checked_sub(offsets)?)?;
    let (offsets, _) = offsets.as_chunks::<4>();
    Some(Self {
      entries: entries.to_vec(),
      offsets: offsets
        .iter()
        .map(|offset| u32::from_le_bytes(*offset))
        .collect(),
    })
  }

  fn len(&self) -> usize {
    self.offsets.len()
  }

  fn entry(&self, i: usize) -> Option<Entry<'_>> {
    let from = *self.offsets.get(i)? as usize;
    let to = self
      .offsets
      .get(i + 1)
      .map_or(self.entries.len(), |to| *to as usize);
    let (key_len, rest) = self.entries.get(from..to)?.split_first_chunk()?;
    let (trailer, rest) = rest.split_first_chunk()?;
    let (key, value) = rest.split_at_checked(u32::from_le_bytes(*key_len) as usize)?;
    let key = Key::new(key, Trailer::from_bits(u64::from_le_bytes(*trailer)));
    Some(Entry::new(key, value))
  }

  /// Returns the number of entries that stand before `key`.
  fn place<O: Order>(&self, key: Key<'_>, order: &O) -> usize {
    let (mut low, mut high) = (0, self.len());
    while low < high {
      let middle = low.midpoint(high);
      match self.entry(middle) {
        Some(entry) if entry.key().compare(&key, order).is_lt() => low = middle + 1,
        _ => high = middle,
      }
    }
    low
  }
}

/// An entry does not stand behind the one before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfOrder;

/// Writes a table.
#[derive(Debug)]
pub struct Builder<O, C> {
  table: Table<O>,
  checksum: C,
  file: Vec<u8>,
  block: Vec<u8>,
  offsets: Vec<u32>,
  last: Option<(Vec<u8>, Trailer)>,
}

/// How long a block gets before the next one begins.
const BLOCK: usize = 128;

impl<O: Order, C: Checksum> Builder<O, C> {
  /// Begins a table with this number.
  pub const fn new(number: u32, order: O, checksum: C) -> Self {
    Self {
      table: Table {
        number,
        order,
        index: Vec::new(),
      },
      checksum,
      file: Vec::new(),
      block: Vec::new(),
      offsets: Vec::new(),
      last: None,
    }
  }

  /// Writes the next entry.
  ///
  /// It asks whether the entry stands behind the last one. So an order that contradicts itself ends
  /// here, and not in a table in which nothing is found.
  pub fn add(&mut self, entry: Entry<'_>) -> Result<(), OutOfOrder> {
    let key = entry.key();
    let last = self
      .last
      .as_ref()
      .map(|(bytes, trailer)| Key::new(bytes, *trailer));
    if last.is_some_and(|last| last.compare(&key, &self.table.order).is_ge()) {
      return Err(OutOfOrder);
    }
    if self.offsets.is_empty() {
      let first = last.map_or(key, |last| separator(last, key, &self.table.order));
      let row = IndexRow {
        key: first.bytes().to_vec(),
        trailer: first.trailer(),
        block: BlockId {
          table: self.table.number,
          offset: self.file.len() as u32,
          len: 0,
        },
      };
      self.table.index.push(row);
    }
    self.offsets.push(self.block.len() as u32);
    self.block.extend((key.bytes().len() as u32).to_le_bytes());
    self.block.extend(key.trailer().to_bits().to_le_bytes());
    self.block.extend(key.bytes());
    self.block.extend(entry.bytes());
    self.last = Some((key.bytes().to_vec(), key.trailer()));
    if self.block.len() >= BLOCK {
      self.finish_block();
    }
    Ok(())
  }

  fn finish_block(&mut self) {
    let Some(row) = self
      .table
      .index
      .last_mut()
      .filter(|_| !self.offsets.is_empty())
    else {
      return;
    };
    let count = self.offsets.len() as u32;
    self
      .block
      .extend(self.offsets.drain(..).flat_map(u32::to_le_bytes));
    self.block.extend(count.to_le_bytes());
    let sum = self.checksum.sum(&[&self.block]);
    self.block.extend(sum.as_ref());
    row.block.len = self.block.len() as u32;
    self.file.append(&mut self.block);
  }

  /// Returns the table and its file.
  pub fn finish(mut self) -> (Table<O>, Vec<u8>) {
    self.finish_block();
    (self.table, self.file)
  }
}

/// A short key that parts `a` from `b`: what the index has for the block that begins with `b`.
fn separator<'k, O: Order>(a: Key<'k>, b: Key<'k>, order: &O) -> Key<'k> {
  if a.bytes() == b.bytes() {
    return b;
  }
  // In front of all versions of its key, so it does not stand behind `b`.
  let short = Key::new(order.separator(a.bytes(), b.bytes()), Trailer::NEWEST);
  // A wrong one would hide entries, and two comparisons for a block cost nothing.
  if a.compare(&short, order).is_lt() && short.compare(&b, order).is_le() {
    short
  } else {
    b
  }
}

#[derive(Debug)]
struct IndexRow {
  key: Vec<u8>,
  trailer: Trailer,
  block: BlockId,
}

/// The index of a table. Its blocks are in a file, or in the [`Cache`].
#[derive(Debug)]
pub struct Table<O> {
  number: u32,
  order: O,
  /// For each block a key: everything before the block stands before it, and nothing in the block or
  /// behind it does.
  index: Vec<IndexRow>,
}

impl<O: Order> Table<O> {
  /// Returns a cursor in front of the first entry.
  pub const fn cursor<'t>(&'t self, cache: &'t Cache) -> Cursor<'t, O> {
    Cursor {
      table: self,
      cache,
      place: Place::Front,
      kept: [None, None],
    }
  }

  /// Returns how many bytes the keys of the index have.
  pub fn index_size(&self) -> usize {
    self.index.iter().map(|row| row.key.len()).sum()
  }

  /// Returns the number of blocks that begin in front of `key`, or at `key` if `at` is set.
  fn blocks_before(&self, key: Key<'_>, at: bool) -> usize {
    self.index.partition_point(|row| {
      let side = Key::new(&row.key, row.trailer).compare(&key, &self.order);
      side.is_lt() || at && side.is_eq()
    })
  }
}

/// A cursor over a table. It reads nothing: if a block is not in the cache, it says so.
#[derive(Debug)]
pub struct Cursor<'t, O> {
  table: &'t Table<O>,
  cache: &'t Cache,
  place: Place,
  /// The blocks that it had last, with their numbers. No call needs more than two, so the same call
  /// again finds them here, whatever has become of the cache.
  kept: [Option<(usize, Rc<Block>)>; 2],
}

#[derive(Debug)]
enum Place {
  Front,
  On(Spot),
  Back,
}

/// An entry. The cursor keeps its block, so nobody can take it away.
#[derive(Debug)]
struct Spot {
  number: usize,
  block: Rc<Block>,
  entry: usize,
}

type Moved = Result<(), Stop<BlockId, Damaged>>;

impl<O: Order> Cursor<'_, O> {
  /// Returns a block, `None` if the table has not so many.
  fn block(&mut self, number: usize) -> Result<Option<Rc<Block>>, Stop<BlockId, Damaged>> {
    let Some(row) = self.table.index.get(number) else {
      return Ok(None);
    };
    let is_it = |kept: &Option<(usize, _)>| kept.as_ref().is_some_and(|(kept, _)| *kept == number);
    if is_it(&self.kept[1]) {
      self.kept.swap(0, 1);
    } else if !is_it(&self.kept[0]) {
      let block = self.cache.borrow().get(&row.block).cloned();
      let block = block.ok_or(Stop::Need(row.block))?;
      self.kept.swap(0, 1);
      self.kept[0] = Some((number, block));
    }
    Ok(self.kept[0].as_ref().map(|(_, block)| block.clone()))
  }

  /// Goes to an entry of a block, which `entry` chooses. Returns `false` if there is no such block or
  /// no such entry.
  ///
  /// The cursor has moved only if this returns `true`.
  fn go(
    &mut self,
    number: usize,
    entry: impl FnOnce(&Block) -> Option<usize>,
  ) -> Result<bool, Stop<BlockId, Damaged>> {
    let Some(block) = self.block(number)? else {
      return Ok(false);
    };
    let Some(entry) = entry(&block) else {
      return Ok(false);
    };
    self.place = Place::On(Spot {
      number,
      block,
      entry,
    });
    Ok(true)
  }
}

impl<O: Order> keyway::Cursor for Cursor<'_, O> {
  type Need = BlockId;
  type Error = Damaged;

  fn first(&mut self) -> Moved {
    self.place = Place::Front;
    if !self.go(0, |_| Some(0))? {
      self.place = Place::Back;
    }
    Ok(())
  }

  fn last(&mut self) -> Moved {
    self.place = Place::Front;
    self.go(self.table.index.len().wrapping_sub(1), |block| {
      block.len().checked_sub(1)
    })?;
    Ok(())
  }

  fn seek_ge(&mut self, key: Key<'_>) -> Moved {
    self.place = Place::Front;
    let table = self.table;
    // The last block that begins in front of the key. The entry is there or directly behind it.
    let number = table.blocks_before(key, true).saturating_sub(1);
    let entry = |block: &Block| {
      let place = block.place(key, &table.order);
      (place < block.len()).then_some(place)
    };
    if !self.go(number, entry)? && !self.go(number + 1, |_| Some(0))? {
      self.place = Place::Back;
    }
    Ok(())
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Moved {
    self.place = Place::Front;
    let table = self.table;
    let Some(number) = table.blocks_before(key, false).checked_sub(1) else {
      return Ok(());
    };
    let entry = |block: &Block| block.place(key, &table.order).checked_sub(1);
    if !self.go(number, entry)? && number > 0 {
      self.go(number - 1, |block| block.len().checked_sub(1))?;
    }
    Ok(())
  }

  fn next(&mut self) -> Moved {
    let number = match &mut self.place {
      Place::Front => return self.first(),
      Place::Back => return Ok(()),
      Place::On(spot) if spot.entry + 1 < spot.block.len() => {
        spot.entry += 1;
        return Ok(());
      }
      Place::On(spot) => spot.number,
    };
    if !self.go(number + 1, |_| Some(0))? {
      self.place = Place::Back;
    }
    Ok(())
  }

  fn prev(&mut self) -> Moved {
    let number = match &mut self.place {
      Place::Front => return Ok(()),
      Place::Back => self.table.index.len(),
      Place::On(spot) if spot.entry > 0 => {
        spot.entry -= 1;
        return Ok(());
      }
      Place::On(spot) => spot.number,
    };
    if number == 0 || !self.go(number - 1, |block| block.len().checked_sub(1))? {
      self.place = Place::Front;
    }
    Ok(())
  }

  fn entry(&self) -> Option<Entry<'_>> {
    match &self.place {
      Place::On(spot) => spot.block.entry(spot.entry),
      Place::Front | Place::Back => None,
    }
  }
}
