//! One cursor over several: a memtable and some tables look like one store.

use core::{array, convert::Infallible, iter};

use keyway::{Cursor, Entry, Key, Kind, Order, Stamp, Stop};

use crate::{
  memory,
  table::{self, BlockId, Damaged},
};

/// Something that a store is made of. The merge needs one type for all of them.
#[derive(Debug)]
pub enum Source<'s, O> {
  /// A memtable. It never waits.
  Memory(memory::Cursor<'s, O>),
  /// A table on a disk.
  Table(table::Cursor<'s, O>),
}

/// Lets a cursor in memory stand beside one that can stop. There is nothing to do, because it never
/// stops.
fn never<N, E>(stop: Stop<Infallible, Infallible>) -> Stop<N, E> {
  match stop.into_error() {}
}

type Moved = Result<(), Stop<BlockId, Damaged>>;

impl<O: Order> Cursor for Source<'_, O> {
  type Need = BlockId;
  type Error = Damaged;

  fn first(&mut self) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.first().map_err(never),
      Self::Table(cursor) => cursor.first(),
    }
  }

  fn last(&mut self) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.last().map_err(never),
      Self::Table(cursor) => cursor.last(),
    }
  }

  fn seek_ge(&mut self, key: Key<'_>) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.seek_ge(key).map_err(never),
      Self::Table(cursor) => cursor.seek_ge(key),
    }
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.seek_lt(key).map_err(never),
      Self::Table(cursor) => cursor.seek_lt(key),
    }
  }

  fn next(&mut self) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.next().map_err(never),
      Self::Table(cursor) => cursor.next(),
    }
  }

  fn prev(&mut self) -> Moved {
    match self {
      Self::Memory(cursor) => cursor.prev().map_err(never),
      Self::Table(cursor) => cursor.prev(),
    }
  }

  fn entry(&self) -> Option<Entry<'_>> {
    match self {
      Self::Memory(cursor) => cursor.entry(),
      Self::Table(cursor) => cursor.entry(),
    }
  }
}

/// What several sources need at the same time, so that it can be read at the same time.
///
/// There is always something. So for sources in memory this type has no values, as theirs has none.
#[derive(Clone, Copy, Debug)]
pub struct Needs<N, const SOURCES: usize> {
  /// What one of them needs.
  pub first: N,
  /// What the others need.
  pub others: [Option<N>; SOURCES],
}

impl<N, const SOURCES: usize> IntoIterator for Needs<N, SOURCES> {
  type Item = N;
  type IntoIter = iter::Chain<iter::Once<N>, iter::Flatten<array::IntoIter<Option<N>, SOURCES>>>;

  fn into_iter(self) -> Self::IntoIter {
    iter::once(self.first).chain(self.others.into_iter().flatten())
  }
}

/// The entries of all sources in one row. The sources stand from the newest to the oldest.
///
/// Two entries can have the same key and the same stamp: a value that was moved to another place
/// has its old number. Then that of the newer source stands in front, both ways.
///
/// It compares the entries of all sources for each step, which is right for a few. For many it
/// would keep them in a tree, and nothing else would change.
#[derive(Debug)]
pub struct Merge<C, O, const SOURCES: usize> {
  sources: [C; SOURCES],
  order: O,
  at: At,
  /// For each source on which side of the merge's entry it stands: on its first one behind it, or
  /// on its last one before it. Of the source that has the entry it says nothing.
  behind: [bool; SOURCES],
}

#[derive(Clone, Copy, Debug)]
enum At {
  Front,
  /// On the entry of this source.
  On(usize),
  Back,
}

type Stopped<C, const SOURCES: usize> =
  Stop<Needs<<C as Cursor>::Need, SOURCES>, <C as Cursor>::Error>;

impl<C: Cursor, O: Order, const SOURCES: usize> Merge<C, O, SOURCES> {
  /// Makes a cursor over all `sources`, in front of the first entry.
  pub const fn new(sources: [C; SOURCES], order: O) -> Self {
    Self {
      sources,
      order,
      at: At::Front,
      behind: [false; SOURCES],
    }
  }

  /// Moves each source as `step` says. `step` gets the number of the source, the source, and the
  /// side on which it stands, and changes both or neither.
  ///
  /// It goes on after a source that has to wait. So everything that is missing is asked for at once.
  fn each(
    &mut self,
    mut step: impl FnMut(usize, &mut C, &mut bool) -> Result<(), Stop<C::Need, C::Error>>,
  ) -> Result<(), Stopped<C, SOURCES>> {
    let mut needs: Option<Needs<C::Need, SOURCES>> = None;
    for (i, (source, behind)) in self.sources.iter_mut().zip(&mut self.behind).enumerate() {
      match step(i, source, behind) {
        Ok(()) => {}
        Err(Stop::Error(error)) => return Err(Stop::Error(error)),
        Err(Stop::Need(need)) => match &mut needs {
          Some(needs) => needs.others[i] = Some(need),
          None => {
            needs = Some(Needs {
              first: need,
              others: array::from_fn(|_| None),
            });
          }
        },
      }
    }
    match needs {
      Some(needs) => Err(Stop::Need(needs)),
      None => Ok(()),
    }
  }

  /// Sends all sources somewhere, and then stands on the first of their entries or on the last.
  fn send(
    &mut self,
    behind: bool,
    mut go: impl FnMut(&mut C) -> Result<(), Stop<C::Need, C::Error>>,
  ) -> Result<(), Stopped<C, SOURCES>> {
    // Until all of them are there the merge stands nowhere, and is as new.
    self.at = At::Front;
    self.each(|_, source, side| {
      go(source)?;
      *side = behind;
      Ok(())
    })?;
    self.choose(behind);
    Ok(())
  }

  /// Goes one entry on, or one back. `top` is the source that has the entry of the merge, if there is
  /// one.
  fn step(&mut self, top: Option<usize>, on: bool) -> Result<(), Stopped<C, SOURCES>> {
    let go = |source: &mut C| if on { source.next() } else { source.prev() };
    // After a turn the other sources stand on the wrong side. Each is one step away from the right
    // one. If some have to wait, the others know where they are when this is called again, and the
    // entry of the merge is still there.
    self.each(|i, source, behind| {
      if Some(i) != top && *behind != on {
        go(source)?;
        *behind = on;
      }
      Ok(())
    })?;
    self.each(|i, source, behind| {
      if Some(i) == top {
        go(source)?;
        *behind = on;
      }
      Ok(())
    })?;
    self.choose(on);
    Ok(())
  }

  /// Stands on the first of the entries on which the sources stand, or on the last.
  fn choose(&mut self, first: bool) {
    let mut best: Option<(usize, Key<'_>)> = None;
    for (i, source) in self.sources.iter().enumerate() {
      let Some(entry) = source.entry() else {
        continue;
      };
      let key = entry.key();
      // Of two that are the same, that of the newer source stands in front, both ways.
      if best.is_none_or(|(_, best)| key.compare(&best, &self.order).is_lt() == first) {
        best = Some((i, key));
      }
    }
    let at = match best {
      Some((i, _)) => At::On(i),
      None if first => At::Back,
      None => At::Front,
    };
    self.at = at;
  }
}

impl<C: Cursor, O: Order, const SOURCES: usize> Cursor for Merge<C, O, SOURCES> {
  type Need = Needs<C::Need, SOURCES>;
  type Error = C::Error;

  fn first(&mut self) -> Result<(), Stopped<C, SOURCES>> {
    self.send(true, C::first)
  }

  fn last(&mut self) -> Result<(), Stopped<C, SOURCES>> {
    self.send(false, C::last)
  }

  fn seek_ge(&mut self, key: Key<'_>) -> Result<(), Stopped<C, SOURCES>> {
    self.send(true, |source| source.seek_ge(key))
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Result<(), Stopped<C, SOURCES>> {
    self.send(false, |source| source.seek_lt(key))
  }

  fn next(&mut self) -> Result<(), Stopped<C, SOURCES>> {
    match self.at {
      At::Front => self.first(),
      At::On(top) => self.step(Some(top), true),
      At::Back => Ok(()),
    }
  }

  fn prev(&mut self) -> Result<(), Stopped<C, SOURCES>> {
    match self.at {
      At::Front => Ok(()),
      At::On(top) => self.step(Some(top), false),
      // All sources stand behind their last entries. `last` would forget that before it is there.
      At::Back => self.step(None, false),
    }
  }

  fn entry(&self) -> Option<Entry<'_>> {
    match self.at {
      At::On(top) => self.sources[top].entry(),
      At::Front | At::Back => None,
    }
  }
}

/// Goes to the next key that has a value for a reader at `seq`, and stands on its newest entry that
/// this reader sees. `last` has the key of the entry before, and is empty at the beginning.
///
/// It can be called again after a stop: all that it remembers is in the cursor and in `last`.
pub fn next_visible<C: Cursor>(
  cursor: &mut C,
  seq: u64,
  last: &mut Option<Vec<u8>>,
) -> Result<(), Stop<C::Need, C::Error>> {
  loop {
    cursor.next()?;
    let Some(entry) = cursor.entry() else {
      return Ok(());
    };
    let key = entry.key();
    let seen = last.as_ref().is_some_and(|last| last == key.bytes());
    if seen || key.stamp().seq() > seq {
      continue;
    }
    *last = Some(key.bytes().to_vec());
    if !key.stamp().kind().is_some_and(Kind::is_delete) {
      return Ok(());
    }
  }
}

/// Goes to the newest entry of a key that a reader at `seq` sees. It is the one of the cursor
/// afterwards, if it has the same key.
pub fn find<C: Cursor>(
  cursor: &mut C,
  key: &[u8],
  seq: u64,
) -> Result<bool, Stop<C::Need, C::Error>> {
  cursor.seek_ge(Key::new(key, Stamp::as_of(seq)))?;
  Ok(
    cursor
      .entry()
      .is_some_and(|entry| entry.key().bytes() == key),
  )
}
