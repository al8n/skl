//! How one goes along the entries of a store.

use core::{convert::Infallible, fmt};

use crate::{Entry, Key};

/// Why a [`Cursor`] did not get to where it was sent.
///
/// If neither can happen, both types are [`Infallible`]. Then a `Result<(), Stop<_, _>>` has no
/// size, and `let Ok(()) = cursor.next();` compiles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop<N, E> {
  /// The cursor needs this first. Make the same call again when it is there.
  Need(N),
  /// It cannot be done.
  Error(E),
}

impl<E> Stop<Infallible, E> {
  /// Returns the error: a cursor that never has to wait stops for nothing else.
  #[inline]
  pub fn into_error(self) -> E {
    match self {
      Self::Need(never) => match never {},
      Self::Error(error) => error,
    }
  }
}

impl<N: fmt::Debug, E: fmt::Display> fmt::Display for Stop<N, E> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Self::Need(need) => write!(f, "{need:?} has to be read first"),
      Self::Error(error) => error.fmt(f),
    }
  }
}

impl<N: fmt::Debug, E: core::error::Error> core::error::Error for Stop<N, E> {}

/// Goes along the entries of a store: all versions of all keys, in the order of
/// [`Key::compare`].
///
/// # Where it stands
///
/// On an entry, in front of the first, or behind the last. A new one stands in front of the first.
/// Every call has a meaning in every place: `next` in front of the first entry goes to the first,
/// `prev` behind the last goes to the last, and at the end of the way a cursor stays.
///
/// If it is made for a range, the store ends there for it. So a scan never waits for the block
/// behind its end.
///
/// **What it goes along does not change under way.** A cursor over a memtable that still grows is
/// made for one reader and leaves out what is newer. Otherwise an entry could appear between two
/// sources of a cursor over several, and send it forwards when it is asked to go back.
///
/// # When it has to wait
///
/// A cursor over something on a disk reads nothing by itself. It returns [`Stop::Need`], and who
/// asked reads what it needs, in whatever way, and **makes the same call again.**
///
/// - `next` and `prev` that fail have not moved the cursor. It still has its entry.
/// - `first`, `last` and the two seeks that fail leave it in front of the first entry, as new.
/// - The same call, made again, does not need again what the cursor was given for it, not even if it
///   has succeeded in between. A cursor over several sources sends all of them again until all are
///   there, and this is why it comes to an end.
///
/// [`Blocking`] does this for one who is content to wait. A cursor in memory has
/// `Need = Infallible`, and then nothing of all this is left.
///
/// A cursor that breaks its contract makes the one above it lose entries or repeat them, or ask for
/// ever.
pub trait Cursor {
  /// What the cursor can need first. It is up to the store what that looks like: the number of a
  /// block, a place that waits for one, or `()` if the store keeps a list of its own.
  type Need;
  /// What can go wrong.
  type Error;

  /// Goes to the first entry, or behind the last if there is none.
  fn first(&mut self) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Goes to the last entry, or in front of the first if there is none.
  fn last(&mut self) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Goes to the first entry that does not stand before `key`, or behind the last if there is none.
  fn seek_ge(&mut self, key: Key<'_>) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Goes to the last entry that stands before `key`, or in front of the first if there is none.
  fn seek_lt(&mut self, key: Key<'_>) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Goes to the next entry, or behind the last.
  fn next(&mut self) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Goes to the entry before, or in front of the first.
  fn prev(&mut self) -> Result<(), Stop<Self::Need, Self::Error>>;

  /// Returns the entry on which the cursor stands.
  fn entry(&self) -> Option<Entry<'_>>;
}

/// A cursor that reads what the one inside needs, and asks it again.
///
/// `read` gets the need, and returns when it is satisfied: when the block is where the cursor looks
/// for it.
#[derive(Clone, Debug)]
pub struct Blocking<C, R> {
  cursor: C,
  read: R,
}

impl<C, R> Blocking<C, R>
where
  C: Cursor,
  R: FnMut(C::Need) -> Result<(), C::Error>,
{
  /// Makes a cursor that waits.
  #[inline]
  pub fn new(cursor: C, read: R) -> Self {
    Self { cursor, read }
  }

  #[inline]
  fn until_done(
    &mut self,
    mut step: impl FnMut(&mut C) -> Result<(), Stop<C::Need, C::Error>>,
  ) -> Result<(), Stop<Infallible, C::Error>> {
    loop {
      match step(&mut self.cursor) {
        Ok(()) => return Ok(()),
        Err(Stop::Error(error)) => return Err(Stop::Error(error)),
        Err(Stop::Need(need)) => {
          if let Err(error) = (self.read)(need) {
            return Err(Stop::Error(error));
          }
        }
      }
    }
  }
}

impl<C, R> Cursor for Blocking<C, R>
where
  C: Cursor,
  R: FnMut(C::Need) -> Result<(), C::Error>,
{
  type Need = Infallible;
  type Error = C::Error;

  fn first(&mut self) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(C::first)
  }

  fn last(&mut self) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(C::last)
  }

  fn seek_ge(&mut self, key: Key<'_>) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(|cursor| cursor.seek_ge(key))
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(|cursor| cursor.seek_lt(key))
  }

  fn next(&mut self) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(C::next)
  }

  fn prev(&mut self) -> Result<(), Stop<Infallible, C::Error>> {
    self.until_done(C::prev)
  }

  #[inline]
  fn entry(&self) -> Option<Entry<'_>> {
    self.cursor.entry()
  }
}
