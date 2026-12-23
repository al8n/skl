//! A memtable and a typed map on it, in place of skl's.
//!
//! Sorted rows stand in the place of linked nodes. What the two take from `keyway` is the same.

use core::{
  cmp::Ordering,
  convert::Infallible,
  marker::PhantomData,
  ops::{Bound, Range, RangeBounds},
};

use keyway::{
  Ascend, Comparator, Entry, Equivalentor, Invalid, Key, Kind, Order, Out, Stamp, Stop, Stored,
  fill, with_bytes,
};

#[derive(Debug)]
struct Row {
  key: Vec<u8>,
  stamp: Stamp,
  value: Vec<u8>,
}

impl Row {
  fn entry(&self) -> Entry<'_> {
    Entry::new(Key::new(&self.key, self.stamp), &self.value)
  }

  /// Whether a reader at `seq` sees this entry. If not, it is as if it were not there.
  fn is_seen(&self, seq: u64) -> bool {
    self.stamp.seq() <= seq
  }
}

fn is_removal(stamp: Stamp) -> bool {
  stamp.kind().is_some_and(Kind::is_delete)
}

/// What a list asks about the bytes of its keys.
///
/// An [`Order`] answers for itself. What [`By`] and [`With`] ask is made for them by the map.
pub trait Keys {
  /// Which of two keys stands first. It says which entries there are, and where they are.
  fn side(&self, a: &[u8], b: &[u8]) -> Ordering;

  /// Whether two keys are the same to one who reads. The first entry that a reader can see speaks for
  /// all that are.
  fn same(&self, a: &[u8], b: &[u8]) -> bool;
}

impl<O: Order> Keys for O {
  fn side(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.compare(a, b)
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    a == b
  }
}

/// Entries in the order of `O`, of each key the newest first.
#[derive(Debug, Default)]
pub struct List<O> {
  order: O,
  rows: Vec<Row>,
}

impl<O: Keys> List<O> {
  /// Makes an empty list.
  pub const fn new(order: O) -> Self {
    Self {
      order,
      rows: Vec::new(),
    }
  }

  /// Returns the number of entries that stand before this place.
  fn place(&self, key: &[u8], stamp: Stamp) -> usize {
    // The newer one stands first.
    let side = |row: &Row| self.order.side(&row.key, key).then(stamp.cmp(&row.stamp));
    self.rows.partition_point(|row| side(row).is_lt())
  }

  /// Puts an entry into its place, or in place of the one that has this key and number already.
  pub fn insert(&mut self, key: Key<'_>, value: &[u8]) {
    let seq = key.stamp().seq();
    let place = self.place(key.bytes(), Stamp::as_of(seq));
    let there = self
      .rows
      .get_mut(place)
      .filter(|row| row.stamp.seq() == seq && self.order.side(&row.key, key.bytes()).is_eq());
    if let Some(row) = there {
      row.stamp = key.stamp();
      row.value = value.to_vec();
      return;
    }
    let row = Row {
      key: key.bytes().to_vec(),
      stamp: key.stamp(),
      value: value.to_vec(),
    };
    self.rows.insert(place, row);
  }

  /// Returns the first entry from `key` on that a reader at `seq` sees, if it is the same key. It can be
  /// a removal, and then the key is gone.
  pub fn get(&self, key: &[u8], seq: u64) -> Option<Entry<'_>> {
    let from = self.place(key, Stamp::as_of(seq));
    let mut same = self.rows[from..]
      .iter()
      .take_while(|row| self.order.same(&row.key, key));
    // Only an equality that is coarser than the order leads to one that is too new.
    same.find(|row| row.is_seen(seq)).map(Row::entry)
  }

  /// Returns all entries: every version of every key, and the removals too.
  pub fn entries(&self) -> impl Iterator<Item = Entry<'_>> {
    self.rows.iter().map(Row::entry)
  }

  /// Goes along what a reader at `seq` sees of these entries.
  pub fn walk(&self, rows: Range<usize>, seq: u64) -> Walk<'_, O> {
    Walk {
      order: &self.order,
      rows: self.rows.get(rows).unwrap_or(&[]),
      seq,
    }
  }

  /// Returns a cursor in front of the first entry.
  pub const fn cursor(&self) -> Cursor<'_, O> {
    Cursor { list: self, at: 0 }
  }
}

/// A walk over what a reader sees, from both ends.
///
/// Entries that are the [`same`](Keys::same) are one key, and the first of them that the reader sees
/// speaks for all: it has the value of the key, or it is a removal, and the key is gone.
///
/// The walk gets the entries that it goes along, and no others: if its range begins between two entries
/// that are the same, the one in front is not there for it.
#[derive(Debug)]
pub struct Walk<'l, O> {
  order: &'l O,
  rows: &'l [Row],
  seq: u64,
}

impl<'l, O: Keys> Iterator for Walk<'l, O> {
  type Item = Entry<'l>;

  fn next(&mut self) -> Option<Entry<'l>> {
    loop {
      let (first, rest) = self.rows.split_first()?;
      self.rows = rest;
      if !first.is_seen(self.seq) {
        continue;
      }
      // It speaks for those behind it that are the same.
      let same = |row: &&Row| self.order.same(&first.key, &row.key);
      self.rows = &rest[rest.iter().take_while(same).count()..];
      if !is_removal(first.stamp) {
        return Some(first.entry());
      }
    }
  }
}

impl<'l, O: Keys> DoubleEndedIterator for Walk<'l, O> {
  fn next_back(&mut self) -> Option<Entry<'l>> {
    loop {
      let (last, before) = self.rows.split_last()?;
      let same = |row: &&Row| self.order.same(&row.key, &last.key);
      let others = before.iter().rev().take_while(same).count();
      let (rest, rows) = self.rows.split_at(before.len() - others);
      self.rows = rest;
      // The one that speaks for them comes last this way, and one that is too new can stand anywhere
      // among them.
      let first = rows.iter().find(|row| row.is_seen(self.seq));
      if let Some(first) = first.filter(|row| !is_removal(row.stamp)) {
        return Some(first.entry());
      }
    }
  }
}

/// A cursor that never waits and never fails.
#[derive(Debug)]
pub struct Cursor<'l, O> {
  list: &'l List<O>,
  /// 0 in front of the first entry, 1 on it, one more than there are entries behind the last.
  at: usize,
}

type Done = Result<(), Stop<Infallible, Infallible>>;

impl<O: Order> keyway::Cursor for Cursor<'_, O> {
  type Need = Infallible;
  type Error = Infallible;

  fn first(&mut self) -> Done {
    self.at = 1;
    Ok(())
  }

  fn last(&mut self) -> Done {
    self.at = self.list.rows.len();
    Ok(())
  }

  fn seek_ge(&mut self, key: Key<'_>) -> Done {
    self.at = self.list.place(key.bytes(), key.stamp()) + 1;
    Ok(())
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Done {
    self.at = self.list.place(key.bytes(), key.stamp());
    Ok(())
  }

  fn next(&mut self) -> Done {
    self.at = (self.at + 1).min(self.list.rows.len() + 1);
    Ok(())
  }

  fn prev(&mut self) -> Done {
    self.at = self.at.saturating_sub(1);
    Ok(())
  }

  fn entry(&self) -> Option<Entry<'_>> {
    self.list.rows.get(self.at.checked_sub(1)?).map(Row::entry)
  }
}

/// Orders the keys of a map, and says which of them are the same, by a [`Comparator`] of their views.
///
/// Every step of a search asks it.
#[derive(Clone, Copy, Debug, Default)]
pub struct By<C>(pub C);

/// Orders the keys of a map by the [`Order`] `O` of their bytes, and lets the [`Equivalentor`] `E` of
/// their views say which of them are the same.
///
/// A search is as fast as with `O` alone. `E` is asked at its end, and for each step of a walk.
#[derive(Clone, Copy, Debug, Default)]
pub struct With<O, E>(pub O, pub E);

/// Asks [`By`] or [`With`] about the views of the bytes that a list has.
#[derive(Debug)]
pub struct Views<K: ?Sized, R> {
  rule: R,
  of: PhantomData<fn(&K)>,
}

impl<K: Stored + ?Sized, R> Views<K, R> {
  /// Reads two keys of the list, or one of them and the one that is looked for.
  fn read<'k>(a: &'k [u8], b: &'k [u8]) -> (K::View<'k>, K::View<'k>) {
    // SAFETY: `K::decode` has taken both. Whoever has made this has promised it: `Rule::keys`.
    unsafe { (K::decode_unchecked(a), K::decode_unchecked(b)) }
  }
}

impl<K, C> Keys for Views<K, By<C>>
where
  K: Stored + ?Sized,
  C: for<'a> Comparator<K::View<'a>>,
{
  fn side(&self, a: &[u8], b: &[u8]) -> Ordering {
    let (a, b) = Self::read(a, b);
    self.rule.0.compare(a, b)
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    let (a, b) = Self::read(a, b);
    self.rule.0.equivalent(a, b)
  }
}

impl<K, O, E> Keys for Views<K, With<O, E>>
where
  K: Stored + ?Sized,
  O: Order,
  E: for<'a> Equivalentor<K::View<'a>>,
{
  fn side(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.rule.0.compare(a, b)
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    let (a, b) = Self::read(a, b);
    self.rule.1.equivalent(a, b)
  }
}

/// What orders the keys of a map with keys of the type `K`: an [`Order`], [`By`] or [`With`].
pub trait Rule<K: ?Sized> {
  /// What the list is given.
  type Keys: Keys;

  /// Whether a user of `K` gets the order that `K` seems to have.
  const FITS: bool;

  /// Looks at a key that is not in the list, before the list is asked about it.
  fn check(key: &[u8]) -> Result<(), Invalid>;

  /// Makes what the list is given.
  ///
  /// # Safety
  /// It is asked only about bytes that [`check`](Self::check) has taken.
  unsafe fn keys(self) -> Self::Keys;
}

impl<K: Stored + ?Sized, O: Order> Rule<K> for O {
  type Keys = O;
  const FITS: bool = O::BYTES.is_none() || K::ORDERED;

  fn check(_: &[u8]) -> Result<(), Invalid> {
    Ok(())
  }

  unsafe fn keys(self) -> O {
    self
  }
}

impl<K, C> Rule<K> for By<C>
where
  K: Stored + ?Sized,
  C: for<'a> Comparator<K::View<'a>>,
{
  type Keys = Views<K, Self>;
  const FITS: bool = true;

  fn check(key: &[u8]) -> Result<(), Invalid> {
    K::decode(key).map(|_| ())
  }

  unsafe fn keys(self) -> Views<K, Self> {
    Views {
      rule: self,
      of: PhantomData,
    }
  }
}

impl<K, O, E> Rule<K> for With<O, E>
where
  K: Stored + ?Sized,
  O: Order,
  E: for<'a> Equivalentor<K::View<'a>>,
{
  type Keys = Views<K, Self>;
  const FITS: bool = O::BYTES.is_none() || K::ORDERED;

  fn check(key: &[u8]) -> Result<(), Invalid> {
    K::decode(key).map(|_| ())
  }

  unsafe fn keys(self) -> Views<K, Self> {
    Views {
      rule: self,
      of: PhantomData,
    }
  }
}

/// A map with the types of its keys and values, on a list that knows only bytes.
///
/// The bytes of `Pair` do not stand in the order of its views, so the order of the bytes would be a
/// surprise. The map says so when it is compiled:
///
/// ```compile_fail
/// # use keyway::{Ascend, Invalid, Out, Stored};
/// struct Pair;
///
/// impl Stored for Pair {
///   type View<'a> = [u8; 2];
///   fn size(_: &[u8; 2]) -> usize { 2 }
///   fn encode([a, b]: &[u8; 2], mut out: Out<'_>) -> Result<(), Invalid> { out.put(&[*b, *a]) }
///   fn decode(bytes: &[u8]) -> Result<[u8; 2], Invalid> {
///     let [b, a] = bytes else { return Err(Invalid::new("no pair")) };
///     Ok([*a, *b])
///   }
/// }
///
/// let map = users::memory::Map::<Pair, str>::new(Ascend);
/// ```
///
/// With the order that the views have themselves it is what a user of `Pair` expects:
///
/// ```
/// # use keyway::{Invalid, Natural, Out, Stored};
/// # use users::memory::{By, Map};
/// # struct Pair;
/// # impl Stored for Pair {
/// #   type View<'a> = [u8; 2];
/// #   fn size(_: &[u8; 2]) -> usize { 2 }
/// #   fn encode([a, b]: &[u8; 2], mut out: Out<'_>) -> Result<(), Invalid> { out.put(&[*b, *a]) }
/// #   fn decode(bytes: &[u8]) -> Result<[u8; 2], Invalid> {
/// #     let [b, a] = bytes else { return Err(Invalid::new("no pair")) };
/// #     Ok([*a, *b])
/// #   }
/// # }
/// let mut map = Map::<Pair, str, _>::new(By(Natural));
/// map.insert([1, 200], "first")?;
/// map.insert([2, 100], "second")?;
/// let keys = map.range(..)?.map(|(key, _)| key);
/// assert!(keys.eq([[1_u8, 200], [2, 100]]));
/// # Ok::<_, Invalid>(())
/// ```
///
/// A comparator is no order for a store with files, even if it compares bytes:
///
/// ```compile_fail
/// # use core::cmp::Ordering;
/// # use keyway::{Comparator, Crc32c, Equivalentor};
/// # struct NoCase;
/// # impl Equivalentor<&[u8]> for NoCase {
/// #   fn equivalent(&self, a: &[u8], b: &[u8]) -> bool { a.eq_ignore_ascii_case(b) }
/// # }
/// # impl Comparator<&[u8]> for NoCase {
/// #   fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
/// #     a.to_ascii_lowercase().cmp(&b.to_ascii_lowercase())
/// #   }
/// # }
/// let map = users::memory::Map::<[u8], [u8], _>::new(users::memory::By(NoCase));
/// let table = users::table::Builder::new(0, NoCase, Crc32c);
/// ```
pub struct Map<K: ?Sized, V: ?Sized, O: Rule<K> = Ascend> {
  list: List<O::Keys>,
  of: PhantomData<fn(&V)>,
}

/// All entries of this map have the same number, so there is one for each key.
const SEQ: u64 = 1;
const SET: Stamp = Stamp::new(SEQ, Kind::Set).unwrap();
const REMOVED: Stamp = Stamp::new(SEQ, Kind::Delete).unwrap();

impl<K: Stored + ?Sized, V: Stored + ?Sized, O: Rule<K>> Map<K, V, O> {
  const ORDER_FITS: () = assert!(
    O::FITS,
    "the bytes of these keys do not stand in the order of the keys: use `By(Natural)`, or an order \
     of your own"
  );

  /// Makes an empty map.
  pub fn new(order: O) -> Self {
    let () = Self::ORDER_FITS;
    // SAFETY: `take_in` has looked at what is put in, and `asked` looks at all others.
    let order = unsafe { order.keys() };
    Self {
      list: List::new(order),
      of: PhantomData,
    }
  }

  /// Gives a key a value. If this fails, nothing has changed.
  pub fn insert(&mut self, key: K::View<'_>, value: V::View<'_>) -> Result<(), Invalid> {
    self.insert_with(key, V::size(&value), |out| V::encode(&value, out))
  }

  /// Gives a key a value that `write` writes into its place, in at most `size` bytes.
  pub fn insert_with<E: From<Invalid>>(
    &mut self,
    key: K::View<'_>,
    size: usize,
    write: impl FnOnce(Out<'_>) -> Result<(), E>,
  ) -> Result<(), E> {
    let key = take_in::<K, Invalid>(K::size(&key), |out| K::encode(&key, out))?;
    let value = take_in::<V, E>(size, write)?;
    self.list.insert(Key::new(&key, SET), &value);
    Ok(())
  }

  /// Removes a key: it has no value any more, and neither has what is the same and stands behind it.
  ///
  /// If there is no entry with this key, there is one afterwards that says so.
  pub fn remove(&mut self, key: K::View<'_>) -> Result<(), Invalid> {
    let key = take_in::<K, Invalid>(K::size(&key), |out| K::encode(&key, out))?;
    self.list.insert(Key::new(&key, REMOVED), &[]);
    Ok(())
  }

  /// Returns the value of a key: of the first entry from this key on, if it is the same one.
  pub fn get(&self, key: K::View<'_>) -> Option<V::View<'_>> {
    // A key that cannot be written is in no map.
    let entry = Self::asked(&key, |key| self.list.get(key, SEQ)).ok()??;
    (!is_removal(entry.key().stamp())).then(|| Self::read(entry).1)
  }

  /// Returns the entries whose keys are in `range`: of those that are the same the first.
  pub fn range<'q>(
    &self,
    range: impl RangeBounds<K::View<'q>>,
  ) -> Result<impl DoubleEndedIterator<Item = (K::View<'_>, V::View<'_>)>, Invalid> {
    let place = |key: &K::View<'q>, stamp| Self::asked(key, |key| self.list.place(key, stamp));
    let from = match range.start_bound() {
      Bound::Included(key) => place(key, Stamp::NEWEST)?,
      Bound::Excluded(key) => place(key, Stamp::OLDEST)?,
      Bound::Unbounded => 0,
    };
    let to = match range.end_bound() {
      Bound::Included(key) => place(key, Stamp::OLDEST)?,
      Bound::Excluded(key) => place(key, Stamp::NEWEST)?,
      Bound::Unbounded => self.list.rows.len(),
    };
    Ok(self.list.walk(from..to, SEQ).map(Self::read))
  }

  /// Returns the first entry for whose key `side` says `Equal`.
  ///
  /// `side` says `Less` for the keys in front of those that are looked for, and `Greater` for the ones
  /// behind them, as for [`slice::binary_search_by`].
  pub fn get_by(
    &self,
    side: impl Fn(K::View<'_>) -> Ordering,
  ) -> Option<(K::View<'_>, V::View<'_>)> {
    self.range_by(side).next()
  }

  /// Returns the entries for whose keys `side` says `Equal`.
  pub fn range_by(
    &self,
    side: impl Fn(K::View<'_>) -> Ordering,
  ) -> impl DoubleEndedIterator<Item = (K::View<'_>, V::View<'_>)> {
    let from = self.edge(|key| side(key).is_lt());
    let to = self.edge(|key| side(key).is_le());
    self.list.walk(from..to, SEQ).map(Self::read)
  }

  /// Returns the number of entries, all of which stand in front, for whose keys `in_front` is true.
  fn edge(&self, in_front: impl Fn(K::View<'_>) -> bool) -> usize {
    self
      .list
      .rows
      // SAFETY: `take_in` has decoded what is in the list.
      .partition_point(|row| in_front(unsafe { K::decode_unchecked(&row.key) }))
  }

  /// Calls `f` with the bytes of a key, as the list may be asked about them.
  fn asked<T>(key: &K::View<'_>, f: impl FnOnce(&[u8]) -> T) -> Result<T, Invalid> {
    with_bytes::<K, _>(key, |key| O::check(key).map(|()| f(key)))?
  }

  /// Reads an entry that has a value.
  fn read(entry: Entry<'_>) -> (K::View<'_>, V::View<'_>) {
    // SAFETY: `take_in` has decoded what is in the list.
    unsafe {
      (
        K::decode_unchecked(entry.key().bytes()),
        V::decode_unchecked(entry.bytes()),
      )
    }
  }
}

/// A comparator can know something else than keys, and then one can look for that.
impl<K, V, C> Map<K, V, By<C>>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: for<'a> Comparator<K::View<'a>>,
{
  /// Returns the first entry from `query` on, if the comparator says that it is what one looks for.
  pub fn query<Q: Copy>(&self, query: Q) -> Option<(K::View<'_>, V::View<'_>)>
  where
    C: for<'a> Comparator<K::View<'a>, Q>,
  {
    let comparator = &self.list.order.rule.0;
    let from = self.edge(|key| comparator.compare(key, query).is_lt());
    let entry = self.list.walk(from..self.list.rows.len(), SEQ).next()?;
    let same = comparator.equivalent(Self::read(entry).0, query);
    same.then(|| Self::read(entry))
  }

  /// Returns the entries that stand between two such things.
  pub fn query_range<Q: Copy>(
    &self,
    range: impl RangeBounds<Q>,
  ) -> impl DoubleEndedIterator<Item = (K::View<'_>, V::View<'_>)>
  where
    C: for<'a> Comparator<K::View<'a>, Q>,
  {
    let comparator = &self.list.order.rule.0;
    let before = |query: Q| self.edge(|key| comparator.compare(key, query).is_lt());
    let behind = |query: Q| self.edge(|key| comparator.compare(key, query).is_le());
    let from = match range.start_bound() {
      Bound::Included(query) => before(*query),
      Bound::Excluded(query) => behind(*query),
      Bound::Unbounded => 0,
    };
    let to = match range.end_bound() {
      Bound::Included(query) => behind(*query),
      Bound::Excluded(query) => before(*query),
      Bound::Unbounded => self.list.rows.len(),
    };
    self.list.walk(from..to, SEQ).map(Self::read)
  }
}

/// Takes the bytes of a `T` in, as an arena does. `T` has decoded them once, so they can be read
/// without a check from now on.
fn take_in<T: Stored + ?Sized, E: From<Invalid>>(
  size: usize,
  write: impl FnOnce(Out<'_>) -> Result<(), E>,
) -> Result<Vec<u8>, E> {
  let mut bytes = Vec::new();
  let no_memory = Invalid::new("there is no memory for its size");
  bytes.try_reserve_exact(size).map_err(|_| no_memory)?;
  let len = fill(&mut bytes.spare_capacity_mut()[..size], write)?.len();
  // SAFETY: `fill` returned them.
  unsafe { bytes.set_len(len) };
  T::decode(&bytes)?;
  Ok(bytes)
}
