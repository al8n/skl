//! A memtable and a typed map on it, in place of skl's.
//!
//! Sorted rows stand in the place of linked nodes. What the two take from `keyway` is the same.

use core::{
  convert::Infallible,
  marker::PhantomData,
  ops::{Bound, RangeBounds},
};

use keyway::{Ascend, Entry, Invalid, Key, Order, Out, Stop, Stored, Trailer, fill, with_bytes};

#[derive(Debug)]
struct Row {
  key: Vec<u8>,
  trailer: Trailer,
  value: Vec<u8>,
}

impl Row {
  fn entry(&self) -> Entry<'_> {
    Entry::new(Key::new(&self.key, self.trailer), &self.value)
  }
}

/// Entries in the order of `O`, of each key the newest first.
#[derive(Debug, Default)]
pub struct List<O> {
  order: O,
  rows: Vec<Row>,
}

impl<O: Order> List<O> {
  /// Makes an empty list.
  pub const fn new(order: O) -> Self {
    Self {
      order,
      rows: Vec::new(),
    }
  }

  /// Returns the number of entries that stand before `key`.
  fn place(&self, key: Key<'_>) -> usize {
    let before = |row: &Row| row.entry().key().compare(&key, &self.order).is_lt();
    self.rows.partition_point(before)
  }

  /// Puts an entry into its place, or gives the one that stands there another value.
  pub fn insert(&mut self, key: Key<'_>, value: &[u8]) {
    let place = self.place(key);
    match self.rows.get_mut(place) {
      Some(row) if row.entry().key() == key => row.value = value.to_vec(),
      _ => self.rows.insert(
        place,
        Row {
          key: key.bytes().to_vec(),
          trailer: key.trailer(),
          value: value.to_vec(),
        },
      ),
    }
  }

  /// Returns the newest entry of a key that a reader at `seq` sees.
  pub fn get(&self, key: &[u8], seq: u64) -> Option<Entry<'_>> {
    let entry = self.rows.get(self.place(Key::as_of(key, seq)))?.entry();
    (entry.key().bytes() == key).then_some(entry)
  }

  /// Returns a cursor in front of the first entry.
  pub const fn cursor(&self) -> Cursor<'_, O> {
    Cursor { list: self, at: 0 }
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
    self.at = self.list.place(key) + 1;
    Ok(())
  }

  fn seek_lt(&mut self, key: Key<'_>) -> Done {
    self.at = self.list.place(key);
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
/// With `Natural` it is what a user of `Pair` expects:
///
/// ```
/// # use keyway::{Invalid, Natural, Out, Stored};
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
/// let mut map = users::memory::Map::<Pair, str, _>::new(Natural::<Pair>::new("pairs"));
/// map.insert([1, 200], "first")?;
/// map.insert([2, 100], "second")?;
/// let keys = map.range(..)?.map(|(key, _)| key);
/// assert!(keys.eq([[1_u8, 200], [2, 100]]));
/// # Ok::<_, Invalid>(())
/// ```
#[derive(Debug)]
pub struct Map<K: ?Sized, V: ?Sized, O = Ascend> {
  list: List<O>,
  of: PhantomData<(fn(&K), fn(&V))>,
}

/// All entries of this map have the same version.
const SEQ: u64 = 0;

impl<K: Stored + ?Sized, V: Stored + ?Sized, O: Order> Map<K, V, O> {
  const ORDER_FITS: () = assert!(
    O::BYTES.is_none() || K::ORDERED,
    "the bytes of these keys do not stand in the order of the keys: use `Natural`, or an order of \
     your own"
  );

  /// Makes an empty map.
  pub const fn new(order: O) -> Self {
    let () = Self::ORDER_FITS;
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
    self.list.insert(Key::as_of(&key, SEQ), &value);
    Ok(())
  }

  /// Returns the value of a key.
  pub fn get(&self, key: K::View<'_>) -> Option<V::View<'_>> {
    // A key that cannot be written is in no map.
    let entry = with_bytes::<K, _>(&key, |key| self.list.get(key, SEQ)).ok()??;
    // SAFETY: `take_in` has decoded what is in the list.
    Some(unsafe { V::decode_unchecked(entry.bytes()) })
  }

  /// Returns the entries whose keys are in `range`.
  pub fn range<'q>(
    &self,
    range: impl RangeBounds<K::View<'q>>,
  ) -> Result<impl Iterator<Item = (K::View<'_>, V::View<'_>)>, Invalid> {
    let place = |key: &K::View<'q>, trailer| {
      with_bytes::<K, _>(key, |key| self.list.place(Key::new(key, trailer)))
    };
    let from = match range.start_bound() {
      Bound::Included(key) => place(key, Trailer::NEWEST)?,
      Bound::Excluded(key) => place(key, Trailer::OLDEST)?,
      Bound::Unbounded => 0,
    };
    let to = match range.end_bound() {
      Bound::Included(key) => place(key, Trailer::OLDEST)?,
      Bound::Excluded(key) => place(key, Trailer::NEWEST)?,
      Bound::Unbounded => self.list.rows.len(),
    };
    Ok(
      self
        .list
        .rows
        .get(from..to)
        .unwrap_or(&[])
        .iter()
        .map(|row| {
          // SAFETY: As in `get`.
          unsafe {
            (
              K::decode_unchecked(&row.key),
              V::decode_unchecked(&row.value),
            )
          }
        }),
    )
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
