#![deny(unsafe_code)]

//! Writers and batches, shared by the concurrent and single-threaded maps.

use core::{marker::PhantomData, mem::MaybeUninit};

use keyway::{fill, Stored};

use crate::{
  error::Error,
  list::{self, Borrowed, Existing, Heights, Key, List, Memory, Trailer, Way},
  typed::{map_put_source_error, source, Adapter, KeyOrder},
};

/// An item of a batch: a key with its value, or with `None` for a removal. In a map with versions
/// the version stands in front, and a trailer stands behind.
///
/// Nobody else can implement it, since this module is private. What `reserve` takes says which of
/// the four it is.
pub trait Item<K: Stored + ?Sized, V: Stored + ?Sized, T> {
  /// Calls `f` with the version, which is 0 in a map without versions, the key, the value, and the
  /// trailer.
  fn with<R>(&self, f: impl FnOnce(u64, &K::View<'_>, Option<&V::View<'_>>, T) -> R) -> R;
}

impl<K, V> Item<K, V, ()> for (K::View<'_>, Option<V::View<'_>>)
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
{
  #[inline]
  fn with<R>(&self, f: impl FnOnce(u64, &K::View<'_>, Option<&V::View<'_>>, ()) -> R) -> R {
    let (key, value) = self;
    f(0, key, value.as_ref(), ())
  }
}

impl<K, V, T> Item<K, V, T> for (K::View<'_>, Option<V::View<'_>>, T)
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  T: Trailer,
{
  #[inline]
  fn with<R>(&self, f: impl FnOnce(u64, &K::View<'_>, Option<&V::View<'_>>, T) -> R) -> R {
    let (key, value, trailer) = self;
    f(0, key, value.as_ref(), *trailer)
  }
}

impl<K, V> Item<K, V, ()> for (u64, K::View<'_>, Option<V::View<'_>>)
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
{
  #[inline]
  fn with<R>(&self, f: impl FnOnce(u64, &K::View<'_>, Option<&V::View<'_>>, ()) -> R) -> R {
    let (version, key, value) = self;
    f(*version, key, value.as_ref(), ())
  }
}

impl<K, V, T> Item<K, V, T> for (u64, K::View<'_>, Option<V::View<'_>>, T)
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  T: Trailer,
{
  #[inline]
  fn with<R>(&self, f: impl FnOnce(u64, &K::View<'_>, Option<&V::View<'_>>, T) -> R) -> R {
    let (version, key, value, trailer) = self;
    f(*version, key, value.as_ref(), *trailer)
  }
}

/// A batch and the memory for its entries.
///
/// The memory is a writer whose first chunk is as large as the whole batch. So a batch comes into
/// the map as any other entries do, and what it has left over goes back in the same way.
pub(crate) struct Batch<'a, K: ?Sized, V: ?Sized, C, T: Trailer, M: Memory, const VERSIONS: bool, I>
{
  writer: Borrowed<'a, Adapter<K, C>, M, VERSIONS, T>,
  heights: Heights,
  items: I,
  _value: PhantomData<fn(&V)>,
}

impl<'a, K, V, C, T, M, const VERSIONS: bool, I> Batch<'a, K, V, C, T, M, VERSIONS, I>
where
  K: Stored + ?Sized,
  V: Stored + ?Sized,
  C: KeyOrder<K>,
  T: Trailer,
  M: Memory,
  I: Iterator,
  I::Item: Item<K, V, T>,
{
  /// Takes the memory for all items in one piece. Whatever can be wrong with an item is found here.
  pub(crate) fn reserve(
    list: &'a List<Adapter<K, C>, M, VERSIONS, T>,
    items: I,
  ) -> Result<Self, Error>
  where
    I: Clone,
  {
    // Drawn before anything is taken. So if there is no room, the next entry has the same height as
    // if nobody had asked.
    let heights = list.heights();
    let mut needs = 0u64;
    let mut unwritten = None;
    for (index, item) in items.clone().enumerate() {
      let size = item.with(|_, key, value, _| -> Result<_, Error> {
        let key_len = size::<K>(key, &mut unwritten)?;
        let value_len = match value {
          Some(value) => size::<V>(value, &mut unwritten)?,
          None => 0,
        };
        let payload = T::SIZE.saturating_add(value_len);
        let height = if VERSIONS || value.is_some() {
          heights.at(index)
        } else if K::as_bytes(key).is_none() {
          // `put` writes the key down to look for its entry.
          1
        } else {
          // If there is such an entry, it gets another trailer. If not, nothing is written.
          return Ok(payload as u64);
        };
        let size = List::<Adapter<K, C>, M, VERSIONS, T>::entry_size(height, key_len, payload)?;
        Ok(size.into())
      })?;
      needs = needs.saturating_add(size.next_multiple_of(8));
    }

    let mut writer = Borrowed::with_room(list, needs)?;
    if let Some(longest) = unwritten {
      let mut scratch = writer.scratch(longest)?;
      let scratch = scratch.spare_capacity_mut();
      for item in items.clone() {
        item.with(|_, key, value, _| {
          check::<K>(key, scratch)?;
          value.map_or(Ok(()), |value| check::<V>(value, scratch))
        })?;
      }
    }
    Ok(Self {
      writer,
      heights,
      items,
      _value: PhantomData,
    })
  }

  /// Puts the items in, one after the other.
  ///
  /// # Panics
  /// If they are others than those that were measured, or if an order panics.
  pub(crate) fn insert(self) {
    let Self {
      mut writer,
      heights,
      items,
      ..
    } = self;
    for (index, item) in items.enumerate() {
      let height = heights.at(index);
      item
        .with(|version, key, value, trailer| {
          Self::put(&mut writer, height, version, key, value, trailer)
        })
        .expect("the items of a batch are the ones that its memory was reserved for");
    }
  }

  fn put(
    writer: &mut Borrowed<'a, Adapter<K, C>, M, VERSIONS, T>,
    mut height: usize,
    version: u64,
    key: &K::View<'_>,
    value: Option<&V::View<'_>>,
    trailer: T,
  ) -> Result<(), Error> {
    if !VERSIONS && value.is_none() {
      if !Self::has(writer, key)? {
        return Ok(());
      }
      // The entry is there, so this one is never linked.
      height = 1;
    }
    loop {
      let payload = (trailer, value.map(source::<V>).transpose()?);
      let put = writer
        .way()
        .put(
          height,
          version,
          source::<K>(key)?,
          payload,
          Existing::Replace,
        )
        .map_err(map_put_source_error)?;
      match put {
        // Another thread has given the entry another value just now. That one has to go as well.
        list::Put::Kept(entry, _) if value.is_none() && entry.value().is_some() => {}
        _ => return Ok(()),
      }
    }
  }

  /// Whether there is a value to remove.
  fn has(
    writer: &mut Borrowed<'a, Adapter<K, C>, M, VERSIONS, T>,
    key: &K::View<'_>,
  ) -> Result<bool, Error> {
    let list = writer.way().list();
    let has = |bytes: &[u8]| {
      let found = list.get_exact(&Key::new(bytes, list.order()), 0);
      found.is_some_and(|entry| entry.value().is_some())
    };
    if let Some(bytes) = K::as_bytes(key) {
      return Ok(has(bytes));
    }
    let mut scratch = writer
      .scratch(K::size(key))
      .map_err(|error| Error::from_arena(error, 1))?;
    let bytes = fill(scratch.spare_capacity_mut(), |out| K::encode(key, out))?;
    Ok(has(bytes))
  }
}

/// Returns how many bytes a view has, or can have. Bytes that are somewhere already are checked. Of
/// the others, `unwritten` keeps the largest size.
fn size<S: Stored + ?Sized>(
  view: &S::View<'_>,
  unwritten: &mut Option<usize>,
) -> Result<usize, Error> {
  if let Some(bytes) = S::as_bytes(view) {
    S::decode(bytes)?;
    return Ok(bytes.len());
  }
  let size = S::size(view);
  *unwritten = (*unwritten).max(Some(size));
  Ok(size)
}

/// Finds out whether a view can be written, if its bytes are nowhere yet.
fn check<S: Stored + ?Sized>(
  view: &S::View<'_>,
  scratch: &mut [MaybeUninit<u8>],
) -> Result<(), Error> {
  if S::as_bytes(view).is_none() {
    let size = S::size(view).min(scratch.len());
    let bytes = fill(&mut scratch[..size], |out| S::encode(view, out))?;
    S::decode(bytes)?;
  }
  Ok(())
}

/// The version of an insert, or `()` in a map without versions.
macro_rules! snapshot {
  () => {
    ()
  };
  ($version:ident) => {
    $version
  };
}

/// The methods of a writer that write. Its entries live as long as `$life`.
macro_rules! define_writes {
  (with_trailer, $life:lifetime $(, $version:ident)?) => {
    /// Inserts an entry as [`SkipMap::insert_with_trailer`] does.
    #[inline]
    pub fn insert_with_trailer(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      value: V::View<'_>,
      trailer: T,
    ) -> Result<Option<Entry<$life, K, V, C, T, false>>, crate::error::Error> {
      let snapshot = crate::writer::snapshot!($($version)?);
      let existing = crate::list::Existing::Replace;
      crate::map::RawMap::put_value(self.inner.way(), snapshot, key, value, trailer, existing)
        .map(|opt| opt.map(Entry))
    }

    /// Inserts an entry as [`SkipMap::get_or_insert_with_trailer`] does.
    #[inline]
    pub fn get_or_insert_with_trailer(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      value: V::View<'_>,
      trailer: T,
    ) -> Result<Option<Entry<$life, K, V, C, T, false>>, crate::error::Error> {
      let snapshot = crate::writer::snapshot!($($version)?);
      let existing = crate::list::Existing::Keep;
      crate::map::RawMap::put_value(self.inner.way(), snapshot, key, value, trailer, existing)
        .map(|opt| opt.map(Entry))
    }

    crate::writer::define_writes!(remove_with_trailer, $life $(, $version)?);
  };

  (without_trailer, $life:lifetime $(, $version:ident)?) => {
    /// Inserts an entry as [`SkipMap::insert`] does.
    #[inline]
    pub fn insert(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      value: V::View<'_>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      self.insert_with_trailer($($version,)? key, value, ())
    }

    /// Inserts an entry as [`SkipMap::insert_with`] does.
    #[inline]
    pub fn insert_with(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      size: usize,
      write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      let snapshot = crate::writer::snapshot!($($version)?);
      let existing = crate::list::Existing::Replace;
      crate::map::RawMap::put_with(self.inner.way(), snapshot, key, (size, write), (), existing)
        .map(|opt| opt.map(Entry))
    }

    /// Inserts an entry as [`SkipMap::get_or_insert`] does.
    #[inline]
    pub fn get_or_insert(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      value: V::View<'_>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      self.get_or_insert_with_trailer($($version,)? key, value, ())
    }

    /// Inserts an entry as [`SkipMap::get_or_insert_with`] does.
    #[inline]
    pub fn get_or_insert_with(
      &mut self,
      $($version: u64,)?
      key: K::View<'_>,
      size: usize,
      write: impl FnOnce(keyway::Out<'_>) -> Result<(), keyway::Invalid>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      let snapshot = crate::writer::snapshot!($($version)?);
      let existing = crate::list::Existing::Keep;
      crate::map::RawMap::put_with(self.inner.way(), snapshot, key, (size, write), (), existing)
        .map(|opt| opt.map(Entry))
    }

    crate::writer::define_writes!(remove, $life $(, $version)?);
  };

  // The maps differ in what the removal of a key does that is not there.
  (remove_with_trailer, $life:lifetime) => {
    /// Removes an entry as [`SkipMap::remove_with_trailer`] does.
    #[inline]
    pub fn remove_with_trailer(
      &mut self,
      key: K::View<'_>,
      trailer: T,
    ) -> Result<Option<Entry<$life, K, V, C, T, false>>, crate::error::Error> {
      crate::map::RawMap::remove_unversioned_with_trailer(self.inner.way(), key, trailer)
        .map(|opt| opt.map(Entry))
    }
  };
  (remove, $life:lifetime) => {
    /// Removes an entry as [`SkipMap::remove`] does.
    #[inline]
    pub fn remove(&mut self, key: K::View<'_>) -> Option<Entry<$life, K, V, C, (), false>> {
      crate::map::RawMap::remove_unversioned(self.inner.way(), key).map(Entry)
    }
  };
  (remove_with_trailer, $life:lifetime, $version:ident) => {
    /// Records a removal as [`SkipMap::remove_with_trailer`] does.
    #[inline]
    pub fn remove_with_trailer(
      &mut self,
      $version: u64,
      key: K::View<'_>,
      trailer: T,
    ) -> Result<Option<Entry<$life, K, V, C, T, false>>, crate::error::Error> {
      crate::map::RawMap::remove_versioned(self.inner.way(), $version, key, trailer)
        .map(|opt| opt.map(Entry))
    }
  };
  (remove, $life:lifetime, $version:ident) => {
    /// Records a removal as [`SkipMap::remove`] does.
    #[inline]
    pub fn remove(
      &mut self,
      $version: u64,
      key: K::View<'_>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      self.remove_with_trailer($version, key, ())
    }

    /// Returns an entry or records a removal as [`SkipMap::get_or_remove`] does.
    #[inline]
    pub fn get_or_remove(
      &mut self,
      $version: u64,
      key: K::View<'_>,
    ) -> Result<Option<Entry<$life, K, V, C, (), false>>, crate::error::Error> {
      crate::map::RawMap::get_or_remove_versioned(self.inner.way(), $version, key)
        .map(|opt| opt.map(Entry))
    }
  };
}

/// Defines `Writer`, `WriterOwned` and `Reserved` for one map, and the methods of the map that make
/// them. A map with versions names the type of a version and what the examples call it.
macro_rules! define_writer {
  (
    memory = $mem:ty,
    path = $path:literal,
    versions = $versions:literal
    $(, version = $version:ident: $number:ty)?
  ) => {
    /// Inserts many entries from one thread, one after the other.
    ///
    /// [`SkipMap::writer`] makes one. Its methods do what those of the map do. They are faster for
    /// two reasons:
    ///
    /// - **A writer has memory of its own.** It takes it from the map in chunks. So threads that
    ///   insert at the same time do not wait for each other whenever one of them needs a few bytes.
    /// - **A writer remembers the place of its last entry** and begins to look for the next one
    ///   there. So if keys come in order, or nearly so, an insert hardly has to search. If they do
    ///   not, this costs nothing worth mentioning. In an order that is [`By`](crate::By) a
    ///   comparator, it helps only a key that comes right behind the last one.
    ///
    /// Any number of writers can insert into a map at the same time, and the map itself too.
    ///
    /// # Memory
    ///
    /// A chunk leaves the map's [`remaining`](SkipMap::remaining) bytes at once, when a writer needs
    /// its first byte. So several writers can have some left when the map says that it is full.
    /// [`with_chunk`](Self::with_chunk) sets the size.
    ///
    /// When the next entry does not fit into a chunk, or the writer is dropped, the rest goes back
    /// to the map, unless others have taken memory behind it. Then it is lost, or a map with a
    /// [free list](crate::Options::with_freelist) keeps it for later entries.
    pub struct Writer<
      'a,
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
    > {
      inner: crate::list::Borrowed<'a, crate::typed::Adapter<K, C>, $mem, $versions, T>,
      _value: core::marker::PhantomData<fn(&V)>,
    }

    /// A [`Writer`] with a handle of its own to the map, for a thread that outlives the borrow.
    ///
    /// [`SkipMap::writer_owned`] makes one. The entries that it returns borrow from it, so they
    /// have to be gone before the next insert.
    pub struct WriterOwned<
      K: ?Sized = [u8],
      V: ?Sized = [u8],
      C = keyway::Ascend,
      T: crate::Trailer = (),
    > {
      inner: crate::list::Owned<crate::typed::Adapter<K, C>, $mem, $versions, T>,
      _value: core::marker::PhantomData<fn(&V)>,
    }

    /// A batch that has its memory already, so that nothing can go wrong when it is inserted.
    ///
    /// [`SkipMap::reserve`] makes one. It can go to another thread. If it is dropped, the map is what
    /// it was, and the memory goes back, unless others have taken some behind it. Then it is lost,
    /// or a map with a [free list](crate::Options::with_freelist) keeps it for later entries.
    #[must_use = "the entries of a batch are in the map only after `insert`"]
    pub struct Reserved<'a, K: ?Sized, V: ?Sized, C, T: crate::Trailer, I>(
      crate::writer::Batch<'a, K, V, C, T, $mem, $versions, I>,
    );

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> SkipMap<K, V, C, T> {
      /// Returns a writer, for many inserts in a row from one thread.
      ///
      /// It has memory of its own and begins to look for each place where the last entry went. See
      /// [`Writer`].
      ///
      /// ```
      #[doc = concat!(" use ", $path, ";")]
      ///
      /// let map = SkipMap::<u64, str>::new(1 << 20).unwrap();
      /// let mut writer = map.writer();
      $(#[doc = concat!(" let ", stringify!($version), " = 1;")])?
      /// for id in 0..1000 {
      #[doc = concat!("   writer.insert(", $(stringify!($version), ", ",)? "id, \"a row\").unwrap();")]
      /// }
      /// assert_eq!(map.len(), 1000);
      /// ```
      #[inline]
      #[must_use]
      pub fn writer(&self) -> Writer<'_, K, V, C, T> {
        Writer {
          inner: crate::list::Borrowed::new(self.0.list()),
          _value: core::marker::PhantomData,
        }
      }

      /// Returns a writer with a handle of its own to the map, for a thread that outlives the
      /// borrow. See [`WriterOwned`].
      #[inline]
      #[must_use]
      pub fn writer_owned(&self) -> WriterOwned<K, V, C, T>
      where
        C: Clone,
      {
        WriterOwned {
          inner: crate::list::Owned::new(self.0.list().clone()),
          _value: core::marker::PhantomData,
        }
      }
    }

    impl<K, V, C, T> SkipMap<K, V, C, T>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
      T: crate::Trailer,
    {
      /// Reserves the memory for a batch of entries with trailers, so that inserting them cannot
      /// fail.
      ///
      /// Does what [`reserve`](Self::reserve) does in a map without trailers. An item has its trailer
      /// behind the value, a removal too.
      ///
      /// # Errors
      /// As `reserve`.
      pub fn reserve_with_trailer<'k, 'v, B>(
        &self,
        batch: B,
      ) -> Result<Reserved<'_, K, V, C, T, B::IntoIter>, crate::error::Error>
      where
        B: IntoIterator<Item = ($($number,)? K::View<'k>, Option<V::View<'v>>, T)>,
        B::IntoIter: Clone,
      {
        crate::writer::Batch::reserve(self.0.list(), batch.into_iter()).map(Reserved)
      }
    }

    impl<K, V, C> SkipMap<K, V, C, ()>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
    {
      /// Reserves the memory for a batch of entries, so that inserting them cannot fail.
      ///
      /// An item has what [`insert`](Self::insert) takes, in the same order. `None` instead of a
      /// value removes the key, as [`remove`](Self::remove) does. Of two items for the same entry the
      /// later one counts.
      ///
      /// The memory for the whole batch is taken in one piece, and each item is looked at. So
      /// whatever can go wrong goes wrong here, and a program can do something between the two steps
      /// that it cannot take back, such as writing a log:
      ///
      /// ```
      #[doc = concat!(" use ", $path, ";")]
      ///
      /// # fn write_log<T>(_: &T) -> Result<(), &'static str> { Ok(()) }
      /// let map = SkipMap::<str, u64>::new(4096).unwrap();
      $(#[doc = concat!(" let ", stringify!($version), " = 1;")])?
      #[doc = concat!(
        " let batch = [(", $(stringify!($version), ", ",)? "\"ada\", Some(36)), (",
        $(stringify!($version), ", ",)? "\"grace\", None)];"
      )]
      ///
      /// let reserved = map.reserve(batch).unwrap();
      /// write_log(&batch).unwrap();
      /// reserved.insert();
      ///
      $(#[doc = concat!(" let map = map.at(", stringify!($version), ");")])?
      /// assert_eq!(map.get("ada").unwrap().value(), 36);
      /// assert!(map.get("grace").is_none());
      /// ```
      ///
      /// Another thread can insert the batch, and this one can reserve the next in the meantime. If
      /// it is dropped instead, for example since the log could not be written, the map is what it
      /// was.
      ///
      /// The items are gone through more than once, so their iterator has to be one that can be
      /// cloned: that of an array, or `slice.iter().copied()`. The map keeps no copy of them and asks
      /// the global allocator for nothing.
      ///
      /// # Errors
      ///
      /// [`Error::Full`](crate::Error::Full) if the map does not have the memory in one piece at its
      /// end. It says how much the whole batch can need, and how much is left there. What a
      /// [free list](crate::Options::with_freelist) has is not counted, since it is in many pieces:
      /// only entries that come one by one get it. Otherwise the errors of `insert`, for an item that
      /// is too large or cannot be written. In each case the map is what it was.
      pub fn reserve<'k, 'v, B>(
        &self,
        batch: B,
      ) -> Result<Reserved<'_, K, V, C, (), B::IntoIter>, crate::error::Error>
      where
        B: IntoIterator<Item = ($($number,)? K::View<'k>, Option<V::View<'v>>)>,
        B::IntoIter: Clone,
      {
        crate::writer::Batch::reserve(self.0.list(), batch.into_iter()).map(Reserved)
      }
    }

    impl<'a, K, V, C, T> Writer<'a, K, V, C, T>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
      T: crate::Trailer,
    {
      /// Sets how many bytes the writer takes from the map at a time.
      ///
      /// Without this, they are 64 KiB, or a sixteenth of the map if that is less. The larger a
      /// chunk, the more seldom writers meet, and the more each of them can have left over. With 0,
      /// each entry takes its memory from the map by itself, and nothing is left over.
      #[must_use]
      pub fn with_chunk(self, bytes: u32) -> Self {
        Self {
          inner: self.inner.with_chunks(bytes),
          ..self
        }
      }

      crate::writer::define_writes!(with_trailer, 'a $(, $version)?);
    }

    impl<'a, K, V, C> Writer<'a, K, V, C, ()>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
    {
      crate::writer::define_writes!(without_trailer, 'a $(, $version)?);
    }

    impl<K, V, C, T> WriterOwned<K, V, C, T>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
      T: crate::Trailer,
    {
      /// Sets how many bytes the writer takes from the map at a time, as
      /// [`Writer::with_chunk`] does.
      #[must_use]
      pub fn with_chunk(self, bytes: u32) -> Self {
        Self {
          inner: self.inner.with_chunks(bytes),
          ..self
        }
      }

      crate::writer::define_writes!(with_trailer, '_ $(, $version)?);
    }

    impl<K, V, C> WriterOwned<K, V, C, ()>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
    {
      crate::writer::define_writes!(without_trailer, '_ $(, $version)?);
    }

    impl<K, V, C, T, I> Reserved<'_, K, V, C, T, I>
    where
      K: keyway::Stored + ?Sized,
      V: keyway::Stored + ?Sized,
      C: crate::KeyOrder<K>,
      T: crate::Trailer,
      I: Iterator,
      I::Item: crate::writer::Item<K, V, T>,
    {
      /// Inserts the entries of the batch, one after the other.
      ///
      /// Others can insert at the same time, other batches too. A reader can see the first entries
      /// before the last ones are there.
      ///
      /// # Panics
      ///
      /// If the comparator of the map panics. Then the items before the one that it was asked about
      /// are in the map, that one can be, and those behind it are not. The map stays whole.
      ///
      /// If the iterator gives other items than the first time, they can be too large for the
      /// memory, or not fit their types.
      pub fn insert(self) {
        self.0.insert();
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> core::fmt::Debug
      for Writer<'_, K, V, C, T>
    {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer").finish_non_exhaustive()
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> core::fmt::Debug
      for WriterOwned<K, V, C, T>
    {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned").finish_non_exhaustive()
      }
    }

    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer, I> core::fmt::Debug
      for Reserved<'_, K, V, C, T, I>
    {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Reserved").finish_non_exhaustive()
      }
    }
  };
}

pub(crate) use {define_writer, define_writes, snapshot};
