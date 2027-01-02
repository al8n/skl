#![deny(unsafe_code)]

//! What all four maps have for files: see [`Builder::map_mut`](crate::Builder::map_mut).

/// Defines them for the `SkipMap` of the module.
macro_rules! define_file {
  () => {
    impl<K: ?Sized, V: ?Sized, C, T: crate::Trailer> SkipMap<K, V, C, T> {
      /// Looks at every entry and every link between them, and says whether the map is whole.
      ///
      /// This is for a file that is not trusted. It reads nothing outside of the map, and it comes to
      /// an end, whatever is in the file. If it returns `Ok`, the map can be read. Then the
      /// [`State`](crate::State) says whether anything has changed since the last flush.
      ///
      /// There are two things that it does not find:
      ///
      /// - **Bytes that are not what they were,** if they are still a value, or a key in its place. So
      ///   it does not prove that a loss of power has done no harm.
      /// - **Entries that share their bytes.** No program makes them by accident, but a file can be
      ///   made so with intent. They do no harm until somebody writes. So open a file that is not
      ///   trusted for reading only.
      ///
      /// It looks at each entry as often as the entry is high, which is about twice. While another
      /// thread writes, it can find damage where there is none.
      ///
      /// # Errors
      /// The first damage that it comes to.
      pub fn check(&self) -> Result<crate::State, crate::error::Damage>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        self.0.check()
      }

      /// Takes the whole map to the disk, and returns when it is there.
      ///
      /// The file then says that it has everything, and the next one who opens it is told so:
      /// [`Found::Flushed`](crate::Found::Flushed). The first change after this takes that back.
      ///
      /// **Call it when nobody writes to the map.** What is written meanwhile can be on the disk
      /// afterwards or not, and then the file mostly says that something is missing. It does not if a
      /// thread stands still in the middle of an insert as long as all of this takes. To find that
      /// out, every insert would have to report to all others, and it would be slower for it.
      ///
      /// There is nothing to do for a map without a file, and for one that was opened for reading.
      ///
      /// # Errors
      /// [`Error::IO`](crate::Error::IO) if the system cannot write the file. Then nobody knows how
      /// much of it is on the disk.
      #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
      #[cfg_attr(docsrs, doc(cfg(all(feature = "memmap", not(target_family = "wasm")))))]
      pub fn flush(&self) -> Result<(), crate::error::Error> {
        Ok(self.0.list().flush()?)
      }

      /// Returns one of two numbers that belong to whoever uses the map.
      ///
      /// The map keeps them and does nothing with them. In a new map both are 0. They are in the file
      /// as the entries are, so a program can note here how much of its log the map already has:
      ///
      /// - Who sees a new number also sees everything that was inserted before it was set.
      /// - After a [`flush`](Self::flush), the file has the numbers that stand here.
      ///
      /// # Panics
      /// If `index` is not 0 or 1.
      #[inline]
      #[must_use]
      pub fn user_word(&self, index: usize) -> u64 {
        self.0.list().user_word(index)
      }

      /// Sets one of the two numbers that [`user_word`](Self::user_word) returns.
      ///
      /// # Errors
      /// If the map was opened for reading only.
      ///
      /// # Panics
      /// If `index` is not 0 or 1.
      #[inline]
      pub fn set_user_word(&self, index: usize, value: u64) -> Result<(), crate::error::Error> {
        self.0.list().set_user_word(index, value)
      }

      /// # Safety
      /// As for [`Builder::map`](crate::Builder::map) and
      /// [`Builder::map_mut`](crate::Builder::map_mut).
      #[cfg(all(feature = "memmap", not(target_family = "wasm")))]
      #[allow(unsafe_code, reason = "the caller vouches for the file")]
      pub(crate) unsafe fn open_with_options(
        options: crate::options::Options,
        comparator: C,
        path: &std::path::Path,
        writing: bool,
      ) -> Result<(Self, crate::Found), crate::error::Error>
      where
        K: keyway::Stored,
        V: keyway::Stored,
        C: crate::KeyOrder<K>,
      {
        crate::map::RawMap::open(options, comparator, path, writing)
          .map(|(map, found)| (Self(map), found))
      }
    }
  };
}

pub(crate) use define_file;
