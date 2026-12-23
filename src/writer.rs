use core::num::NonZeroU32;

/// Computes the adaptive default `SubBump` refill chunk size for a `sync` writer.
///
/// Uses `capacity / 16` clamped to `[256 B, 64 KiB]`, amortizing atomic bump traffic on
/// large arenas while avoiding chunk starvation between concurrent writers on small arenas.
#[inline]
pub(crate) fn default_writer_chunk_size(capacity: usize) -> NonZeroU32 {
  let clamped = (capacity / 16).clamp(256, 65_536) as u32;
  NonZeroU32::new(clamped).expect("clamped chunk size is at least 256 bytes")
}

macro_rules! __writer_with_src {
  (sync, $self:ident, $list:ident, |$src:ident| $body:block) => {{
    let $src = &mut $self.sub;
    $body
  }};
  (unsync, $self:ident, $list:ident, |$src:ident| $body:block) => {{
    let mut __arena_src = crate::allocator::Sealed::arena(&$list.arena);
    let $src = &mut __arena_src;
    $body
  }};
}

macro_rules! __writer_methods_generic_unique {
  ($mode:ident, $entry_lt:lifetime) => {
    /// Upserts a new key-value pair, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert<'k>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height(height, key, value)
    }

    /// Upserts a new key-value pair at the given height, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_at_height<'k>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
          value.into(),
          true,
        )
      })
    }

    /// Upserts a new key with a value builder closure, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn insert_with_value_builder<'k, E>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_value_builder(height, key, value_builder)
    }

    /// Upserts a new key at the given height with a value builder closure, or updates the value if
    /// the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn insert_at_height_with_value_builder<'k, E>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert<'k>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height(height, key, value)
    }

    /// Inserts a new key-value pair at the given height if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height<'k>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
          value.into(),
          false,
        )
      })
    }

    /// Inserts a new key with a value builder closure if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_insert_with_value_builder<'k, E>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_value_builder(height, key, value_builder)
    }

    /// Inserts a new key at the given height with a value builder closure if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_insert_at_height_with_value_builder<'k, E>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
          value_builder,
          false,
        )
      })
    }

    /// Upserts a new key-value pair using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_with_builders<KE, VE>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_builders(height, key_builder, value_builder)
    }

    /// Upserts a new key-value pair at the given height using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_builders<KE, VE>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair using key and value builder closures if the key does not exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_builders<KE, VE>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_builders(height, key_builder, value_builder)
    }

    /// Inserts a new key-value pair at the given height using key and value builder closures if
    /// the key does not exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_builders<KE, VE>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
          value_builder,
          false,
        )
      })
    }

    /// Removes the key-value pair if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn remove<'k>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.remove_at_height(height, key)
    }

    /// Removes the key-value pair at the given height if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn remove_at_height<'k>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.compare_remove_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
          core::sync::atomic::Ordering::AcqRel,
          core::sync::atomic::Ordering::Relaxed,
        )
      })
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_remove<'k>(
      &mut self,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height(height, key)
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone at the given height.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_remove_at_height<'k>(
      &mut self,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key.data(),
        )
      })
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone using a key builder.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_with_builder<E>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height_with_builder(height, key_builder)
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone at the given height
    /// using a key builder.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height_with_builder<E>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
        )
      })
    }

    /// Sequentially upserts all `(key, value)` pairs from `entries` using non-transactional
    /// fail-fast semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_batch<'b, I, KI, VI>(
      &mut self,
      entries: I,
    ) -> Result<usize, among::Among<K::Error, V::Error, crate::error::Error>>
    where
      I: IntoIterator<Item = (KI, VI)>,
      KI: Into<dbutils::types::MaybeStructured<'b, K>>,
      VI: Into<dbutils::types::MaybeStructured<'b, V>>,
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let mut count = 0usize;
      for (key, value) in entries {
        self.insert(key, value)?;
        count += 1;
      }
      Ok(count)
    }
  };
}

macro_rules! __writer_methods_generic_mvcc {
  ($mode:ident, $entry_lt:lifetime) => {
    /// Upserts a new key-value pair at `version`, or updates the value if `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert<'k>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height(version, height, key, value)
    }

    /// Upserts a new key-value pair at `(version, height)`, or updates the value if `(key, version)`
    /// already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_at_height<'k>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key.data(),
          value.into(),
          true,
        )
      })
    }

    /// Upserts a new key at `version` with a value builder closure, or updates the value if
    /// `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn insert_with_value_builder<'k, E>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_value_builder(version, height, key, value_builder)
    }

    /// Upserts a new key at `(version, height)` with a value builder closure, or updates the value
    /// if `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn insert_at_height_with_value_builder<'k, E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key.data(),
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair at `version` if `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert<'k>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height(version, height, key, value)
    }

    /// Inserts a new key-value pair at `(version, height)` if `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height<'k>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value: impl Into<dbutils::types::MaybeStructured<'k, V>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, V::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key.data(),
          value.into(),
          false,
        )
      })
    }

    /// Inserts a new key at `version` with a value builder closure if `(key, version)` does not
    /// yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_insert_with_value_builder<'k, E>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_value_builder(version, height, key, value_builder)
    }

    /// Inserts a new key at `(version, height)` with a value builder closure if `(key, version)`
    /// does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_insert_at_height_with_value_builder<'k, E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<K::Error, E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key.data(),
          value_builder,
          false,
        )
      })
    }

    /// Upserts a new key-value pair at `version` using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_builders(version, height, key_builder, value_builder)
    }

    /// Upserts a new key-value pair at `(version, height)` using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair at `version` using key and value builder closures if
    /// `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_builders(version, height, key_builder, value_builder)
    }

    /// Inserts a new key-value pair at `(version, height)` using key and value builder closures if
    /// `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      among::Among<KE, VE, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
          value_builder,
          false,
        )
      })
    }

    /// Atomically removes `(key, version)` via CAS if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn compare_remove<'k>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      success: core::sync::atomic::Ordering,
      failure: core::sync::atomic::Ordering,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.compare_remove_at_height(version, height, key, success, failure)
    }

    /// Atomically removes `(key, version)` at `height` via CAS if it exists, or inserts a
    /// tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn compare_remove_at_height<'k>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
      success: core::sync::atomic::Ordering,
      failure: core::sync::atomic::Ordering,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.compare_remove_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key.data(),
          success,
          failure,
        )
      })
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_remove<'k>(
      &mut self,
      version: crate::Version,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height(version, height, key)
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// at the given height.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    #[allow(
      single_use_lifetimes,
      reason = "`'_` is not accepted inside argument-position `impl Trait`"
    )]
    pub fn get_or_remove_at_height<'k>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: impl Into<dbutils::types::MaybeStructured<'k, K>>,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<K::Error, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      let key = key.into();
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_source(src, &mut self.ins, version, height, key.data())
      })
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// using a key builder.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_with_builder<E>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height_with_builder(version, height, key_builder)
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// at the given height using a key builder.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height_with_builder<E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<
      Option<Entry<$entry_lt, K, V, crate::generic::Active, C>>,
      either::Either<E, crate::error::Error>,
    >
    where
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
        )
      })
    }

    /// Sequentially upserts all `(key, value)` pairs at `version` using non-transactional
    /// fail-fast semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_batch<'b, I, KI, VI>(
      &mut self,
      version: crate::Version,
      entries: I,
    ) -> Result<usize, among::Among<K::Error, V::Error, crate::error::Error>>
    where
      I: IntoIterator<Item = (KI, VI)>,
      KI: Into<dbutils::types::MaybeStructured<'b, K>>,
      VI: Into<dbutils::types::MaybeStructured<'b, V>>,
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let mut count = 0usize;
      for (key, value) in entries {
        self.insert(version, key, value)?;
        count += 1;
      }
      Ok(count)
    }

    /// Sequentially upserts all `(version, key, value)` triples using non-transactional fail-fast
    /// semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_versioned_batch<'b, I, KI, VI>(
      &mut self,
      entries: I,
    ) -> Result<usize, among::Among<K::Error, V::Error, crate::error::Error>>
    where
      I: IntoIterator<Item = (crate::Version, KI, VI)>,
      KI: Into<dbutils::types::MaybeStructured<'b, K>>,
      VI: Into<dbutils::types::MaybeStructured<'b, V>>,
      C: for<'c> dbutils::equivalentor::TypeRefComparator<'c, K>,
    {
      let mut count = 0usize;
      for (version, key, value) in entries {
        self.insert(version, key, value)?;
        count += 1;
      }
      Ok(count)
    }
  };
}

macro_rules! __writer_methods_dynamic_unique {
  ($mode:ident, $entry_lt:lifetime) => {
    /// Upserts a new key-value pair, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert(
      &mut self,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height(height, key, value)
    }

    /// Upserts a new key-value pair at the given height, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_at_height(
      &mut self,
      height: crate::Height,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
          value,
          true,
        )
      })
    }

    /// Upserts a new key with a value builder closure, or updates the value if the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_with_value_builder<E>(
      &mut self,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_value_builder(height, key, value_builder)
    }

    /// Upserts a new key at the given height with a value builder closure, or updates the value if
    /// the key already exists.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_value_builder<E>(
      &mut self,
      height: crate::Height,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert(
      &mut self,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height(height, key, value)
    }

    /// Inserts a new key-value pair at the given height if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height(
      &mut self,
      height: crate::Height,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
          value,
          false,
        )
      })
    }

    /// Inserts a new key with a value builder closure if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_value_builder<E>(
      &mut self,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_value_builder(height, key, value_builder)
    }

    /// Inserts a new key at the given height with a value builder closure if it does not yet exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_value_builder<E>(
      &mut self,
      height: crate::Height,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
          value_builder,
          false,
        )
      })
    }

    /// Upserts a new key-value pair using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_with_builders<KE, VE>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_builders(height, key_builder, value_builder)
    }

    /// Upserts a new key-value pair at the given height using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(old))` if the key already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_builders<KE, VE>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair using key and value builder closures if the key does not exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_builders<KE, VE>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_builders(height, key_builder, value_builder)
    }

    /// Inserts a new key-value pair at the given height using key and value builder closures if
    /// the key does not exist.
    ///
    /// - Returns `Ok(None)` if the key was newly inserted.
    /// - Returns `Ok(Some(existing))` if the key already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_builders<KE, VE>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
          value_builder,
          false,
        )
      })
    }

    /// Removes the key-value pair if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    pub fn remove(
      &mut self,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.remove_at_height(height, key)
    }

    /// Removes the key-value pair at the given height if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    pub fn remove_at_height(
      &mut self,
      height: crate::Height,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.compare_remove_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
          core::sync::atomic::Ordering::AcqRel,
          core::sync::atomic::Ordering::Relaxed,
        )
      })
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove(
      &mut self,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height(height, key)
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone at the given height.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height(
      &mut self,
      height: crate::Height,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key,
        )
      })
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone using a key builder.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_with_builder<E>(
      &mut self,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height_with_builder(height, key_builder)
    }

    /// Gets the existing active entry if present, otherwise inserts a tombstone at the given height
    /// using a key builder.
    ///
    /// - Returns `Ok(None)` if the key did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height_with_builder<E>(
      &mut self,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_builder_with_source(
          src,
          &mut self.ins,
          crate::MIN_VERSION,
          height,
          key_builder,
        )
      })
    }

    /// Sequentially upserts all `(key, value)` pairs from `entries` using non-transactional
    /// fail-fast semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_batch<I, KI, VI>(&mut self, entries: I) -> Result<usize, crate::error::Error>
    where
      I: IntoIterator<Item = (KI, VI)>,
      KI: AsRef<[u8]>,
      VI: AsRef<[u8]>,
      C: dbutils::equivalentor::BytesComparator,
    {
      let mut count = 0usize;
      for (key, value) in entries {
        self.insert(key.as_ref(), value.as_ref())?;
        count += 1;
      }
      Ok(count)
    }
  };
}

macro_rules! __writer_methods_dynamic_mvcc {
  ($mode:ident, $entry_lt:lifetime) => {
    /// Upserts a new key-value pair at `version`, or updates the value if `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert(
      &mut self,
      version: crate::Version,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height(version, height, key, value)
    }

    /// Upserts a new key-value pair at `(version, height)`, or updates the value if `(key, version)`
    /// already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_at_height(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key,
          value,
          true,
        )
      })
    }

    /// Upserts a new key at `version` with a value builder closure, or updates the value if
    /// `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_with_value_builder<E>(
      &mut self,
      version: crate::Version,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_value_builder(version, height, key, value_builder)
    }

    /// Upserts a new key at `(version, height)` with a value builder closure, or updates the value
    /// if `(key, version)` already exists.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_value_builder<E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair at `version` if `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert(
      &mut self,
      version: crate::Version,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height(version, height, key, value)
    }

    /// Inserts a new key-value pair at `(version, height)` if `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
      value: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key,
          value,
          false,
        )
      })
    }

    /// Inserts a new key at `version` with a value builder closure if `(key, version)` does not
    /// yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_value_builder<E>(
      &mut self,
      version: crate::Version,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_value_builder(version, height, key, value_builder)
    }

    /// Inserts a new key at `(version, height)` with a value builder closure if `(key, version)`
    /// does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_value_builder<E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_value_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key,
          value_builder,
          false,
        )
      })
    }

    /// Upserts a new key-value pair at `version` using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.insert_at_height_with_builders(version, height, key_builder, value_builder)
    }

    /// Upserts a new key-value pair at `(version, height)` using key and value builder closures.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(old))` if `(key, version)` already existed and its value was updated.
    #[inline]
    pub fn insert_at_height_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
          value_builder,
          true,
        )
      })
    }

    /// Inserts a new key-value pair at `version` using key and value builder closures if
    /// `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_insert_at_height_with_builders(version, height, key_builder, value_builder)
    }

    /// Inserts a new key-value pair at `(version, height)` using key and value builder closures if
    /// `(key, version)` does not yet exist.
    ///
    /// - Returns `Ok(None)` if `(key, version)` was newly inserted.
    /// - Returns `Ok(Some(existing))` if `(key, version)` already existed without modifying it.
    #[inline]
    pub fn get_or_insert_at_height_with_builders<KE, VE>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, KE>,
      >,
      value_builder: crate::ValueBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, VE>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, among::Among<KE, VE, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.insert_or_get_at_height_with_builders_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
          value_builder,
          false,
        )
      })
    }

    /// Atomically removes `(key, version)` via CAS if it exists, or inserts a tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    pub fn compare_remove(
      &mut self,
      version: crate::Version,
      key: &[u8],
      success: core::sync::atomic::Ordering,
      failure: core::sync::atomic::Ordering,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.compare_remove_at_height(version, height, key, success, failure)
    }

    /// Atomically removes `(key, version)` at `height` via CAS if it exists, or inserts a
    /// tombstone if absent.
    ///
    /// - Returns `Ok(None)` if the remove succeeded or the entry was already a tombstone.
    /// - Returns `Ok(Some(current))` if the entry was concurrently updated during the CAS.
    #[inline]
    pub fn compare_remove_at_height(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
      success: core::sync::atomic::Ordering,
      failure: core::sync::atomic::Ordering,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.compare_remove_at_height_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key,
          success,
          failure,
        )
      })
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove(
      &mut self,
      version: crate::Version,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height(version, height, key)
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// at the given height.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key: &[u8],
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, crate::error::Error>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_source(src, &mut self.ins, version, height, key)
      })
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// using a key builder.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_with_builder<E>(
      &mut self,
      version: crate::Version,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let height = self.map.0.random_height();
      self.get_or_remove_at_height_with_builder(version, height, key_builder)
    }

    /// Gets the existing active entry at `(key, version)` if present, otherwise inserts a tombstone
    /// at the given height using a key builder.
    ///
    /// - Returns `Ok(None)` if `(key, version)` did not exist or was already a tombstone.
    /// - Returns `Ok(Some(existing))` if an active entry already existed.
    #[inline]
    pub fn get_or_remove_at_height_with_builder<E>(
      &mut self,
      version: crate::Version,
      height: crate::Height,
      key_builder: crate::KeyBuilder<
        impl for<'v> FnOnce(&mut dbutils::buffer::VacantBuffer<'v>) -> Result<usize, E>,
      >,
    ) -> Result<Option<Entry<$entry_lt, crate::Active, C>>, either::Either<E, crate::error::Error>>
    where
      C: dbutils::equivalentor::BytesComparator,
    {
      let list = &self.map.0;
      __writer_with_src!($mode, self, list, |src| {
        list.get_or_remove_at_height_with_builder_with_source(
          src,
          &mut self.ins,
          version,
          height,
          key_builder,
        )
      })
    }

    /// Sequentially upserts all `(key, value)` pairs at `version` using non-transactional
    /// fail-fast semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_batch<I, KI, VI>(
      &mut self,
      version: crate::Version,
      entries: I,
    ) -> Result<usize, crate::error::Error>
    where
      I: IntoIterator<Item = (KI, VI)>,
      KI: AsRef<[u8]>,
      VI: AsRef<[u8]>,
      C: dbutils::equivalentor::BytesComparator,
    {
      let mut count = 0usize;
      for (key, value) in entries {
        self.insert(version, key.as_ref(), value.as_ref())?;
        count += 1;
      }
      Ok(count)
    }

    /// Sequentially upserts all `(version, key, value)` triples using non-transactional fail-fast
    /// semantics.
    ///
    /// On the first error, the failing entry's uncommitted reservation is rolled back cleanly with
    /// zero leaked bytes, already-published prefix entries remain visible in the [`SkipMap`], and
    /// the error is returned immediately. On completion, returns `Ok(count)` with the number of
    /// entries written.
    #[inline]
    pub fn insert_versioned_batch<I, KI, VI>(
      &mut self,
      entries: I,
    ) -> Result<usize, crate::error::Error>
    where
      I: IntoIterator<Item = (crate::Version, KI, VI)>,
      KI: AsRef<[u8]>,
      VI: AsRef<[u8]>,
      C: dbutils::equivalentor::BytesComparator,
    {
      let mut count = 0usize;
      for (version, key, value) in entries {
        self.insert(version, key.as_ref(), value.as_ref())?;
        count += 1;
      }
      Ok(count)
    }
  };
}

macro_rules! __define_generic_writer {
  (sync, $methods:ident) => {
    /// Borrowed per-writer handle backed by a local `SubBump` chunk and a persistent finger splice.
    ///
    /// Amortizes atomic bump allocations across sequential and batch writes while remaining
    /// `Send + !Sync + UnwindSafe`.
    pub struct Writer<'a, K: ?Sized, V: ?Sized, C = Ascend> {
      map: &'a SkipMap<K, V, C>,
      sub: rarena_allocator::offset::SubBump<'a, crate::sync::Arena>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for Writer<'_, K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C> Writer<'a, K, V, C> {
      /// Flushes any unused local `SubBump` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBump` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<K, V, C> {
        self.map
      }
    }

    impl<'a, K, V, C> Writer<'a, K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(sync, 'a);
    }

    /// Owned per-writer handle holding a cloned [`SkipMap`], a local `SubBumpOwned` chunk, and a
    /// persistent finger splice.
    ///
    /// Suitable for thread-local or worker-pool storage (`'static`, `Send + !Sync + UnwindSafe`).
    pub struct WriterOwned<K: ?Sized, V: ?Sized, C = Ascend> {
      // Field order ensures the sub-bump chunk flushes before the cloned map handle drops.
      sub: rarena_allocator::offset::SubBumpOwned<crate::sync::Arena>,
      map: SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for WriterOwned<K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<K: ?Sized, V: ?Sized, C> WriterOwned<K, V, C> {
      /// Flushes any unused local `SubBumpOwned` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBumpOwned` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<K, V, C> {
        &self.map
      }
    }

    impl<K, V, C> WriterOwned<K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(sync, '_);
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C> {
      /// Creates a borrowed [`Writer`] with an adaptive default `SubBump` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates a borrowed [`Writer`] using an explicit `SubBump` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let sub = rarena_allocator::offset::Allocator::sub_bump(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(Writer {
          map: self,
          sub,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an adaptive default
      /// `SubBumpOwned` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_owned_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an explicit
      /// `SubBumpOwned` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let sub = rarena_allocator::offset::Allocator::sub_bump_owned(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(WriterOwned {
          sub,
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }
    }
  };
  (unsync, $methods:ident) => {
    /// Borrowed single-threaded writer handle with a persistent finger splice and direct arena
    /// allocation.
    pub struct Writer<'a, K: ?Sized, V: ?Sized, C = Ascend> {
      map: &'a SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for Writer<'_, K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C> Writer<'a, K, V, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with `sync::Writer`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<K, V, C> {
        self.map
      }
    }

    impl<'a, K, V, C> Writer<'a, K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(unsync, 'a);
    }

    /// Owned single-threaded writer handle holding a cloned [`SkipMap`] and a persistent finger
    /// splice with direct arena allocation.
    pub struct WriterOwned<K: ?Sized, V: ?Sized, C = Ascend> {
      map: SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for WriterOwned<K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<K: ?Sized, V: ?Sized, C> WriterOwned<K, V, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with
      /// `sync::WriterOwned`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<K, V, C> {
        &self.map
      }
    }

    impl<K, V, C> WriterOwned<K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(unsync, '_);
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C> {
      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(Writer {
          map: self,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let _ = chunk_size;
        self.writer()
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(WriterOwned {
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let _ = chunk_size;
        self.writer_owned()
      }
    }
  };
}

macro_rules! __define_dynamic_writer {
  (sync, $methods:ident) => {
    /// Borrowed per-writer handle backed by a local `SubBump` chunk and a persistent finger splice.
    ///
    /// Amortizes atomic bump allocations across sequential and batch writes while remaining
    /// `Send + !Sync + UnwindSafe`.
    pub struct Writer<'a, C = Ascend> {
      map: &'a SkipMap<C>,
      sub: rarena_allocator::offset::SubBump<'a, crate::sync::Arena>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for Writer<'_, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, C> Writer<'a, C> {
      /// Flushes any unused local `SubBump` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBump` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<C> {
        self.map
      }

      $methods!(sync, 'a);
    }

    /// Owned per-writer handle holding a cloned [`SkipMap`], a local `SubBumpOwned` chunk, and a
    /// persistent finger splice.
    ///
    /// Suitable for thread-local or worker-pool storage (`'static`, `Send + !Sync + UnwindSafe`).
    pub struct WriterOwned<C = Ascend> {
      // Field order ensures the sub-bump chunk flushes before the cloned map handle drops.
      sub: rarena_allocator::offset::SubBumpOwned<crate::sync::Arena>,
      map: SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for WriterOwned<C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<C> WriterOwned<C> {
      /// Flushes any unused local `SubBumpOwned` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBumpOwned` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<C> {
        &self.map
      }

      $methods!(sync, '_);
    }

    impl<C> SkipMap<C> {
      /// Creates a borrowed [`Writer`] with an adaptive default `SubBump` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, C>, crate::error::Error> {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates a borrowed [`Writer`] using an explicit `SubBump` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, C>, crate::error::Error> {
        let sub = rarena_allocator::offset::Allocator::sub_bump(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(Writer {
          map: self,
          sub,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an adaptive default
      /// `SubBumpOwned` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_owned_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an explicit
      /// `SubBumpOwned` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let sub = rarena_allocator::offset::Allocator::sub_bump_owned(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(WriterOwned {
          sub,
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }
    }
  };
  (unsync, $methods:ident) => {
    /// Borrowed single-threaded writer handle with a persistent finger splice and direct arena
    /// allocation.
    pub struct Writer<'a, C = Ascend> {
      map: &'a SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for Writer<'_, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, C> Writer<'a, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with `sync::Writer`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<C> {
        self.map
      }

      $methods!(unsync, 'a);
    }

    /// Owned single-threaded writer handle holding a cloned [`SkipMap`] and a persistent finger
    /// splice with direct arena allocation.
    pub struct WriterOwned<C = Ascend> {
      map: SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for WriterOwned<C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<C> WriterOwned<C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with
      /// `sync::WriterOwned`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<C> {
        &self.map
      }

      $methods!(unsync, '_);
    }

    impl<C> SkipMap<C> {
      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, C>, crate::error::Error> {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(Writer {
          map: self,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, C>, crate::error::Error> {
        let _ = chunk_size;
        self.writer()
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(WriterOwned {
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let _ = chunk_size;
        self.writer_owned()
      }
    }
  };
}
