use core::sync::atomic::Ordering;

use among::Among;
use dbutils::{
  buffer::VacantBuffer,
  equivalentor::TypeRefComparator,
  types::{MaybeStructured, Type},
};
use either::Either;

use crate::{
  allocator::{no_value, slice_value, AllocSource, Node, ValueInput},
  error::Error,
  KeyBuilder, ValueBuilder,
};

use super::{
  super::{Inserter, Key, RefCounter},
  Active, Allocator, EntryRef, Height, SkipList, Version,
};

impl<K, V, C, A, R> SkipList<K, V, C, A, R>
where
  K: ?Sized + Type + 'static,
  V: ?Sized + Type + 'static,
  A: Allocator,
  R: RefCounter,
{
  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn insert_or_get_at_height_with_source<'a, 'c, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key: Either<&'c K, &'c [u8]>,
    value: MaybeStructured<'_, V>,
    upsert: bool,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, V::Error, Error>>
  where
    'a: 'c,
    C: TypeRefComparator<'c, K>,
    S: AllocSource<A::Allocator>,
  {
    let key: Key<'_, '_, K, A> = Key::from_either(false, key);
    let klen = key.encoded_len();

    let res = match value.data() {
      Either::Left(v) => match v.as_encoded() {
        Some(raw) => {
          self
            .validate(height, klen, raw.len())
            .map_err(Among::Right)?;
          self.update_with_source(
            src,
            version,
            height.into(),
            key,
            Some(slice_value::<V::Error>(raw)),
            Ordering::Relaxed,
            Ordering::Relaxed,
            ins,
            upsert,
          )
        }
        None => {
          let vlen = v.encoded_len();
          self.validate(height, klen, vlen).map_err(Among::Right)?;
          self.update_with_source(
            src,
            version,
            height.into(),
            key,
            Some(ValueInput::Builder {
              max_size: vlen as u32,
              fill: |buf: &mut VacantBuffer<'a>| v.encode_to_buffer(buf),
            }),
            Ordering::Relaxed,
            Ordering::Relaxed,
            ins,
            upsert,
          )
        }
      },
      Either::Right(raw) => {
        self
          .validate(height, klen, raw.len())
          .map_err(Among::Right)?;
        self.update_with_source(
          src,
          version,
          height.into(),
          key,
          Some(slice_value::<V::Error>(raw)),
          Ordering::Relaxed,
          Ordering::Relaxed,
          ins,
          upsert,
        )
      }
    };

    res.map(|old| {
      old.expect_left("insert must get InsertOk").and_then(|old| {
        if old.tombstone() {
          None
        } else {
          Some(old.into_active())
        }
      })
    })
  }

  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn insert_or_get_at_height_with_value_builder_with_source<'a, 'c, E, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key: Either<&'c K, &'c [u8]>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>>,
    upsert: bool,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, E, Error>>
  where
    'a: 'c,
    C: TypeRefComparator<'c, K>,
    S: AllocSource<A::Allocator>,
  {
    let key: Key<'_, '_, K, A> = Key::from_either(false, key);
    self
      .validate(height, key.encoded_len(), value_builder.size())
      .map_err(Among::Right)?;

    let (val_size, vf) = value_builder.into_components();

    self
      .update_with_source(
        src,
        version,
        height.into(),
        key,
        Some(ValueInput::Builder {
          max_size: val_size as u32,
          fill: vf,
        }),
        Ordering::Relaxed,
        Ordering::Relaxed,
        ins,
        upsert,
      )
      .map(|old| {
        old.expect_left("insert must get InsertOk").and_then(|old| {
          if old.tombstone() {
            None
          } else {
            Some(old.into_active())
          }
        })
      })
  }

  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn insert_or_get_at_height_with_builders_with_source<'a, KE, VE, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key_builder: KeyBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, KE>>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, VE>>,
    upsert: bool,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<KE, VE, Error>>
  where
    C: TypeRefComparator<'a, K>,
    S: AllocSource<A::Allocator>,
  {
    self
      .validate(height, key_builder.size(), value_builder.size())
      .map_err(Among::Right)?;

    let (key_size, key) = key_builder.into_components();
    let vk = self
      .arena
      .fetch_vacant_key(src, key_size as u32, key)
      .map_err(Among::from_either_to_left_right)?;

    let (val_size, vf) = value_builder.into_components();

    self
      .update_with_source(
        src,
        version,
        height.into(),
        Key::Vacant(vk),
        Some(ValueInput::Builder {
          max_size: val_size as u32,
          fill: vf,
        }),
        Ordering::Relaxed,
        Ordering::Relaxed,
        ins,
        upsert,
      )
      .map(|old| {
        old.expect_left("insert must get InsertOk").and_then(|old| {
          if old.tombstone() {
            None
          } else {
            Some(old.into_active())
          }
        })
      })
      .map_err(|e| match e {
        Among::Left(_) => unreachable!(),
        Among::Right(e) => Among::Right(e),
        Among::Middle(e) => Among::Middle(e),
      })
  }

  #[inline]
  #[allow(clippy::too_many_arguments)]
  pub(crate) fn compare_remove_at_height_with_source<'a, 'c, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key: Either<&'c K, &'c [u8]>,
    success: Ordering,
    failure: Ordering,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<K::Error, Error>>
  where
    'a: 'c,
    C: TypeRefComparator<'c, K>,
    S: AllocSource<A::Allocator>,
  {
    let key: Key<'_, '_, K, A> = Key::from_either(true, key);
    self
      .validate(height, key.encoded_len(), 0)
      .map_err(Either::Right)?;

    self
      .update_with_source(
        src,
        version,
        height.into(),
        key,
        no_value::<V::Error>(),
        success,
        failure,
        ins,
        true,
      )
      .map(|res| match res {
        Either::Left(_) => None,
        Either::Right(res) => match res {
          Ok(old) => {
            if old.tombstone() {
              None
            } else {
              Some(old.into_active())
            }
          }
          Err(current) => {
            if current.tombstone() {
              None
            } else {
              Some(current.into_active())
            }
          }
        },
      })
      .map_err(Among::into_left_right)
  }

  #[inline]
  pub(crate) fn get_or_remove_at_height_with_source<'a, 'c, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key: Either<&'c K, &'c [u8]>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<K::Error, Error>>
  where
    'a: 'c,
    C: TypeRefComparator<'c, K>,
    S: AllocSource<A::Allocator>,
  {
    let key: Key<'_, '_, K, A> = Key::from_either(true, key);
    self
      .validate(height, key.encoded_len(), 0)
      .map_err(Either::Right)?;

    self
      .update_with_source(
        src,
        version,
        height.into(),
        key,
        no_value::<V::Error>(),
        Ordering::Relaxed,
        Ordering::Relaxed,
        ins,
        false,
      )
      .map(|res| match res {
        Either::Left(old) => match old {
          Some(old) => {
            if old.tombstone() {
              None
            } else {
              Some(old.into_active())
            }
          }
          None => None,
        },
        _ => unreachable!("get_or_remove does not use CAS, so it must return `Either::Left`"),
      })
      .map_err(Among::into_left_right)
  }

  #[inline]
  pub(crate) fn get_or_remove_at_height_with_builder_with_source<'a, E, S>(
    &'a self,
    src: &mut S,
    ins: &mut Inserter<'_, <A::Node as Node>::Pointer>,
    version: Version,
    height: Height,
    key_builder: KeyBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<E, Error>>
  where
    C: TypeRefComparator<'a, K>,
    S: AllocSource<A::Allocator>,
  {
    self
      .validate(height, key_builder.size(), 0)
      .map_err(Either::Right)?;

    let (key_size, key) = key_builder.into_components();
    let vk = self.arena.fetch_vacant_key(src, key_size as u32, key)?;
    self
      .update_with_source(
        src,
        version,
        height.into(),
        Key::RemoveVacant(vk),
        no_value::<V::Error>(),
        Ordering::Relaxed,
        Ordering::Relaxed,
        ins,
        false,
      )
      .map(|res| match res {
        Either::Left(old) => match old {
          Some(old) => {
            if old.tombstone() {
              None
            } else {
              Some(old.into_active())
            }
          }
          None => None,
        },
        _ => unreachable!("get_or_remove does not use CAS, so it must return `Either::Left`"),
      })
      .map_err(|e| match e {
        Among::Right(e) => Either::Right(e),
        _ => unreachable!(),
      })
  }

  /// Upserts a new key-value pair if it does not yet exist, if the key with the given version already exists, it will update the value.
  /// Unlike [`get_or_insert`](SkipList::get_or_insert), this method will update the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)` if the key was successfully inserted.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists and the value is successfully updated.
  #[inline]
  pub fn insert<'a, 'b: 'a>(
    &'a self,
    version: Version,
    key: impl Into<MaybeStructured<'b, K>>,
    value: impl Into<MaybeStructured<'b, V>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, V::Error, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    self.insert_at_height(version, self.random_height(), key, value)
  }

  /// Upserts a new key-value pair at the given height if it does not yet exist, if the key with the given version already exists, it will update the value.
  /// Unlike [`get_or_insert_at_height`](SkipList::get_or_insert_at_height), this method will update the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)` if the key was successfully inserted.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists and the value is successfully updated.
  pub fn insert_at_height<'a, 'b: 'a>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
    value: impl Into<MaybeStructured<'b, V>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, V::Error, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.insert_or_get_at_height_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key.data(),
      value.into(),
      true,
    )
  }

  /// Upserts a new key if it does not yet exist, if the key with the given version already exists, it will update the value.
  /// Unlike [`get_or_insert_at_height_with_value_builder`](SkipList::get_or_insert_at_height_with_value_builder), this method will update the value if the key with the given version already exists.
  ///
  /// This method is useful when you want to insert a key and you know the value size but you do not have the value
  /// at this moment.
  ///
  /// A placeholder will be inserted first, then you will get an [`VacantBuffer`],
  /// and you must fill the buffer with bytes later in the closure.
  ///
  /// - Returns `Ok(None)` if the key was successfully inserted.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists and the value is successfully updated.
  #[allow(single_use_lifetimes)]
  pub fn insert_at_height_with_value_builder<'a, 'b: 'a, E>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, E, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.insert_or_get_at_height_with_value_builder_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key.data(),
      value_builder,
      true,
    )
  }

  /// Inserts a new key-value pair at height if it does not yet exist.
  ///
  /// Unlike [`insert_at_height`](SkipList::insert_at_height), this method will not update the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)` if the key was successfully get_or_inserted.
  /// - Returns `Ok(Some(_))` if the key with the given version already exists.
  pub fn get_or_insert_at_height<'a, 'b: 'a>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
    value: impl Into<MaybeStructured<'b, V>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, V::Error, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.insert_or_get_at_height_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key.data(),
      value.into(),
      false,
    )
  }

  /// Inserts a new key if it does not yet exist.
  ///
  /// Unlike [`insert_at_height_with_value_builder`](SkipList::insert_at_height_with_value_builder), this method will not update the value if the key with the given version already exists.
  ///
  /// This method is useful when you want to get_or_insert a key and you know the value size but you do not have the value
  /// at this moment.
  ///
  /// A placeholder will be inserted first, then you will get an [`VacantBuffer`],
  /// and you must fill the buffer with bytes later in the closure.
  ///
  /// - Returns `Ok(None)` if the key was successfully get_or_inserted.
  /// - Returns `Ok(Some(_))` if the key with the given version already exists.
  #[allow(single_use_lifetimes)]
  pub fn get_or_insert_at_height_with_value_builder<'a, 'b: 'a, E>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<K::Error, E, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.insert_or_get_at_height_with_value_builder_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key.data(),
      value_builder,
      false,
    )
  }

  /// Upserts a new key if it does not yet exist, if the key with the given version already exists, it will update the value.
  /// Unlike [`get_or_insert_with_builders`](SkipList::get_or_insert_with_builders), this method will update the value if the key with the given version already exists.
  ///
  /// This method is useful when you want to insert a key and you know the key size and value size but you do not have the key and value
  /// at this moment.
  ///
  /// A placeholder will be inserted first, then you will get an [`VacantBuffer`],
  /// and you must fill the buffer with bytes later in the closure.
  ///
  /// - Returns `Ok(None)` if the key was successfully inserted.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists and the value is successfully updated.
  #[allow(single_use_lifetimes)]
  pub fn insert_at_height_with_builders<'a, 'b: 'a, KE, VE>(
    &'a self,
    version: Version,
    height: Height,
    key_builder: KeyBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, KE>>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, VE>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<KE, VE, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    self.insert_or_get_at_height_with_builders_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key_builder,
      value_builder,
      true,
    )
  }

  /// Inserts a new key if it does not yet exist.
  ///
  /// Unlike [`insert_at_height_with_builders`](SkipList::insert_at_height_with_builders), this method will not update the value if the key with the given version already exists.
  ///
  /// This method is useful when you want to get_or_insert a key and you know the value size but you do not have the value
  /// at this moment.
  ///
  /// A placeholder will be inserted first, then you will get an [`VacantBuffer`],
  /// and you must fill the buffer with bytes later in the closure.
  pub fn get_or_insert_at_height_with_builders<'a, KE, VE>(
    &'a self,
    version: Version,
    height: Height,
    key_builder: KeyBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, KE>>,
    value_builder: ValueBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, VE>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Among<KE, VE, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    self.insert_or_get_at_height_with_builders_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key_builder,
      value_builder,
      false,
    )
  }

  /// Removes the key-value pair if it exists. A CAS operation will be used to ensure the operation is atomic.
  ///
  /// Unlike [`get_or_remove_at_height`](SkipList::get_or_remove_at_height), this method will remove the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)`:
  ///   - if the remove operation is successful or the key is marked in remove status by other threads.
  /// - Returns `Ok(Some(current))` if the key with the given version already exists
  ///   and the entry is not successfully removed because of an update on this entry happens in another thread.
  #[allow(single_use_lifetimes)]
  pub fn compare_remove_at_height<'a, 'b: 'a>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
    success: Ordering,
    failure: Ordering,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<K::Error, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.compare_remove_at_height_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key.data(),
      success,
      failure,
    )
  }

  /// Gets or removes the key-value pair if it exists.
  /// Unlike [`compare_remove_at_height`](SkipList::compare_remove_at_height), this method will not remove the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)` if the key does not exist.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists.
  #[allow(single_use_lifetimes)]
  pub fn get_or_remove_at_height<'a, 'b: 'a>(
    &'a self,
    version: Version,
    height: Height,
    key: impl Into<MaybeStructured<'b, K>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<K::Error, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    let key = key.into();
    self.get_or_remove_at_height_with_source(&mut src, &mut ins, version, height, key.data())
  }

  /// Gets or removes the key-value pair if it exists.
  /// Unlike [`compare_remove_at_height`](SkipList::compare_remove_at_height), this method will not remove the value if the key with the given version already exists.
  ///
  /// - Returns `Ok(None)` if the key does not exist.
  /// - Returns `Ok(Some(old))` if the key with the given version already exists.
  ///
  /// This method is useful when you want to get_or_remove a key and you know the key size but you do not have the key
  /// at this moment.
  ///
  /// A placeholder will be inserted first, then you will get an [`VacantBuffer`],
  /// and you must fill the buffer with bytes later in the closure.
  #[allow(single_use_lifetimes)]
  pub fn get_or_remove_at_height_with_builder<'a, 'b: 'a, E>(
    &'a self,
    version: Version,
    height: Height,
    key_builder: KeyBuilder<impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>>,
  ) -> Result<Option<EntryRef<'a, K, V, Active, C, A, R>>, Either<E, Error>>
  where
    C: TypeRefComparator<'a, K>,
  {
    let mut src = self.arena.arena();
    let mut ins = Inserter::default();
    self.get_or_remove_at_height_with_builder_with_source(
      &mut src,
      &mut ins,
      version,
      height,
      key_builder,
    )
  }
}
