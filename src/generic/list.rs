#[inline]
fn compare_key<'c, K, C>(cmp: &C, this: Either<&'c [u8], &K>, other: &'c [u8]) -> cmp::Ordering
where
  K: ?Sized + Type,
  C: TypeRefComparator<'c, K>,
{
  match this {
    Either::Right(key) => cmp.compare_ref(key, &ty_ref::<K>(other)),
    Either::Left(key) => cmp.compare_refs(&ty_ref::<K>(key), &ty_ref::<K>(other)),
  }
}

pub(crate) enum Key<'a, 'c, K: ?Sized, A: Allocator> {
  Structured(&'c K),
  Occupied(&'c [u8]),
  Vacant(VacantKeyGuard<'a, A>),
  Pointer { arena: &'a A, offset: u32, len: u32 },
  RemoveStructured(&'c K),
  Remove(&'c [u8]),
  RemoveVacant(VacantKeyGuard<'a, A>),
  RemovePointer { arena: &'a A, offset: u32, len: u32 },
}

impl<'a, 'c, K: ?Sized + Type, A: Allocator> Key<'a, 'c, K, A> {
  #[inline]
  pub(crate) fn from_either(remove: bool, src: Either<&'c K, &'c [u8]>) -> Self {
    match src {
      Either::Left(k) => {
        if remove {
          k.as_encoded()
            .map_or_else(|| Self::RemoveStructured(k), Self::Remove)
        } else {
          k.as_encoded()
            .map_or_else(|| Self::Structured(k), Self::Occupied)
        }
      }
      Either::Right(k) => {
        if remove {
          Self::Remove(k)
        } else {
          Self::Occupied(k)
        }
      }
    }
  }

  /// Returns the number of key bytes this key writes into the arena.
  ///
  /// Pre-encoded keys report the length of the slice actually copied, never
  /// `Type::encoded_len`, so size validation always covers the stored bytes.
  #[inline]
  pub(crate) fn encoded_len(&self) -> usize {
    match self {
      Self::Structured(k) | Self::RemoveStructured(k) => K::encoded_len(k),
      Self::Occupied(raw) | Self::Remove(raw) => raw.len(),
      Self::Vacant(guard) | Self::RemoveVacant(guard) => guard.span().len as usize,
      Self::Pointer { len, .. } | Self::RemovePointer { len, .. } => *len as usize,
    }
  }

  /// Returns a comparable key view at lifetime `'c` (`'a: 'c`).
  ///
  /// # Safety
  /// The caller must keep `self` alive (not drop any contained `VacantKeyGuard`) for the
  /// entire time the returned slice is read.
  #[inline]
  unsafe fn as_slice_for(&self) -> Either<&'c [u8], &'c K>
  where
    'a: 'c,
  {
    match self {
      Self::Structured(k) | Self::RemoveStructured(k) => Either::Right(*k),
      Self::Occupied(key) | Self::Remove(key) => Either::Left(*key),
      Self::Vacant(guard) | Self::RemoveVacant(guard) => {
        Either::Left(guard.as_bytes_arena_lifetime())
      }
      Self::Pointer { arena, offset, len } | Self::RemovePointer { arena, offset, len } => {
        Either::Left(arena.get_bytes(*offset as usize, *len as usize))
      }
    }
  }
}

impl<K: ?Sized, A: Allocator> Key<'_, '_, K, A> {
  /// Returns `true` if the key is a remove operation.
  #[inline]
  pub(crate) fn is_remove(&self) -> bool {
    matches!(
      self,
      Self::RemoveStructured(_)
        | Self::Remove(_)
        | Self::RemoveVacant(_)
        | Self::RemovePointer { .. }
    )
  }
}

impl<'a, K: ?Sized, A: Allocator> Key<'a, '_, K, A> {
  #[inline]
  const fn pointer(arena: &'a A, pointer: Pointer) -> Self {
    Self::Pointer {
      arena,
      offset: pointer.offset,
      len: pointer.size,
    }
  }

  #[inline]
  const fn remove_pointer(arena: &'a A, pointer: Pointer) -> Self {
    Self::RemovePointer {
      arena,
      offset: pointer.offset,
      len: pointer.size,
    }
  }
}
