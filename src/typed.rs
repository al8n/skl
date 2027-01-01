#![deny(unsafe_code)]

//! Typed keys, values, comparators, and query probes over the byte-level list.

use core::{cmp, convert::Infallible, marker::PhantomData};

use keyway::{Comparator, Direction, Equivalentor, Invalid, Out, Stored};
use rarena_allocator::segment::Error as ArenaError;

use crate::{
  error::Error,
  list::{self, Code, Key, Policy, Probe, PutError},
};

/// Decodes bytes that were validated when they entered the map.
#[inline]
pub(crate) fn decode<T: Stored + ?Sized>(bytes: &[u8]) -> T::View<'_> {
  match T::decode(bytes) {
    Ok(view) => view,
    Err(_) => unreachable!("bytes stored in the map were validated with Stored::decode"),
  }
}

/// Orders and equates decoded keys using a [`Comparator`].
///
/// Use `By(Natural)` for key types whose encoded bytes do not stand in their value order
/// (`Stored::ORDERED == false`), or `By(comparator)` for any custom ordering over decoded keys.
/// Because links cannot use byte codes under `By`, every step of a search decodes and asks `C`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct By<C>(pub C);

impl<K, Q, C: Equivalentor<K, Q>> Equivalentor<K, Q> for By<C> {
  #[inline]
  fn equivalent(&self, key: K, query: Q) -> bool {
    self.0.equivalent(key, query)
  }
}

impl<K, Q, C: Comparator<K, Q>> Comparator<K, Q> for By<C> {
  #[inline]
  fn compare(&self, key: K, query: Q) -> cmp::Ordering {
    self.0.compare(key, query)
  }
}

/// Orders keys by `O` (keeping its link codes or summary) and equates decoded keys for readers
/// using `E`.
///
/// Two keys that `E` considers equivalent must stand adjacent under `O`, and keys equal under `O`
/// must be equivalent under `E`. Inserts replace by `O`, while readers see the first entry of each
/// equivalence group under `E`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct With<O, E>(pub O, pub E);

impl<K, Q, O, E: Equivalentor<K, Q>> Equivalentor<K, Q> for With<O, E> {
  #[inline]
  fn equivalent(&self, key: K, query: Q) -> bool {
    self.1.equivalent(key, query)
  }
}

impl<K, Q, O: Comparator<K, Q>, E: Equivalentor<K, Q>> Comparator<K, Q> for With<O, E> {
  #[inline]
  fn compare(&self, key: K, query: Q) -> cmp::Ordering {
    self.0.compare(key, query)
  }
}

mod sealed {
  use core::cmp;

  use keyway::{Comparator, Direction, Equivalentor, Order, Stored};

  use super::{decode, By, With};

  pub trait OrderPolicy<K: ?Sized> {
    const DIRECTION: Option<Direction>;
    const COARSER: bool;

    #[inline]
    fn hint(&self, _key: &[u8]) -> u32 {
      0
    }

    fn compare_bytes(&self, key: &[u8], query: &[u8]) -> cmp::Ordering;

    fn equivalent_bytes(&self, key: &[u8], query: &[u8]) -> bool;
  }

  impl<K: ?Sized, O: Order> OrderPolicy<K> for O {
    const DIRECTION: Option<Direction> = O::BYTES;
    const COARSER: bool = false;

    #[inline]
    fn hint(&self, key: &[u8]) -> u32 {
      (self.summary(key) >> 32) as u32
    }

    #[inline]
    fn compare_bytes(&self, key: &[u8], query: &[u8]) -> cmp::Ordering {
      self.compare(key, query)
    }

    #[inline]
    fn equivalent_bytes(&self, key: &[u8], query: &[u8]) -> bool {
      self.equivalent(key, query)
    }
  }

  impl<K: Stored + ?Sized, O: Order, E: for<'a> Equivalentor<K::View<'a>>> OrderPolicy<K>
    for With<O, E>
  {
    const DIRECTION: Option<Direction> = O::BYTES;
    const COARSER: bool = true;

    #[inline]
    fn hint(&self, key: &[u8]) -> u32 {
      (self.0.summary(key) >> 32) as u32
    }

    #[inline]
    fn compare_bytes(&self, key: &[u8], query: &[u8]) -> cmp::Ordering {
      self.0.compare(key, query)
    }

    #[inline]
    fn equivalent_bytes(&self, key: &[u8], query: &[u8]) -> bool {
      self.1.equivalent(decode::<K>(key), decode::<K>(query))
    }
  }

  impl<K: Stored + ?Sized, C: for<'a> Comparator<K::View<'a>>> OrderPolicy<K> for By<C> {
    const DIRECTION: Option<Direction> = None;
    const COARSER: bool = true;

    #[inline]
    fn compare_bytes(&self, key: &[u8], query: &[u8]) -> cmp::Ordering {
      self.0.compare(decode::<K>(key), decode::<K>(query))
    }

    #[inline]
    fn equivalent_bytes(&self, key: &[u8], query: &[u8]) -> bool {
      self.0.equivalent(decode::<K>(key), decode::<K>(query))
    }
  }
}

/// An order accepted by a [`SkipMap`](crate::SkipMap) for keys of type `K`: any
/// [`Order`](keyway::Order), [`With`], or [`By`].
pub trait KeyOrder<K: ?Sized>: sealed::OrderPolicy<K> {}

impl<K: ?Sized, C: sealed::OrderPolicy<K>> KeyOrder<K> for C {}

/// Adapts a map order `C` over typed keys `K` to the byte-level [`Policy`].
pub(crate) struct Adapter<K: ?Sized, C> {
  comparator: C,
  _key: PhantomData<fn(&K)>,
}

impl<K: ?Sized, C> Adapter<K, C> {
  #[inline]
  pub(crate) const fn new(comparator: C) -> Self {
    Self {
      comparator,
      _key: PhantomData,
    }
  }

  #[inline]
  pub(crate) const fn inner(&self) -> &C {
    &self.comparator
  }
}

impl<K: ?Sized, C: Clone> Clone for Adapter<K, C> {
  #[inline]
  fn clone(&self) -> Self {
    Self {
      comparator: self.comparator.clone(),
      _key: PhantomData,
    }
  }
}

impl<K: ?Sized, C: Copy> Copy for Adapter<K, C> {}

impl<'a, K: ?Sized, C: KeyOrder<K>> Equivalentor<&'a [u8]> for Adapter<K, C> {
  #[inline]
  fn equivalent(&self, key: &'a [u8], query: &'a [u8]) -> bool {
    self.comparator.equivalent_bytes(key, query)
  }
}

impl<'a, K: ?Sized, C: KeyOrder<K>> Comparator<&'a [u8]> for Adapter<K, C> {
  #[inline]
  fn compare(&self, key: &'a [u8], query: &'a [u8]) -> cmp::Ordering {
    self.comparator.compare_bytes(key, query)
  }
}

impl<K: ?Sized, C: KeyOrder<K>> Policy for Adapter<K, C> {
  const DIRECTION: Option<Direction> = C::DIRECTION;
  const COARSER: bool = C::COARSER;

  #[inline]
  fn hint(&self, key: &[u8]) -> u32 {
    self.comparator.hint(key)
  }
}

const INLINE_BYTES: usize = 64;

/// Encoded key bytes owned by a range iterator so the range does not borrow temporary bounds.
#[derive(Clone)]
pub(crate) enum Bytes {
  Inline { buf: [u8; INLINE_BYTES], len: u8 },
  Heap(std::boxed::Box<[u8]>),
}

impl Bytes {
  #[inline]
  pub(crate) fn from_slice(bytes: &[u8]) -> Self {
    if bytes.len() <= INLINE_BYTES {
      let mut buf = [0u8; INLINE_BYTES];
      buf[..bytes.len()].copy_from_slice(bytes);
      Self::Inline {
        buf,
        len: bytes.len() as u8,
      }
    } else {
      Self::Heap(bytes.into())
    }
  }

  #[inline]
  pub(crate) fn from_view<K: Stored + ?Sized>(view: &K::View<'_>) -> Result<Self, Invalid> {
    keyway::with_bytes::<K, _>(view, Self::from_slice)
  }

  #[inline]
  pub(crate) fn as_slice(&self) -> &[u8] {
    match self {
      Self::Inline { buf, len } => &buf[..*len as usize],
      Self::Heap(bytes) => bytes,
    }
  }
}

/// A probe backed by owned encoded key bytes.
pub(crate) struct BytesProbe<'a, K: ?Sized, C> {
  bytes: Bytes,
  order: &'a Adapter<K, C>,
}

impl<'a, K: ?Sized, C> BytesProbe<'a, K, C> {
  #[inline]
  pub(crate) const fn new(bytes: Bytes, order: &'a Adapter<K, C>) -> Self {
    Self { bytes, order }
  }
}

impl<K: ?Sized, C> Clone for BytesProbe<'_, K, C> {
  #[inline]
  fn clone(&self) -> Self {
    Self {
      bytes: self.bytes.clone(),
      order: self.order,
    }
  }
}

impl<K: ?Sized, C: KeyOrder<K>> Probe for BytesProbe<'_, K, C> {
  #[inline(always)]
  fn code(&self, shared: u32) -> Code {
    Key::new(self.bytes.as_slice(), self.order).code(shared)
  }

  #[inline(always)]
  fn compare(&self, key: &[u8], known: u32) -> (cmp::Ordering, u32) {
    Key::new(self.bytes.as_slice(), self.order).compare(key, known)
  }

  #[inline(always)]
  fn same(&self, key: &[u8]) -> bool {
    Key::new(self.bytes.as_slice(), self.order).same(key)
  }
}

/// A probe that decodes each visited key and compares it against a query `Q` via `C`.
pub(crate) struct QueryProbe<'a, K: ?Sized, C, Q> {
  comparator: &'a C,
  query: Q,
  _key: PhantomData<fn(&K)>,
}

impl<'a, K: ?Sized, C, Q> QueryProbe<'a, K, C, Q> {
  #[inline]
  pub(crate) const fn new(comparator: &'a C, query: Q) -> Self {
    Self {
      comparator,
      query,
      _key: PhantomData,
    }
  }
}

impl<K: ?Sized, C, Q: Clone> Clone for QueryProbe<'_, K, C, Q> {
  #[inline]
  fn clone(&self) -> Self {
    Self {
      comparator: self.comparator,
      query: self.query.clone(),
      _key: PhantomData,
    }
  }
}

impl<K: ?Sized, C, Q: Copy> Copy for QueryProbe<'_, K, C, Q> {}

impl<K: Stored + ?Sized, C, Q: Copy> Probe for QueryProbe<'_, K, C, Q>
where
  C: for<'a> Comparator<K::View<'a>, Q>,
{
  const CODED: bool = false;

  #[inline(always)]
  fn code(&self, _shared: u32) -> Code {
    Code::END
  }

  #[inline(always)]
  fn compare(&self, key: &[u8], _known: u32) -> (cmp::Ordering, u32) {
    (self.comparator.compare(decode::<K>(key), self.query), 0)
  }

  #[inline(always)]
  fn same(&self, key: &[u8]) -> bool {
    self.comparator.equivalent(decode::<K>(key), self.query)
  }
}

/// Wraps a value writer so the written bytes are validated with `V::decode` before commit.
#[inline]
pub(crate) fn checked_write<V: Stored + ?Sized, F>(
  size: usize,
  write: F,
) -> list::Write<impl FnOnce(Out<'_>) -> Result<(), Invalid>>
where
  F: FnOnce(Out<'_>) -> Result<(), Invalid>,
{
  list::Write {
    size,
    write: move |mut out: Out<'_>| {
      write(out.part())?;
      V::decode(out.written())?;
      Ok(())
    },
  }
}

/// Converts arena space exhaustion into [`Error::Full`].
#[inline]
pub(crate) fn map_error(err: Error) -> Error {
  match err {
    Error::Arena(ArenaError::InsufficientSpace {
      requested,
      available,
    }) => Error::Full {
      needs: requested as usize,
      left: available as usize,
    },
    other => other,
  }
}

/// Converts a `List::put` error with infallible key source and a fallible value source.
#[inline]
pub(crate) fn map_put_value_error<VE: Into<Error>>(err: PutError<Infallible, VE, Error>) -> Error {
  match err {
    PutError::Key(never) => match never {},
    PutError::Value(e) => e.into(),
    PutError::List(e) => map_error(e),
  }
}

/// Converts a `List::put` error whose key and value sources are both infallible.
#[inline]
pub(crate) fn map_put_bytes_error(err: PutError<Infallible, Infallible, Error>) -> Error {
  match err {
    PutError::Key(never) | PutError::Value(never) => match never {},
    PutError::List(e) => map_error(e),
  }
}
