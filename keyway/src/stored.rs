//! How the type of a key or a value becomes bytes, and what the bytes are read as.

use core::{cmp::Ordering, fmt, marker::PhantomData, mem::MaybeUninit};

use crate::{Invalid, Order, Out, fill};

/// A type that stands for bytes in a store: `str`, `u64`, or one of your own.
///
/// A map from `str` to `u64` takes and returns [`View`](Self::View)s: a `&str` and a `u64`. **What
/// goes in is what comes out,** and nothing is copied that does not have to be. So `map.get("abc")`
/// works on a map of `String` too, whose views are `&str` as well.
///
/// The type is only a name for its views and their bytes. If a type is not yours, make a name:
///
/// ```
/// use keyway::{Invalid, Out, Stored};
///
/// /// A user of an application: the application first, then the name.
/// struct User;
///
/// impl Stored for User {
///   type View<'a> = (u32, &'a str);
///   // The number has always four bytes, so the bytes stand in the order of the pairs.
///   const ORDERED: bool = true;
///
///   fn size((_, name): &(u32, &str)) -> usize {
///     4 + name.len()
///   }
///
///   fn encode((app, name): &(u32, &str), mut out: Out<'_>) -> Result<(), Invalid> {
///     out.put(&app.to_be_bytes())?;
///     out.put(name.as_bytes())
///   }
///
///   fn decode(bytes: &[u8]) -> Result<(u32, &str), Invalid> {
///     let (app, name) = bytes.split_first_chunk().ok_or(Invalid::new("no number in front"))?;
///     Ok((u32::from_be_bytes(*app), str::decode(name)?))
///   }
/// }
/// ```
///
/// # The contract
///
/// A view has one encoding, always the same, and views that are not equal have different ones:
/// a key is looked for by its bytes. `decode` takes what `encode` has written, and gives that view.
///
/// A type that breaks its contract is not found, or read as something else.
/// [`check::stored`](crate::check::stored) looks for such mistakes.
pub trait Stored {
  /// What the bytes are read as and written from. It can borrow them.
  type View<'a>;

  /// Whether the encodings stand in the same order as the views. Then the order of the bytes,
  /// [`Ascend`](crate::Ascend), is the one that a user of this type expects.
  ///
  /// It is so for all types of this crate. For another one there is [`Natural`].
  const ORDERED: bool = false;

  /// Returns how many bytes the view has, or a number that is not smaller.
  fn size(view: &Self::View<'_>) -> usize;

  /// Writes the bytes of the view.
  ///
  /// Fails if the view cannot be written. If it has more bytes than `size` says, `out` fails.
  fn encode(view: &Self::View<'_>, out: Out<'_>) -> Result<(), Invalid>;

  /// Reads a view. The bytes can come from anywhere.
  fn decode(bytes: &[u8]) -> Result<Self::View<'_>, Invalid>;

  /// Returns the encoding, if the view has it in memory already. Then nobody has to write it to
  /// look for a key.
  #[inline]
  fn as_bytes<'v>(view: &'v Self::View<'_>) -> Option<&'v [u8]> {
    let _ = view;
    None
  }

  /// Reads a view of bytes that were checked when they came in.
  ///
  /// Another implementation than this one may leave the check out. It must be sound for all bytes
  /// that the `decode` beside it takes.
  ///
  /// # Safety
  /// [`decode`](Self::decode) has returned `Ok` for these bytes.
  ///
  /// # Panics
  /// If it has not, and the implementation notices it.
  #[inline]
  unsafe fn decode_unchecked(bytes: &[u8]) -> Self::View<'_> {
    match Self::decode(bytes) {
      Ok(view) => view,
      Err(invalid) => panic!("bytes that were taken before are no valid value: {invalid}"),
    }
  }
}

/// Calls `f` with the encoding of a view, for example to look for a key.
///
/// A view that has no bytes yet is written to the stack, or to the heap if it has more than 256.
/// Without `std` and `alloc` a longer one is refused.
#[inline]
pub fn with_bytes<K: Stored + ?Sized, R>(
  view: &K::View<'_>,
  f: impl FnOnce(&[u8]) -> R,
) -> Result<R, Invalid> {
  if let Some(bytes) = K::as_bytes(view) {
    return Ok(f(bytes));
  }
  let size = K::size(view);
  let mut short = [MaybeUninit::uninit(); 256];
  if let Some(buffer) = short.get_mut(..size) {
    return Ok(f(fill(buffer, |out| K::encode(view, out))?));
  }
  #[cfg(any(feature = "std", feature = "alloc"))]
  {
    let mut long = std::vec::Vec::new();
    long.try_reserve_exact(size).map_err(|_| TOO_LONG)?;
    let buffer = long.spare_capacity_mut();
    Ok(f(fill(buffer, |out| K::encode(view, out))?))
  }
  #[cfg(not(any(feature = "std", feature = "alloc")))]
  {
    Err(TOO_LONG)
  }
}

const TOO_LONG: Invalid = Invalid::new("there is no memory for its size");

/// The order of the views of `K`, for a type whose bytes do not have it.
///
/// It reads both keys for each comparison, and links and indexes know nothing about them. An
/// encoding that is [`ORDERED`](Stored::ORDERED) is much faster.
pub struct Natural<K: ?Sized> {
  name: &'static str,
  of: PhantomData<fn(&K)>,
}

impl<K: ?Sized> Natural<K> {
  /// `name` is what files call this order: see [`Order::name`].
  #[inline]
  pub const fn new(name: &'static str) -> Self {
    Self {
      name,
      of: PhantomData,
    }
  }
}

impl<K: ?Sized> Clone for Natural<K> {
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}

impl<K: ?Sized> Copy for Natural<K> {}

impl<K: ?Sized> fmt::Debug for Natural<K> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_tuple("Natural").field(&self.name).finish()
  }
}

impl<K: Stored + ?Sized> Order for Natural<K>
where
  for<'a> K::View<'a>: Ord,
{
  #[inline]
  fn name(&self) -> &str {
    self.name
  }

  /// Bytes that are no view stand behind all that are one.
  #[inline]
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    let side = match (K::decode(a), K::decode(b)) {
      (Ok(a), Ok(b)) => a.cmp(&b),
      (Ok(_), Err(_)) => Ordering::Less,
      (Err(_), Ok(_)) => Ordering::Greater,
      (Err(_), Err(_)) => Ordering::Equal,
    };
    // Two views can be equal although their bytes differ. Two keys cannot.
    side.then_with(|| a.cmp(b))
  }
}

impl Stored for [u8] {
  type View<'a> = &'a [u8];
  const ORDERED: bool = true;

  #[inline]
  fn size(view: &&[u8]) -> usize {
    view.len()
  }

  #[inline]
  fn encode(view: &&[u8], mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(view)
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Result<&[u8], Invalid> {
    Ok(bytes)
  }

  #[inline]
  fn as_bytes<'v>(view: &'v &[u8]) -> Option<&'v [u8]> {
    Some(view)
  }

  #[inline]
  unsafe fn decode_unchecked(bytes: &[u8]) -> &[u8] {
    bytes
  }
}

impl Stored for str {
  type View<'a> = &'a str;
  const ORDERED: bool = true;

  #[inline]
  fn size(view: &&str) -> usize {
    view.len()
  }

  #[inline]
  fn encode(view: &&str, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(view.as_bytes())
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Result<&str, Invalid> {
    core::str::from_utf8(bytes).map_err(|_| Invalid::new("no UTF-8"))
  }

  #[inline]
  fn as_bytes<'v>(view: &'v &str) -> Option<&'v [u8]> {
    Some(view.as_bytes())
  }

  #[inline]
  unsafe fn decode_unchecked(bytes: &[u8]) -> &str {
    // SAFETY: `decode` takes only UTF-8, and it has taken these bytes.
    unsafe { core::str::from_utf8_unchecked(bytes) }
  }
}

impl<const N: usize> Stored for [u8; N] {
  type View<'a> = &'a [u8; N];
  const ORDERED: bool = true;

  #[inline]
  fn size(_: &&[u8; N]) -> usize {
    N
  }

  #[inline]
  fn encode(view: &&[u8; N], mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(*view)
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Result<&[u8; N], Invalid> {
    bytes.try_into().map_err(|_| LENGTH)
  }

  #[inline]
  fn as_bytes<'v>(view: &'v &[u8; N]) -> Option<&'v [u8]> {
    Some(*view)
  }
}

const LENGTH: Invalid = Invalid::new("it has not the length of its type");

/// Nothing, for a map that is a set.
impl Stored for () {
  type View<'a> = ();
  const ORDERED: bool = true;

  #[inline]
  fn size((): &()) -> usize {
    0
  }

  #[inline]
  fn encode((): &(), _: Out<'_>) -> Result<(), Invalid> {
    Ok(())
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Result<(), Invalid> {
    if bytes.is_empty() {
      Ok(())
    } else {
      Err(LENGTH)
    }
  }
}

impl Stored for bool {
  type View<'a> = bool;
  const ORDERED: bool = true;

  #[inline]
  fn size(_: &bool) -> usize {
    1
  }

  #[inline]
  fn encode(view: &bool, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(&[u8::from(*view)])
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Result<bool, Invalid> {
    match bytes {
      [0] => Ok(false),
      [1] => Ok(true),
      _ => Err(Invalid::new("no 0 and no 1")),
    }
  }
}

/// Numbers are written with the highest byte first, after something has been done to their bits, so
/// that the bytes stand in the order of the numbers.
macro_rules! numbers {
  ($($number:ty: |$view:ident| $to:expr, |$bits:ident: $unsigned:ty| $from:expr;)+) => {$(
    impl Stored for $number {
      type View<'a> = $number;
      const ORDERED: bool = true;

      #[inline]
      fn size(_: &$number) -> usize {
        size_of::<$number>()
      }

      #[inline]
      fn encode($view: &$number, mut out: Out<'_>) -> Result<(), Invalid> {
        let bits: $unsigned = $to;
        out.put(&bits.to_be_bytes())
      }

      #[inline]
      fn decode(bytes: &[u8]) -> Result<$number, Invalid> {
        let bytes = bytes.try_into().map_err(|_| LENGTH)?;
        let $bits = <$unsigned>::from_be_bytes(bytes);
        Ok($from)
      }
    }
  )+};
}

numbers! {
  u8: |view| *view, |bits: u8| bits;
  u16: |view| *view, |bits: u16| bits;
  u32: |view| *view, |bits: u32| bits;
  u64: |view| *view, |bits: u64| bits;
  u128: |view| *view, |bits: u128| bits;
  // The negative numbers come first.
  i8: |view| view.cast_unsigned() ^ (1 << 7), |bits: u8| (bits ^ (1 << 7)).cast_signed();
  i16: |view| view.cast_unsigned() ^ (1 << 15), |bits: u16| (bits ^ (1 << 15)).cast_signed();
  i32: |view| view.cast_unsigned() ^ (1 << 31), |bits: u32| (bits ^ (1 << 31)).cast_signed();
  i64: |view| view.cast_unsigned() ^ (1 << 63), |bits: u64| (bits ^ (1 << 63)).cast_signed();
  i128: |view| view.cast_unsigned() ^ (1 << 127), |bits: u128| (bits ^ (1 << 127)).cast_signed();
  // The order of `total_cmp`: of two negative numbers the one with the larger bits comes first.
  f32: |view| turn_f32(view.to_bits()), |bits: u32| f32::from_bits(turn_back_f32(bits));
  f64: |view| turn_f64(view.to_bits()), |bits: u64| f64::from_bits(turn_back_f64(bits));
}

#[inline]
const fn turn_f32(bits: u32) -> u32 {
  if bits >> 31 == 1 {
    !bits
  } else {
    bits | (1 << 31)
  }
}

#[inline]
const fn turn_back_f32(bits: u32) -> u32 {
  if bits >> 31 == 1 {
    bits & !(1 << 31)
  } else {
    !bits
  }
}

#[inline]
const fn turn_f64(bits: u64) -> u64 {
  if bits >> 63 == 1 {
    !bits
  } else {
    bits | (1 << 63)
  }
}

#[inline]
const fn turn_back_f64(bits: u64) -> u64 {
  if bits >> 63 == 1 {
    bits & !(1 << 63)
  } else {
    !bits
  }
}

/// `String` and `Vec<u8>` are other names for `str` and `[u8]`.
#[cfg(any(feature = "std", feature = "alloc"))]
macro_rules! same_as {
  ($($owned:ty: $borrowed:ty;)+) => {$(
    #[cfg_attr(docsrs, doc(cfg(any(feature = "std", feature = "alloc"))))]
    impl Stored for $owned {
      type View<'a> = &'a $borrowed;
      const ORDERED: bool = <$borrowed>::ORDERED;

      #[inline]
      fn size(view: &&$borrowed) -> usize {
        <$borrowed as Stored>::size(view)
      }

      #[inline]
      fn encode(view: &&$borrowed, out: Out<'_>) -> Result<(), Invalid> {
        <$borrowed as Stored>::encode(view, out)
      }

      #[inline]
      fn decode(bytes: &[u8]) -> Result<&$borrowed, Invalid> {
        <$borrowed as Stored>::decode(bytes)
      }

      #[inline]
      fn as_bytes<'v>(view: &'v &$borrowed) -> Option<&'v [u8]> {
        <$borrowed as Stored>::as_bytes(view)
      }

      #[inline]
      unsafe fn decode_unchecked(bytes: &[u8]) -> &$borrowed {
        // SAFETY: The caller answers for the same, and `decode` is the same.
        unsafe { <$borrowed as Stored>::decode_unchecked(bytes) }
      }
    }
  )+};
}

#[cfg(any(feature = "std", feature = "alloc"))]
same_as! {
  std::string::String: str;
  std::vec::Vec<u8>: [u8];
}
