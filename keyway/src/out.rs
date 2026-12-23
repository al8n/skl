//! Where bytes are written that are not initialised yet.

use core::{fmt, mem::MaybeUninit};

/// What a type answers for a view that it cannot write, and for bytes that are not its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invalid(&'static str);

impl Invalid {
  /// `why` ends the sentence "This is no valid value: ...".
  #[inline]
  pub const fn new(why: &'static str) -> Self {
    Self(why)
  }
}

impl fmt::Display for Invalid {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.0)
  }
}

impl core::error::Error for Invalid {}

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
impl From<Invalid> for std::io::Error {
  fn from(invalid: Invalid) -> Self {
    Self::new(std::io::ErrorKind::InvalidData, invalid)
  }
}

/// Lets `write` fill `buffer` from its start, and returns the bytes that it has written.
///
/// **They are initialised, whatever `write` does.** An [`Out`] counts what goes through it, and
/// `write` can neither change the count nor make another `Out` for this one's memory. So this is how
/// a store takes bytes from code that it does not know:
///
/// ```
/// use keyway::{Invalid, fill};
///
/// let mut value = Vec::<u8>::with_capacity(16);
/// let len = fill(value.spare_capacity_mut(), |mut out| out.put(b"abc"))?.len();
/// // SAFETY: `fill` returned them.
/// unsafe { value.set_len(len) };
/// assert_eq!(value, b"abc");
/// # Ok::<_, Invalid>(())
/// ```
///
/// Fails if `write` fails, and if it had more to write than there was room for.
#[inline]
pub fn fill<E: From<Invalid>>(
  buffer: &mut [MaybeUninit<u8>],
  write: impl FnOnce(Out<'_>) -> Result<(), E>,
) -> Result<&mut [u8], E> {
  let mut state = State {
    len: 0,
    full: false,
  };
  write(Out {
    buffer: &mut *buffer,
    state: &mut state,
  })?;
  if state.full {
    return Err(FULL.into());
  }
  // SAFETY: Only this module changes `len`, and only after it has written that many bytes to the
  // start of the buffer that the state came with.
  Ok(unsafe { buffer[..state.len].assume_init_mut() })
}

const FULL: Invalid = Invalid::new("it is longer than the size that was given for it");

#[derive(Debug)]
struct State {
  /// How many bytes are written.
  len: usize,
  /// Whether there was no room for some.
  full: bool,
}

/// Where the bytes of a key or of a value go, one piece behind the other.
///
/// Only [`fill`] makes one. It is passed on by value: a part of a value gets
/// [`reborrow`](Self::reborrow).
#[derive(Debug)]
pub struct Out<'a> {
  buffer: &'a mut [MaybeUninit<u8>],
  state: &'a mut State,
}

impl Out<'_> {
  /// Writes `bytes` behind what is there.
  ///
  /// Fails if there is no room for all of them, and writes none then. The one who gave the buffer
  /// learns it in any case.
  #[inline]
  pub fn put(&mut self, bytes: &[u8]) -> Result<(), Invalid> {
    self.next(bytes.len())?.write_copy_of_slice(bytes);
    self.state.len += bytes.len();
    Ok(())
  }

  /// Writes `len` zeros and returns them, for something that fills a `&mut [u8]`.
  ///
  /// Fails as [`put`](Self::put) does.
  #[inline]
  pub fn zeros(&mut self, len: usize) -> Result<&mut [u8], Invalid> {
    self.next(len)?.fill(MaybeUninit::new(0));
    let start = self.state.len;
    self.state.len += len;
    Ok(&mut self.written()[start..])
  }

  /// Returns what is written so far, to change it.
  #[inline]
  pub fn written(&mut self) -> &mut [u8] {
    // SAFETY: As in `fill`.
    unsafe { self.buffer[..self.state.len].assume_init_mut() }
  }

  /// Returns how many bytes there is still room for.
  #[inline]
  pub fn room(&self) -> usize {
    self.buffer.len() - self.state.len
  }

  /// The same place again, for something that writes a part.
  #[inline]
  pub fn reborrow(&mut self) -> Out<'_> {
    Out {
      buffer: &mut *self.buffer,
      state: &mut *self.state,
    }
  }

  /// Returns the next `len` bytes, which are not written yet.
  #[inline]
  fn next(&mut self, len: usize) -> Result<&mut [MaybeUninit<u8>], Invalid> {
    match self.buffer[self.state.len..].get_mut(..len) {
      Some(next) => Ok(next),
      None => {
        self.state.full = true;
        Err(FULL)
      }
    }
  }
}

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
impl std::io::Write for Out<'_> {
  /// Writes all of `bytes` or fails.
  #[inline]
  fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
    match self.put(bytes) {
      Ok(()) => Ok(bytes.len()),
      Err(full) => Err(std::io::Error::new(std::io::ErrorKind::WriteZero, full)),
    }
  }

  #[inline]
  fn flush(&mut self) -> std::io::Result<()> {
    Ok(())
  }
}
