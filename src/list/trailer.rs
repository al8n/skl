//! A fixed number of bytes in front of each value, including a removal.

/// What a map stores in front of each value, including a removal.
///
/// The trailer is written and read as raw bytes without alignment so that files stay portable
/// across targets. For `()`, the size is zero and every entry is valid.
pub trait Trailer: Copy {
  /// The number of bytes stored for each value and removal, always the same.
  const SIZE: usize;

  /// What the trailer needs to decide whether an entry is valid: a clock reading, or `()`.
  type Now: Copy;

  /// Returns the current reading.
  ///
  /// Lookups and walks use it unless `valid_at` gives them another one. The three writes with a
  /// trailer (`insert_with_trailer`, `get_or_insert_with_trailer` and `remove_with_trailer`) use
  /// it to tell whether the entry that stands there is valid, and they take no other reading.
  ///
  /// Because this method takes no receiver, a custom clock in a `no_std` environment uses static
  /// state.
  fn now() -> Self::Now;

  /// Returns whether a reader at `now` sees the entry.
  ///
  /// An entry that is not valid counts as removed and hides older versions of the same key.
  fn is_valid(&self, now: Self::Now) -> bool;

  /// Writes the trailer into `out`, which has length [`SIZE`](Self::SIZE) and no alignment
  /// requirement.
  fn encode(&self, out: &mut [u8]);

  /// Decodes a trailer from `bytes`, which has length [`SIZE`](Self::SIZE).
  ///
  /// Every sequence of `SIZE` bytes is a trailer: a map in a file can hold arbitrary bytes there,
  /// so an implementation must accept whatever comes without panicking.
  fn decode(bytes: &[u8]) -> Self;
}

impl Trailer for () {
  const SIZE: usize = 0;
  type Now = ();

  #[inline(always)]
  fn now() {}

  #[inline(always)]
  fn is_valid(&self, (): ()) -> bool {
    true
  }

  #[inline(always)]
  fn encode(&self, _: &mut [u8]) {}

  #[inline(always)]
  fn decode(_: &[u8]) {}
}
