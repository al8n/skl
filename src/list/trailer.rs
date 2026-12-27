//! A fixed number of bytes in front of each value, including a removal.

pub(crate) trait Trailer: Copy {
  const SIZE: usize;
  type Now: Copy;

  fn now() -> Self::Now;
  fn is_valid(&self, now: Self::Now) -> bool;

  /// The slice has exactly `SIZE` bytes and no alignment requirement.
  fn encode(&self, out: &mut [u8]);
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
