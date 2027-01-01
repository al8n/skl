#![deny(unsafe_code)]

use core::time::Duration;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::list::Trailer;

/// An expiration timestamp stored in front of each value as seconds since the Unix epoch.
///
/// An entry with `Expires::at(t)` is visible to readers while `now < t`, and counts as expired
/// once `now >= t`. The timestamp is encoded in eight little-endian bytes so the representation is
/// identical across architectures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
pub struct Expires(u64);

impl Expires {
  /// Creates an expiration at `seconds` since the Unix epoch.
  #[inline]
  #[must_use]
  pub const fn at(seconds: u64) -> Self {
    Self(seconds)
  }

  /// Creates an expiration at `now + duration`, rounded up to a whole second so an entry is
  /// visible for at least `duration` and for less than a second more, saturating at `u64::MAX`.
  #[inline]
  #[must_use]
  pub fn after(duration: Duration) -> Self {
    let end = SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .unwrap_or_default()
      .saturating_add(duration);
    Self(
      end
        .as_secs()
        .saturating_add(u64::from(end.subsec_nanos() != 0)),
    )
  }

  /// Creates the latest expiration there is, at `u64::MAX` seconds: an entry with it is valid at
  /// every reading below `u64::MAX`.
  #[inline]
  #[must_use]
  pub const fn never() -> Self {
    Self(u64::MAX)
  }

  /// Returns the expiration timestamp in seconds since the Unix epoch.
  #[inline]
  #[must_use]
  pub const fn seconds(self) -> u64 {
    self.0
  }
}

impl Trailer for Expires {
  const SIZE: usize = core::mem::size_of::<u64>();
  type Now = u64;

  #[inline]
  fn now() -> Self::Now {
    SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .unwrap_or_default()
      .as_secs()
  }

  #[inline]
  fn is_valid(&self, now: Self::Now) -> bool {
    now < self.0
  }

  #[inline]
  fn encode(&self, out: &mut [u8]) {
    out.copy_from_slice(&self.0.to_le_bytes());
  }

  #[inline]
  fn decode(bytes: &[u8]) -> Self {
    let raw: [u8; 8] = bytes
      .try_into()
      .expect("Expires trailer must be 8 bytes long");
    Self(u64::from_le_bytes(raw))
  }
}
