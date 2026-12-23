//! How damage is found.

/// Computes checksums of what a log or a table has written.
///
/// One that is wrong refuses what is whole, or takes what is damaged. What stands in a file is not
/// to be trusted with a safety argument, whatever its checksum says.
pub trait Checksum {
  /// The bytes of a checksum, as a file has them: an array as long as they are, `[u8; 4]` for 32
  /// bits.
  type Sum: AsRef<[u8]> + Copy + Eq;

  /// What a file calls this checksum, in 1 to 255 bytes.
  fn name(&self) -> &str;

  /// Returns the checksum of `parts`, as if they stood one behind the other.
  fn sum(&self, parts: &[&[u8]]) -> Self::Sum;

  /// Returns whether `sum` is the checksum of `parts`.
  #[inline]
  fn is_sum(&self, sum: &[u8], parts: &[&[u8]]) -> bool {
    self.sum(parts).as_ref() == sum
  }
}

impl<C: Checksum> Checksum for &C {
  type Sum = C::Sum;

  #[inline]
  fn name(&self) -> &str {
    C::name(self)
  }

  #[inline]
  fn sum(&self, parts: &[&[u8]]) -> C::Sum {
    C::sum(self, parts)
  }
}

/// CRC-32C, the checksum of iSCSI, ext4, LevelDB and RocksDB: 32 bits, the lowest byte first.
///
/// Processors with SSE 4.2 and ARMv8 with its CRC instructions compute it themselves, eight bytes
/// at a time. Without `std` nobody can ask the processor, so there it depends on the target
/// features of the build. All others take a table, which is about ten times slower.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Crc32c;

impl Checksum for Crc32c {
  type Sum = [u8; 4];

  #[inline]
  fn name(&self) -> &str {
    "crc32c"
  }

  #[inline]
  fn sum(&self, parts: &[&[u8]]) -> [u8; 4] {
    let mut crc = !0;
    for part in parts {
      crc = go_on(crc, part);
    }
    (!crc).to_le_bytes()
  }
}

#[inline]
fn go_on(crc: u32, bytes: &[u8]) -> u32 {
  #[cfg(all(any(target_arch = "x86_64", target_arch = "aarch64"), not(miri)))]
  if processor::can() {
    // SAFETY: The processor has the instructions.
    return unsafe { processor::go_on(crc, bytes) };
  }
  with_table(crc, bytes)
}

#[cfg(all(target_arch = "x86_64", not(miri)))]
mod processor {
  use core::arch::x86_64::{_mm_crc32_u8, _mm_crc32_u64};

  #[inline]
  pub(super) fn can() -> bool {
    #[cfg(feature = "std")]
    {
      std::arch::is_x86_feature_detected!("sse4.2")
    }
    #[cfg(not(feature = "std"))]
    {
      cfg!(target_feature = "sse4.2")
    }
  }

  #[target_feature(enable = "sse4.2")]
  pub(super) fn go_on(crc: u32, bytes: &[u8]) -> u32 {
    let (words, rest) = bytes.as_chunks::<8>();
    let mut crc = u64::from(crc);
    for word in words {
      crc = _mm_crc32_u64(crc, u64::from_le_bytes(*word));
    }
    let mut crc = crc as u32;
    for byte in rest {
      crc = _mm_crc32_u8(crc, *byte);
    }
    crc
  }
}

#[cfg(all(target_arch = "aarch64", not(miri)))]
mod processor {
  use core::arch::aarch64::{__crc32cb, __crc32cd};

  #[inline]
  pub(super) fn can() -> bool {
    #[cfg(feature = "std")]
    {
      std::arch::is_aarch64_feature_detected!("crc")
    }
    #[cfg(not(feature = "std"))]
    {
      cfg!(target_feature = "crc")
    }
  }

  #[target_feature(enable = "crc")]
  pub(super) fn go_on(mut crc: u32, bytes: &[u8]) -> u32 {
    let (words, rest) = bytes.as_chunks::<8>();
    for word in words {
      crc = __crc32cd(crc, u64::from_le_bytes(*word));
    }
    for byte in rest {
      crc = __crc32cb(crc, *byte);
    }
    crc
  }
}

fn with_table(crc: u32, bytes: &[u8]) -> u32 {
  bytes.iter().fold(crc, |crc, byte| {
    TABLE[usize::from(crc as u8 ^ byte)] ^ (crc >> 8)
  })
}

/// What one byte does to a checksum.
static TABLE: [u32; 256] = {
  let mut table = [0; 256];
  let mut byte = 0;
  while byte < 256 {
    let mut crc = byte as u32;
    let mut bit = 0;
    while bit < 8 {
      // The polynomial of Castagnoli, its bits turned round.
      crc = if crc & 1 == 1 {
        (crc >> 1) ^ 0x82f6_3b78
      } else {
        crc >> 1
      };
      bit += 1;
    }
    table[byte] = crc;
    byte += 1;
  }
  table
};

#[cfg(test)]
mod tests {
  use super::{Checksum, Crc32c, go_on, with_table};

  /// The examples of RFC 3720, B.4, and the one that all catalogues have.
  #[test]
  fn it_is_the_checksum_of_the_standard() {
    let up: [u8; 32] = core::array::from_fn(|i| i as u8);
    let down: [u8; 32] = core::array::from_fn(|i| 31 - i as u8);
    let known: [(&[u8], u32); 6] = [
      (b"", 0),
      (b"123456789", 0xe306_9283),
      (&[0; 32], 0x8a91_36aa),
      (&[0xff; 32], 0x62a8_ab43),
      (&up, 0x46dd_794e),
      (&down, 0x113f_db5c),
    ];
    for (bytes, sum) in known {
      assert_eq!(Crc32c.sum(&[bytes]), sum.to_le_bytes(), "{bytes:x?}");
      assert_eq!(!with_table(!0, bytes), sum, "{bytes:x?}");
    }
  }

  #[test]
  fn parts_are_one_piece() {
    let bytes: [u8; 100] = core::array::from_fn(|i| (i * 37) as u8);
    let whole = Crc32c.sum(&[&bytes]);
    for i in 0..bytes.len() {
      let (a, b) = bytes.split_at(i);
      assert_eq!(Crc32c.sum(&[a, b]), whole);
      assert_eq!(Crc32c.sum(&[a, &[], b]), whole);
      assert_eq!(go_on(7, a), with_table(7, a));
    }
    assert!(Crc32c.is_sum(&whole, &[&bytes]));
    assert!(!Crc32c.is_sum(&whole[..3], &[&bytes]));
  }
}
