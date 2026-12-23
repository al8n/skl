//! A filter: a Bloom filter that has the bits of a key in one line of the cache.
//!
//! It knows no order, only bytes. It may do so, because two keys are equal only if they have the
//! same bytes. With an order that takes `AB` and `ab` for one key, a filter that was given `AB`
//! would say that there is no `ab`, and a reader would miss it.

/// Which keys a table can have.
#[derive(Debug)]
pub struct Filter {
  lines: Vec<[u64; 8]>,
}

impl Filter {
  /// Makes a filter with ten bits for each key.
  pub fn new<'k>(keys: impl ExactSizeIterator<Item = &'k [u8]>) -> Self {
    let mut lines = vec![[0; 8]; (keys.len() * 10).div_ceil(512).max(1)];
    for key in keys {
      let (line, bits) = place(key, lines.len());
      for (word, bit) in lines[line].iter_mut().zip(bits) {
        *word |= bit;
      }
    }
    Self { lines }
  }

  /// Returns `false` if the filter was not given this key. If it returns `true`, somebody has to
  /// look.
  pub fn can_have(&self, key: &[u8]) -> bool {
    let (line, bits) = place(key, self.lines.len());
    let words = self.lines[line].iter();
    words.zip(bits).all(|(word, bit)| word & bit != 0)
  }
}

/// The line of a key, and its bit in each of the eight words there.
fn place(key: &[u8], lines: usize) -> (usize, [u64; 8]) {
  // FNV-1a and something to mix its upper bits. A real filter takes a hash that is faster.
  let hash = key.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
    (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3)
  });
  let hash = (hash ^ (hash >> 32)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
  let line = (u128::from(hash) * lines as u128) >> 64;
  let bits = core::array::from_fn(|i| 1_u64 << ((hash >> (6 * i)) & 63));
  (line as usize, bits)
}
