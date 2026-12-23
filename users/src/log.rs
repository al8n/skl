//! A record of a log.
//!
//! ```text
//! [checksum] [length of the key: 4] [length of the value: 4] [trailer: 8] [key] [value]
//! ```
//!
//! The value is written into its place by whoever has it, and says only how long it can be. So the
//! lengths and the checksum are written last.

use keyway::{Checksum, Entry, Invalid, Key, Out, Trailer};

const LENGTHS: usize = 4 + 4;
const HEAD: usize = LENGTHS + 8;

/// Returns how many bytes a record can have, if its value has at most `value` of them.
pub fn size<C: Checksum>(key: Key<'_>, value: usize) -> Option<usize> {
  value.checked_add(size_of::<C::Sum>() + HEAD + key.bytes().len())
}

/// Writes a record. `out` has nothing else.
pub fn write<C: Checksum, E: From<Invalid>>(
  checksum: &C,
  key: Key<'_>,
  value: impl FnOnce(Out<'_>) -> Result<(), E>,
  mut out: Out<'_>,
) -> Result<(), E> {
  out.zeros(size_of::<C::Sum>() + LENGTHS)?;
  out.put(&key.trailer().to_bits().to_le_bytes())?;
  out.put(key.bytes())?;
  let before = out.written().len();
  value(out.reborrow())?;

  let len = |len: usize| u32::try_from(len).map_err(|_| Invalid::new("it is longer than 4 GiB"));
  let key_len = len(key.bytes().len())?;
  let value_len = len(out.written().len() - before)?;
  let (sum, body) = out.written().split_at_mut(size_of::<C::Sum>());
  body[..4].copy_from_slice(&key_len.to_le_bytes());
  body[4..LENGTHS].copy_from_slice(&value_len.to_le_bytes());
  let is = checksum.sum(&[body]);
  for (to, from) in sum.iter_mut().zip(is.as_ref()) {
    *to = *from;
  }
  Ok(())
}

/// Reads the record at the start of `log`, and returns what stands behind it too. `None` if there is
/// no whole record: the log ends here, or it is damaged.
pub fn read<'l, C: Checksum>(checksum: &C, log: &'l [u8]) -> Option<(Entry<'l>, &'l [u8])> {
  let (sum, body) = log.split_at_checked(size_of::<C::Sum>())?;
  let (key_len, rest) = body.split_first_chunk()?;
  let (value_len, rest) = rest.split_first_chunk()?;
  let (trailer, rest) = rest.split_first_chunk()?;
  let (key, rest) = rest.split_at_checked(u32::from_le_bytes(*key_len) as usize)?;
  let (value, behind) = rest.split_at_checked(u32::from_le_bytes(*value_len) as usize)?;
  if !checksum.is_sum(sum, &[&body[..body.len() - behind.len()]]) {
    return None;
  }
  let key = Key::new(key, Trailer::from_bits(u64::from_le_bytes(*trailer)));
  Some((Entry::new(key, value), behind))
}
