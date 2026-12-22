/// Only used for testing
pub fn key(i: usize) -> Vec<u8> {
  format!("{:05}", i).into_bytes()
}

/// Only used for testing
pub fn big_value(i: usize) -> Vec<u8> {
  let digits = format!("{i}");
  let mut buf = vec![b'0'; 1_048_576usize.max(digits.len())];
  let start = buf.len() - digits.len();
  buf[start..].copy_from_slice(digits.as_bytes());
  buf
}

/// Only used for testing
pub fn new_value(i: usize) -> Vec<u8> {
  format!("{:05}", i).into_bytes()
}
