//! A small map in a file, and then other bytes at a few places of it. Nobody can open the file, or
//! `check` finds the damage, or the whole map can be read.
//!
//! - Byte 0: which kind of map it is, and whether the file is opened for writing.
//! - Byte 1: how many entries there are, 31 at most. Each has the next four bytes: two for its key,
//!   one for its version and the time when it runs out, and one for the length of its value, or that it
//!   is removed.
//! - All others change the file, three bytes at a time: two for the place, and one for what stands
//!   there afterwards.
#![no_main]

use std::{
  env, fs,
  hint::black_box,
  path::{Path, PathBuf},
  process,
  sync::LazyLock,
};

use libfuzzer_sys::fuzz_target;
use skl::{
  keyway::Descend, unsync, versioned, Ascend, Builder, By, Comparator, Expires, Natural, SkipMap,
};

/// One page, so that what is read behind the file is most likely no memory at all.
const SIZE: u32 = 4096;

/// A file in memory, where there is such a thing. Each map that was open for writing waits for the disk.
static FILE: LazyLock<PathBuf> = LazyLock::new(|| {
  let memory = Path::new("/dev/shm");
  let dir = if memory.is_dir() {
    memory.to_path_buf()
  } else {
    env::temp_dir()
  };
  dir.join(format!("skl-damaged-file-{}", process::id()))
});

/// Each entry of the input: its key, its version, its value, and when it runs out.
fn entries(
  input: &[u8],
) -> impl Iterator<Item = (String, u64, Option<&'static [u8]>, Expires)> + '_ {
  input.chunks_exact(4).map(|entry| {
    let letter = |byte: u8| char::from(b'a' + byte % 8);
    // Some keys are the beginning of others, and one of them is empty.
    let key = match entry[0] % 4 {
      0 => String::new(),
      1 => String::from(letter(entry[1])),
      _ => [letter(entry[1]), letter(entry[1] / 8), letter(entry[0])]
        .iter()
        .collect(),
    };
    let value = (entry[3] % 4 > 0).then(|| &[7; 16][..usize::from(entry[3] / 16)]);
    // In the year 2096, or in 1970.
    let expires = Expires::at(u64::from(entry[2] / 8) * 1_000_000_000_000);
    (key, u64::from(entry[2] % 8), value, expires)
  })
}

macro_rules! run {
  ($map:ty, $order:expr, $input:expr, |$made:ident, $entry:ident| $put:expr) => {{
    let (writing, all, changes) = $input;
    let path = FILE.as_path();
    let _ = fs::remove_file(path);
    // With a seed, the same input always makes the same file.
    let builder = Builder::with_comparator(SIZE, $order).with_seed(1);
    // SAFETY: Only this process knows the file, and it has one map of it at a time.
    let ($made, _) = unsafe { builder.map_mut::<$map>(path) }.expect("a new file");
    for $entry in entries(all) {
      $put.expect("there is room for 31 small entries");
    }
    let used = SIZE as usize - $made.remaining();
    drop($made);

    let mut bytes = fs::read(path).unwrap();
    for change in changes.chunks_exact(3) {
      let place = usize::from(u16::from_le_bytes([change[0], change[1]])) % used;
      bytes[place] = change[2];
    }
    fs::write(path, bytes).unwrap();

    // SAFETY: `check` comes before anything else, and nobody writes afterwards.
    let opened = unsafe {
      if writing {
        builder.map_mut::<$map>(path).map(|(map, _)| map)
      } else {
        builder.map::<$map>(path)
      }
    };
    let Ok(map) = opened else { return };
    if map.check().is_err() {
      return;
    }
    let all = map.all();
    let (mut count, mut last) = (0, None);
    for entry in all.iter() {
      let key = entry.key();
      let value = entry.value().unwrap_or_default();
      black_box((
        key.chars().count(),
        value.iter().filter(|&&byte| byte == 7).count(),
      ));
      black_box(entry.trailer());
      assert!(last.is_none_or(|last| $order.compare(last, key).is_le()));
      assert!(all.contains(key));
      last = Some(key);
      count += 1;
    }
    assert_eq!(all.iter().rev().count(), count);
    assert!(map.len() <= count);
  }};
}

fuzz_target!(|data: &[u8]| {
  let [kind, count, rest @ ..] = data else {
    return;
  };
  let Some((all, changes)) = rest.split_at_checked(usize::from(count % 32) * 4) else {
    return;
  };
  let input = (kind & 1 == 1, all, changes);
  match kind / 2 % 4 {
    0 => run!(SkipMap<str, [u8]>, Ascend, input, |map, entry| {
      let (key, _, value, _) = entry;
      match value {
        Some(value) => map.insert(&key, value).map(drop),
        None => Ok(drop(map.remove(&key))),
      }
    }),
    1 => run!(versioned::SkipMap<str, [u8], Descend, Expires>, Descend, input, |map, entry| {
      let (key, version, value, expires) = entry;
      match value {
        Some(value) => map.insert_with_trailer(version, &key, value, expires).map(drop),
        None => map.remove_with_trailer(version, &key, expires).map(drop),
      }
    }),
    2 => run!(unsync::SkipMap<str, [u8], By<Natural>, Expires>, By(Natural), input, |map, entry| {
      let (key, _, value, expires) = entry;
      match value {
        Some(value) => map.insert_with_trailer(&key, value, expires).map(drop),
        None => map.remove_with_trailer(&key, expires).map(drop),
      }
    }),
    _ => run!(unsync::versioned::SkipMap<str, [u8]>, Ascend, input, |map, entry| {
      let (key, version, value, _) = entry;
      match value {
        Some(value) => map.insert(version, &key, value).map(drop),
        None => map.remove(version, &key).map(drop),
      }
    }),
  }
});
