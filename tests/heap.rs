//! A map takes its memory from its arena. So writers, batches and lookups of several keys ask the
//! global allocator for nothing, and this counts how often somebody asks it.

#![cfg(feature = "std")]

use std::{
  alloc::{GlobalAlloc, Layout, System},
  cell::Cell,
  hint::black_box,
};

use skl::{unsync, versioned, Invalid, Out, SkipMap, Stored};

struct Counting;

thread_local! {
  static ASKED: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: This is the allocator of the system, with a counter beside it.
unsafe impl GlobalAlloc for Counting {
  unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
    // A thread that ends has no counter any more.
    let _ = ASKED.try_with(|asked| asked.set(asked.get() + 1));
    System.alloc(layout)
  }

  unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
    System.dealloc(ptr, layout);
  }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn asked(work: impl FnOnce()) -> usize {
  let before = ASKED.get();
  work();
  ASKED.get() - before
}

/// A number that takes 400 bytes, more than anybody keeps on the stack.
struct Long;

impl Stored for Long {
  type View<'a> = u64;
  const ORDERED: bool = true;

  fn size(_: &u64) -> usize {
    400
  }

  fn encode(number: &u64, mut out: Out<'_>) -> Result<(), Invalid> {
    for _ in 0..50 {
      out.put(&number.to_be_bytes())?;
    }
    Ok(())
  }

  fn decode(bytes: &[u8]) -> Result<u64, Invalid> {
    let Some((number, _)) = bytes.split_first_chunk() else {
      return Err(Invalid::new("no number"));
    };
    Ok(u64::from_be_bytes(*number))
  }
}

#[test]
fn the_counter_counts() {
  assert_eq!(asked(|| drop(black_box(vec![1]))), 1);
}

#[test]
fn batches_ask_for_no_memory() {
  let long = vec![b'k'; 1000];
  let words = SkipMap::<[u8], [u8]>::new(1 << 20).unwrap();
  let numbers = unsync::SkipMap::<Long, Long>::new(1 << 20).unwrap();
  let versions = versioned::SkipMap::<Long, str>::new(1 << 20).unwrap();
  let asked = asked(|| {
    for _ in 0..2 {
      let batch = [
        (&b"a"[..], Some(&b"one"[..])),
        (&long, Some(&long)),
        (b"a", None),
      ];
      words.reserve(batch).unwrap().insert();
      let batch = (0..100).map(|i| (i * 7 % 50, (i % 3 > 0).then_some(i)));
      numbers.reserve(batch).unwrap().insert();
      let batch = (0..100).map(|i| (i % 5, i * 7 % 50, (i % 3 > 0).then_some("value")));
      versions.reserve(batch).unwrap().insert();
    }
  });
  assert_eq!(asked, 0);
  assert_eq!((words.len(), numbers.len(), versions.len()), (2, 50, 50));
}

#[test]
fn writers_and_lookups_ask_for_no_memory() {
  let map = SkipMap::<u64, [u8]>::new(1 << 20).unwrap();
  let value = vec![7; 1000];
  let asked = asked(|| {
    let mut writer = map.writer().with_chunk(4096);
    for i in 0..500 {
      writer.insert(i * 7 % 500, &value[..i as usize]).unwrap();
    }
    writer.remove(3);
    drop(writer);
    for i in 0..500 {
      let found = map.get_many([i, i + 1, 500 - i, 3]);
      assert!(found[0].is_some() || i == 3);
      assert!(found[3].is_none());
    }
  });
  assert_eq!(asked, 0);
  assert_eq!(map.len(), 500);
}
