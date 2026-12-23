//! A list with an arena, reduced to what a search, an insert and a scan do. What the design has to
//! decide is a constant, so that every choice can be measured by itself.

use std::{
  alloc::{alloc, dealloc, Layout},
  cmp::Ordering as Order,
  mem::MaybeUninit,
  slice,
  sync::atomic::{
    AtomicU32, AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
  },
};

/// What a search knows about the next node before it goes there.
///
/// Nothing.
pub const NOTHING: u8 = 0;
/// The first four bytes of its key are in the link.
pub const PREFIX: u8 = 1;
/// The link says how many columns of three bytes the key shares with the one of the node that has
/// the link, and it has the next column.
pub const CODE: u8 = 2;
/// Nothing, but the first eight bytes of its key are at a fixed place in the node.
pub const IN_NODE: u8 = 3;

/// The links that lead back: none, those of the lowest level, all, or those of the lowest level
/// with the line of the next node fetched before the new node is written.
pub const NO_BACK: u8 = 0;
pub const ONE_BACK: u8 = 1;
pub const ALL_BACK: u8 = 2;
pub const ONE_BACK_FETCHED: u8 = 3;

const MAX_HEIGHT: usize = 31;
const HEIGHT_SHIFT: u32 = 27;
const CHUNK: u32 = 65_536;

/// Of 1/e, as skl has it.
const PROBABILITIES: [u32; MAX_HEIGHT] = {
  let mut probabilities = [0; MAX_HEIGHT];
  let mut p = 1f64;
  let mut i = 0;
  while i < MAX_HEIGHT {
    probabilities[i] = ((u32::MAX as f64) * p) as u32;
    p /= std::f64::consts::E;
    i += 1;
  }
  probabilities
};

/// Keeps a counter away from its neighbours.
#[repr(align(128))]
struct Apart<T>(T);

/// A node is named by the offset of its lowest link:
///
/// ```text
/// [link h-1] ... [link 1] [link 0] [value: offset, len] [key len, height] [back] ([prefix]) [key] [value]
///                         ^ offset
/// ```
///
/// A link has the offset of the next node in its lower half and what is known about it, its tag, in
/// the upper half. Tags are made so that a larger one belongs to a smaller key. With `ALL_BACK`,
/// the upper half is the link back.
pub struct List<const TAG: u8, const BACK: u8, const P: u8> {
  base: *mut u8,
  layout: Layout,
  head: u32,
  tail: u32,
  height: Apart<AtomicU32>,
  top: Apart<AtomicU32>,
  len: Apart<AtomicU32>,
}

// SAFETY: Nodes are written before a link leads to them, and only their atomic parts change later.
unsafe impl<const TAG: u8, const BACK: u8, const P: u8> Send for List<TAG, BACK, P> {}
// SAFETY: As above.
unsafe impl<const TAG: u8, const BACK: u8, const P: u8> Sync for List<TAG, BACK, P> {}

impl<const TAG: u8, const BACK: u8, const P: u8> Drop for List<TAG, BACK, P> {
  fn drop(&mut self) {
    // SAFETY: Allocated in `new` with the same layout.
    unsafe { dealloc(self.base, self.layout) }
  }
}

/// The place of a key on one level.
#[derive(Clone, Copy)]
struct Step {
  /// The last node before the place.
  prev: u32,
  /// The tag that a link from `prev` to the key would have.
  state: u32,
  /// The link of `prev`, as it was read.
  old: u64,
  /// The link that a node at the place has: to the first node behind it.
  next: u64,
}

/// A search that others take turns with.
struct Search<'k> {
  key: &'k [u8],
  step: Step,
  level: usize,
  /// Only the key of the next node can tell on which side it stands. It is on its way here.
  tie: bool,
}

/// What a writer has for itself.
pub struct Hand {
  random: u64,
  own_memory: bool,
  own_count: bool,
  at: u32,
  end: u32,
  count: u32,
}

impl Hand {
  pub fn new(seed: u64, own_memory: bool, own_count: bool) -> Self {
    Self {
      random: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
      own_memory,
      own_count,
      at: 0,
      end: 0,
      count: 0,
    }
  }

  #[inline(always)]
  fn height<const P: u8>(&mut self) -> usize {
    self.random ^= self.random >> 12;
    self.random ^= self.random << 25;
    self.random ^= self.random >> 27;
    let random = (self.random.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as u32;
    let height = match P {
      2 => random.trailing_zeros() as usize + 1,
      4 => random.trailing_zeros() as usize / 2 + 1,
      _ => {
        let mut height = 1;
        while height < MAX_HEIGHT && random <= PROBABILITIES[height] {
          height += 1;
        }
        height
      }
    };
    height.min(MAX_HEIGHT)
  }

  #[inline(always)]
  fn take(&mut self, top: &AtomicU32, bytes: u32) -> u32 {
    if !self.own_memory {
      return top.fetch_add(bytes, Relaxed);
    }
    if self.end - self.at < bytes {
      self.at = top.fetch_add(CHUNK, Relaxed);
      self.end = self.at + CHUNK;
    }
    let at = self.at;
    self.at += bytes;
    at
  }
}

/// Three bytes of a key as a number, with zeros behind its end.
#[inline(always)]
fn column(key: &[u8], i: usize) -> u32 {
  let at = 3 * i;
  match key.get(at..at + 4) {
    Some(four) => u32::from_be_bytes(four.try_into().unwrap()) >> 8,
    None => (at..at + 3).fold(0, |column, i| {
      column << 8 | u32::from(key.get(i).copied().unwrap_or(0))
    }),
  }
}

/// The tag of a link to `key` from a node whose key has the same first `columns` columns.
///
/// Two keys behind the same node compare as their tags do, the larger tag being the smaller key.
/// Equal tags say nothing. The one with more columns in common is nearer to the node, and with as
/// many, the next column decides.
#[inline(always)]
fn code(key: &[u8], columns: usize) -> u32 {
  if columns >= 255 {
    return 255 << 24;
  }
  (columns as u32) << 24 | (0x00ff_ffff - column(key, columns))
}

#[inline(always)]
fn prefix4(key: &[u8]) -> u32 {
  match key.get(..4) {
    Some(four) => u32::from_be_bytes(four.try_into().unwrap()),
    None => column(key, 0) << 8,
  }
}

#[inline(always)]
fn prefix8(key: &[u8]) -> u64 {
  match key.get(..8) {
    Some(eight) => u64::from_be_bytes(eight.try_into().unwrap()),
    None => {
      let mut eight = [0; 8];
      eight[..key.len()].copy_from_slice(key);
      u64::from_be_bytes(eight)
    }
  }
}

/// Compares two keys, and counts the columns that they share if zeros follow both.
#[inline(always)]
fn compare(a: &[u8], b: &[u8]) -> (Order, usize) {
  let common = a.len().min(b.len());
  let mut i = 0;
  while i + 8 <= common {
    let x = u64::from_be_bytes(a[i..i + 8].try_into().unwrap());
    let y = u64::from_be_bytes(b[i..i + 8].try_into().unwrap());
    if x != y {
      return (x.cmp(&y), (i + (x ^ y).leading_zeros() as usize / 8) / 3);
    }
    i += 8;
  }
  while i < common {
    if a[i] != b[i] {
      return (a[i].cmp(&b[i]), i / 3);
    }
    i += 1;
  }
  let longer = if a.len() > b.len() { a } else { b };
  let columns = longer[common..]
    .iter()
    .position(|&byte| byte != 0)
    .map_or(255, |at| (common + at) / 3);
  (a.len().cmp(&b.len()), columns)
}

#[inline(always)]
fn fetch<const TO_WRITE: bool>(ptr: *const u8) {
  #[cfg(target_arch = "x86_64")]
  {
    use std::arch::x86_64::{_mm_prefetch, _MM_HINT_ET0, _MM_HINT_T0};
    // SAFETY: A prefetch has no effect that a program can see.
    unsafe {
      if TO_WRITE {
        _mm_prefetch::<_MM_HINT_ET0>(ptr.cast());
      } else {
        _mm_prefetch::<_MM_HINT_T0>(ptr.cast());
      }
    }
  }
  #[cfg(target_arch = "aarch64")]
  // SAFETY: As above.
  unsafe {
    use std::arch::asm;
    if TO_WRITE {
      asm!("prfm pstl1keep, [{}]", in(reg) ptr, options(nostack, preserves_flags, readonly));
    } else {
      asm!("prfm pldl1keep, [{}]", in(reg) ptr, options(nostack, preserves_flags, readonly));
    }
  }
}

impl<const TAG: u8, const BACK: u8, const P: u8> List<TAG, BACK, P> {
  /// From the lowest link of a node to its key.
  const KEY: usize = if TAG == IN_NODE { 32 } else { 24 };

  /// `huge` asks the system for pages of 2 MiB.
  pub fn new(bytes: usize, huge: bool) -> Self {
    let align = if huge { 2 << 20 } else { 8 };
    let layout = Layout::from_size_align(bytes.next_multiple_of(align), align).unwrap();
    // SAFETY: The size is not zero.
    let base = unsafe { alloc(layout) };
    assert!(!base.is_null());
    #[cfg(target_os = "linux")]
    if huge {
      extern "C" {
        fn madvise(addr: *mut u8, len: usize, advice: i32) -> i32;
      }
      const MADV_HUGEPAGE: i32 = 14;
      // SAFETY: The advice changes nothing but the size of the pages.
      let failed = unsafe { madvise(base, layout.size(), MADV_HUGEPAGE) };
      assert_eq!(failed, 0, "no huge pages");
    }
    let end = (8 * (MAX_HEIGHT - 1) + Self::KEY) as u32;
    let lowest = 8 * (MAX_HEIGHT as u32 - 1);
    let list = Self {
      base,
      layout,
      head: 64 + lowest,
      tail: 64 + end + lowest,
      height: Apart(AtomicU32::new(1)),
      top: Apart(AtomicU32::new(64 + 2 * end)),
      len: Apart(AtomicU32::new(0)),
    };
    for level in 0..MAX_HEIGHT {
      list.store_next(list.head, level, u64::from(list.tail));
      if BACK == ALL_BACK || BACK != NO_BACK && level == 0 {
        list.back(list.tail, level).store(list.head, Relaxed);
      }
    }
    list
  }

  /// # Safety
  /// A `T` lies there.
  #[inline(always)]
  unsafe fn at<T>(&self, nd: u32, delta: isize) -> &T {
    &*self.base.offset(nd as isize + delta).cast::<T>()
  }

  #[inline(always)]
  fn next(&self, nd: u32, level: usize) -> u64 {
    let delta = -8 * level as isize;
    // SAFETY: The node has that level, since a link of it led here.
    unsafe {
      if BACK == ALL_BACK {
        u64::from(self.at::<AtomicU32>(nd, delta).load(Acquire))
      } else {
        self.at::<AtomicU64>(nd, delta).load(Acquire)
      }
    }
  }

  #[inline(always)]
  fn store_next(&self, nd: u32, level: usize, link: u64) {
    let delta = -8 * level as isize;
    // SAFETY: As in `next`.
    unsafe {
      if BACK == ALL_BACK {
        self.at::<AtomicU32>(nd, delta).store(link as u32, Relaxed);
      } else {
        self.at::<AtomicU64>(nd, delta).store(link, Relaxed);
      }
    }
  }

  #[inline(always)]
  fn replace_next(&self, nd: u32, level: usize, old: u64, new: u64) -> bool {
    let delta = -8 * level as isize;
    // SAFETY: As in `next`.
    unsafe {
      if BACK == ALL_BACK {
        self
          .at::<AtomicU32>(nd, delta)
          .compare_exchange(old as u32, new as u32, Release, Relaxed)
          .is_ok()
      } else {
        self
          .at::<AtomicU64>(nd, delta)
          .compare_exchange(old, new, Release, Relaxed)
          .is_ok()
      }
    }
  }

  #[inline(always)]
  fn back(&self, nd: u32, level: usize) -> &AtomicU32 {
    // SAFETY: As in `next`.
    unsafe {
      if BACK == ALL_BACK {
        self.at(nd, 4 - 8 * level as isize)
      } else {
        self.at(nd, 20)
      }
    }
  }

  #[inline(always)]
  fn key(&self, nd: u32) -> &[u8] {
    // SAFETY: The node is an entry, which was written before a link led here.
    unsafe {
      let len = *self.at::<u32>(nd, 16) & ((1 << HEIGHT_SHIFT) - 1);
      slice::from_raw_parts(self.base.add(nd as usize + Self::KEY), len as usize)
    }
  }

  #[inline(always)]
  fn value(&self, nd: u32) -> &[u8] {
    // SAFETY: As in `key`.
    unsafe {
      let value = self.at::<AtomicU64>(nd, 8).load(Acquire);
      slice::from_raw_parts(self.base.add(value as u32 as usize), (value >> 32) as usize)
    }
  }

  /// Compares the key of a node, and counts the columns that both have in common if that is of use.
  #[inline(always)]
  fn compare(&self, nd: u32, key: &[u8]) -> (Order, usize) {
    match TAG {
      CODE => compare(self.key(nd), key),
      IN_NODE => {
        // SAFETY: As in `key`.
        let prefix = unsafe { *self.at::<u64>(nd, 24) };
        let order = prefix.cmp(&prefix8(key));
        (order.then_with(|| self.key(nd).cmp(key)), 0)
      }
      _ => (self.key(nd).cmp(key), 0),
    }
  }

  /// Where the search for a key begins.
  #[inline(always)]
  fn start(&self, key: &[u8]) -> Step {
    let state = match TAG {
      CODE => code(key, 0),
      PREFIX => !prefix4(key),
      _ => 0,
    };
    let tail = u64::from(self.tail);
    Step {
      prev: self.head,
      state,
      old: tail,
      next: tail,
    }
  }

  /// Walks on one level up to the place of `key`. Returns the node that has the key, if it meets it.
  #[inline(always)]
  fn walk(&self, level: usize, key: &[u8], step: &mut Step) -> Option<u32> {
    loop {
      let link = self.next(step.prev, level);
      let (tag, nd) = ((link >> 32) as u32, link as u32);
      if tag > step.state {
        step.prev = nd;
        continue;
      }
      step.old = link;
      if tag < step.state {
        step.next = link;
        return None;
      }
      // Known to be behind the place from the level above, or the tail.
      if nd == step.next as u32 {
        return None;
      }
      let (order, columns) = self.compare(nd, key);
      match order {
        Order::Less => {
          step.prev = nd;
          if TAG == CODE {
            step.state = code(key, columns);
          }
        }
        Order::Greater => {
          let tag = if TAG == CODE {
            code(self.key(nd), columns)
          } else {
            tag
          };
          step.next = u64::from(tag) << 32 | u64::from(nd);
          return None;
        }
        Order::Equal => return Some(nd),
      }
    }
  }

  #[inline]
  pub fn get(&self, key: &[u8]) -> Option<&[u8]> {
    let mut step = self.start(key);
    for level in (0..self.height.0.load(Acquire) as usize).rev() {
      if let Some(nd) = self.walk(level, key, &mut step) {
        return Some(self.value(nd));
      }
    }
    None
  }

  /// Inserts a key that is not there yet.
  #[inline]
  pub fn insert(&self, hand: &mut Hand, key: &[u8], value: &[u8]) {
    let mut steps = [const { MaybeUninit::<Step>::uninit() }; MAX_HEIGHT];
    let mut step = self.start(key);
    let searched = self.height.0.load(Acquire) as usize;
    for level in (0..searched).rev() {
      assert!(self.walk(level, key, &mut step).is_none(), "a second time");
      steps[level].write(step);
    }
    // SAFETY: Every level below `searched` was written.
    unsafe { self.link(hand, key, value, searched, &steps) }
  }

  /// Makes a node and links it on every level that it has.
  ///
  /// # Safety
  /// `steps` has the place of `key` on every level below `searched`.
  #[inline(always)]
  unsafe fn link(
    &self,
    hand: &mut Hand,
    key: &[u8],
    value: &[u8],
    searched: usize,
    steps: &[MaybeUninit<Step>; MAX_HEIGHT],
  ) {
    if BACK == ONE_BACK_FETCHED {
      let next = steps[0].assume_init().next as u32;
      fetch::<true>(self.base.wrapping_add(next as usize));
    }

    let height = hand.height::<P>();
    let size = 8 * (height - 1) + Self::KEY + key.len() + value.len();
    let first = hand.take(&self.top.0, size.next_multiple_of(8) as u32);
    assert!(first as usize + size <= self.layout.size(), "full");
    let nd = first + 8 * (height as u32 - 1);
    // SAFETY: These bytes are in the arena, and nobody else has them.
    unsafe {
      let key_at = nd as usize + Self::KEY;
      let value_at = key_at + key.len();
      let base = self.base;
      base
        .add(key_at)
        .copy_from_nonoverlapping(key.as_ptr(), key.len());
      base
        .add(value_at)
        .copy_from_nonoverlapping(value.as_ptr(), value.len());
      let word = (value.len() as u64) << 32 | value_at as u64;
      self.at::<AtomicU64>(nd, 8).store(word, Relaxed);
      base
        .add(nd as usize + 16)
        .cast::<u32>()
        .write(key.len() as u32 | (height as u32) << HEIGHT_SHIFT);
      if TAG == IN_NODE {
        base.add(nd as usize + 24).cast::<u64>().write(prefix8(key));
      }
    }

    let mut list_height = self.height.0.load(Relaxed);
    while height as u32 > list_height {
      match self
        .height
        .0
        .compare_exchange_weak(list_height, height as u32, Release, Relaxed)
      {
        Ok(_) => break,
        Err(now) => list_height = now,
      }
    }

    for level in 0..height {
      let mut step = if level < searched {
        steps[level].assume_init()
      } else {
        self.start(key)
      };
      let has_back = BACK == ALL_BACK || BACK != NO_BACK && level == 0;
      loop {
        let next = step.next as u32;
        self.store_next(nd, level, step.next);
        if has_back {
          self.back(nd, level).store(step.prev, Relaxed);
          // Whoever inserted `next` may not have come to its link back yet.
          let back = self.back(next, level).load(Acquire);
          if back != step.prev && self.next(step.prev, level) as u32 == next {
            let _ = self
              .back(next, level)
              .compare_exchange(back, step.prev, Release, Relaxed);
          }
        }
        let new = u64::from(step.state) << 32 | u64::from(nd);
        if self.replace_next(step.prev, level, step.old, new) {
          if has_back {
            let _ = self
              .back(next, level)
              .compare_exchange(step.prev, nd, Release, Relaxed);
          }
          break;
        }
        assert!(self.walk(level, key, &mut step).is_none(), "a second time");
      }
    }

    if hand.own_count {
      hand.count += 1;
    } else {
      self.len.0.fetch_add(1, Release);
    }
  }

  /// Goes on with a search until it needs a node that may be in no cache yet, and has that node
  /// fetched. Returns the outcome at the end of the search. `note` gets the place on every level.
  #[inline(always)]
  fn turn(&self, s: &mut Search<'_>, mut note: impl FnMut(usize, Step)) -> Option<Option<u32>> {
    loop {
      let link = self.next(s.step.prev, s.level);
      let (tag, nd) = ((link >> 32) as u32, link as u32);
      if tag > s.step.state {
        s.step.prev = nd;
        fetch::<false>(self.base.wrapping_add(nd as usize - 8 * s.level));
        return None;
      }
      s.step.old = link;
      if tag < s.step.state {
        s.step.next = link;
      } else if nd != s.step.next as u32 {
        if !s.tie {
          s.tie = true;
          fetch::<false>(self.base.wrapping_add(nd as usize + 16));
          return None;
        }
        s.tie = false;
        let (order, columns) = self.compare(nd, s.key);
        match order {
          Order::Less => {
            s.step.prev = nd;
            if TAG == CODE {
              s.step.state = code(s.key, columns);
            }
            continue;
          }
          Order::Greater => {
            let tag = if TAG == CODE {
              code(self.key(nd), columns)
            } else {
              tag
            };
            s.step.next = u64::from(tag) << 32 | u64::from(nd);
          }
          Order::Equal => return Some(Some(nd)),
        }
      }
      note(s.level, s.step);
      if s.level == 0 {
        return Some(None);
      }
      s.level -= 1;
    }
  }

  #[inline(always)]
  fn begin<'k>(&self, key: &'k [u8], height: usize) -> Search<'k> {
    Search {
      key,
      step: self.start(key),
      level: height - 1,
      tie: false,
    }
  }

  /// Looks up many keys, `n` at a time: while the memory fetches a node for one search, the others
  /// go on.
  pub fn get_many<'k>(
    &self,
    n: usize,
    mut keys: impl Iterator<Item = &'k [u8]>,
    mut found: impl FnMut(&[u8], Option<&[u8]>),
  ) {
    let height = self.height.0.load(Acquire) as usize;
    let mut active = Vec::with_capacity(n);
    for key in keys.by_ref().take(n) {
      active.push(self.begin(key, height));
    }
    while !active.is_empty() {
      let mut i = 0;
      while i < active.len() {
        if let Some(end) = self.turn(&mut active[i], |_, _| {}) {
          found(active[i].key, end.map(|nd| self.value(nd)));
          let Some(key) = keys.next() else {
            active.swap_remove(i);
            continue;
          };
          active[i] = self.begin(key, height);
        }
        i += 1;
      }
    }
  }

  /// Inserts many keys that are not there yet. Searches for `n` places at a time, and links the
  /// nodes one after the other.
  pub fn insert_many<'k, const V: usize>(
    &self,
    n: usize,
    hand: &mut Hand,
    mut keys: impl Iterator<Item = &'k [u8]>,
    value_of: impl Fn(&[u8]) -> [u8; V],
  ) {
    let mut steps = vec![[const { MaybeUninit::<Step>::uninit() }; MAX_HEIGHT]; n];
    let mut batch = Vec::with_capacity(n);
    let mut active = Vec::with_capacity(n);
    loop {
      batch.clear();
      batch.extend(keys.by_ref().take(n));
      if batch.is_empty() {
        return;
      }
      let height = self.height.0.load(Acquire) as usize;
      active.extend(
        batch
          .iter()
          .enumerate()
          .map(|(slot, &key)| (slot, self.begin(key, height))),
      );
      while !active.is_empty() {
        let mut i = 0;
        while i < active.len() {
          let (slot, search) = &mut active[i];
          let steps = &mut steps[*slot];
          let end = self.turn(search, |level, step| {
            steps[level].write(step);
          });
          if let Some(end) = end {
            assert!(end.is_none(), "a second time");
            active.swap_remove(i);
            continue;
          }
          i += 1;
        }
      }
      for (&key, steps) in batch.iter().zip(&steps) {
        // SAFETY: The search has come to its end, so it was on every level below `height`.
        unsafe { self.link(hand, key, &value_of(key), height, steps) }
      }
    }
  }

  /// Gives the count of a writer to the list.
  pub fn finish(&self, hand: Hand) {
    self.len.0.fetch_add(hand.count, Release);
  }

  /// Folds all entries. `AHEAD` is 0, or 1 to fetch the next node before this one is read, or 2 to
  /// fetch the next one of the second level as well.
  #[inline]
  pub fn scan<const AHEAD: u8>(&self, mut f: impl FnMut(&[u8], &[u8])) {
    let mut nd = self.next(self.head, 0) as u32;
    while nd != self.tail {
      let next = self.next(nd, 0) as u32;
      if AHEAD > 0 {
        fetch::<false>(self.base.wrapping_add(next as usize));
      }
      if AHEAD > 1 {
        // SAFETY: As in `key`.
        let height = unsafe { *self.at::<u32>(nd, 16) } >> HEIGHT_SHIFT;
        if height > 1 {
          let far = self.next(nd, 1) as u32;
          fetch::<false>(self.base.wrapping_add(far as usize));
        }
      }
      f(self.key(nd), self.value(nd));
      nd = next;
    }
  }

  /// Panics if the list is not what `sorted` says, forward and backward.
  pub fn check<'k>(&self, sorted: impl Iterator<Item = &'k [u8]> + DoubleEndedIterator + Clone) {
    let mut wanted = sorted.clone();
    let mut entries = 0;
    self.scan::<0>(|key, _| {
      assert_eq!(Some(key), wanted.next());
      entries += 1;
    });
    assert!(wanted.next().is_none(), "entries are missing");
    assert_eq!(self.len.0.load(Acquire), entries);
    if BACK != NO_BACK {
      let mut wanted = sorted.rev();
      let mut nd = self.back(self.tail, 0).load(Acquire);
      while nd != self.head {
        assert_eq!(Some(self.key(nd)), wanted.next());
        nd = self.back(nd, 0).load(Acquire);
      }
      assert!(wanted.next().is_none(), "links back are missing");
    }
  }
}
