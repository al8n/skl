//! Several lookups at a time.
//!
//! In a list that is much larger than the caches, a search waits for memory at almost every node
//! that it comes to, and it learns which node is next only from the one before. So it cannot ask for
//! two of them at once. But two searches can. [`List::get_many`] has up to [`AT_ONCE`] of them: each
//! one asks for the node that it needs, and lets the others go on until the node is there.

use core::{array, cmp, sync::atomic::Ordering::Relaxed};

use super::{
  node::{Link, Node, SHAPE},
  order::{code, Policy, Probe},
  search::{Place, Stand},
  Entry, List, Memory, Trailer, Word, LINK,
};

/// How many searches take turns. Each one more saves less time than the one before.
const AT_ONCE: usize = 8;

/// From so many entries on it is faster to take turns. In a smaller list most nodes are in a cache,
/// and the turns cost more than they save. The tests need both kinds of lists, and small ones.
const ENTRIES: u32 = if cfg!(test) { 200 } else { 262_144 };
/// As high as a list of so many entries is, but for one in millions.
const HEIGHT: u32 = ENTRIES.ilog2() - 3;

/// Whether a core of this kind can be asked for a cache line.
pub(super) const CAN_FETCH: bool = cfg!(any(target_arch = "x86_64", target_arch = "aarch64"));

/// Asks for a cache line that is read soon, and does not wait for it.
#[inline(always)]
fn fetch(at: *const u8) {
  // For the program nothing is read there. So the address is enough, without the right to read it.
  let at = at.addr();
  // SAFETY: It changes nothing that a program can see, and any address will do.
  #[cfg(all(target_arch = "x86_64", not(miri)))]
  unsafe {
    core::arch::asm!("prefetcht0 [{}]", in(reg) at, options(nomem, nostack, preserves_flags));
  }
  // SAFETY: As above.
  #[cfg(all(target_arch = "aarch64", not(miri)))]
  unsafe {
    core::arch::asm!("prfm pldl1keep, [{}]", in(reg) at, options(nomem, nostack, preserves_flags));
  }
  let _ = at;
}

/// A search that stops where it would have to wait.
struct Search<'p, P> {
  /// Which probe it is for.
  index: usize,
  probe: &'p P,
  place: Place,
  level: usize,
  /// The codes do not tell where the next node stands, and its key was asked for.
  waits_for_key: bool,
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Whether [`get_many`](Self::get_many) is faster here than one lookup after the other.
  #[inline]
  pub(crate) fn is_large(&self) -> bool {
    // The height first. It is in a cache line that every search reads and hardly an insert writes
    // to. The number of entries is in one that every insert writes to, so a core that wants it has to
    // wait, and a small list would pay that for nothing.
    CAN_FETCH
      && self.header().height.load(Relaxed) >= HEIGHT
      && self.header().counts.len.load(Relaxed) >= ENTRIES
  }

  /// Does what [`get`](Self::get) does for each probe, several at a time. Where there is no probe,
  /// there is no entry.
  pub(crate) fn get_many<P: Probe, const N: usize>(
    &self,
    probes: &[Option<P>; N],
    version: u64,
  ) -> [Option<Entry<'_, O, M, VERSIONS, T>>; N] {
    let height = self.levels();
    let mut entries = [None; N];
    let mut probes = probes.iter().enumerate();
    let mut next = || {
      let (index, probe) = probes.find_map(|(index, probe)| Some((index, probe.as_ref()?)))?;
      Some(Search {
        index,
        probe,
        place: self.start(probe),
        level: height - 1,
        waits_for_key: false,
      })
    };

    let mut searches: [_; AT_ONCE] = array::from_fn(|_| next());
    while searches.iter().any(Option::is_some) {
      for seat in &mut searches {
        let Some(search) = seat else {
          continue;
        };
        // SAFETY: `next` has begun this search on this list, and only `turn` has changed it.
        let Some(end) = (unsafe { self.turn(search, version) }) else {
          continue;
        };
        // SAFETY: `turn` leads to an entry.
        entries[search.index] = end.map(|node| unsafe { self.entry(node) });
        *seat = next();
      }
    }
    entries
  }

  /// Goes on with a search until it needs a node that nobody has asked for. Returns what it has found
  /// when it comes to its end.
  ///
  /// It goes the way of [`get`](Self::get), in pieces.
  ///
  /// # Safety
  /// `search` was begun on this list, and only this function has changed it.
  #[inline(always)]
  unsafe fn turn<P: Probe>(
    &self,
    search: &mut Search<'_, P>,
    version: u64,
  ) -> Option<Option<Node>> {
    let Search { probe, place, .. } = search;
    loop {
      let link = self.next(place.prev, search.level);
      let node = link.to();
      if P::CODED && link.code() > place.code {
        place.prev = node;
        fetch(self.address(node).wrapping_sub(LINK * search.level));
        return None;
      }
      place.old = link;
      if P::CODED && link.code() < place.code || node == self.tail() {
        place.next = link;
        place.hit = false;
      } else if node != place.next.to() {
        if !search.waits_for_key {
          search.waits_for_key = true;
          fetch(self.address(node).wrapping_add(SHAPE));
          return None;
        }
        // Somebody can have put another node here in the meantime. Then it is that one's turn.
        search.waits_for_key = false;
        let key = self.key(node);
        let (side, shared) = probe.compare(key, link.code().columns());
        let hit = side.is_eq();
        let side = if hit {
          self.side(node, Stand::At(version))
        } else {
          side
        };
        match side {
          cmp::Ordering::Less => {
            place.prev = node;
            place.code = probe.code(shared);
            continue;
          }
          cmp::Ordering::Equal => return Some(Some(node)),
          cmp::Ordering::Greater => {
            place.next = Link::new(node, code(&self.order, key, shared));
            place.hit = hit;
          }
        }
      }
      if search.level == 0 {
        let node = place.next.to();
        return Some(if place.hit {
          Some(node)
        } else if O::COARSER {
          self.first_same(node, *probe, version)
        } else {
          None
        });
      }
      // The links of a node stand side by side, so there is nothing to wait for.
      search.level -= 1;
    }
  }

  /// Where a node is in memory.
  #[inline(always)]
  fn address(&self, node: Node) -> *const u8 {
    self.base.as_ptr().wrapping_add(node.0 as usize)
  }
}
