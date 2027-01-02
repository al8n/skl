//! The place of the last insert, where the next one begins to look.
//!
//! Keys often come in order: a table that is loaded, the rows of one transaction, times. Then each
//! key has its place near the one before it. But a search begins at the head and goes down level by
//! level, twenty of them in a list of a million entries, and comes to the same nodes again on most.
//!
//! A [`Finger`] keeps those nodes, one for each level. The next search goes up from the lowest one,
//! until the key lies between the node of a level and the one behind it, and goes down from there.
//! So its way is as long as the two places are apart, and not as the list is high.
//!
//! **No keys are compared on the way up,** except once at its start. Take a node `p`, the last entry
//! `x` behind it, and a key `k`.
//!
//! - If `k` stands behind `x`, then its code relative to `p` is the smaller one of two: that of `x`
//!   relative to `p`, and that of `k` relative to `x`. For `k` parts from `p` in the column where `x`
//!   does, or in the one where it parts from `x`, whichever comes first. If both are the same column,
//!   then `k` is the latest of the three there, and a later key has the smaller code.
//! - If `k` stands before `x`, and `p` parts from `x` in an earlier column than `k` does, then `p`
//!   parts from `k` in that column too. So it stands before `k`, and the code is the same for both. In
//!   all other cases the codes do not tell, and the way goes on.

use core::{
  cmp,
  mem::{self, MaybeUninit},
};

use super::{
  node::{Code, Link, Node},
  order::{code, Policy, Probe},
  search::{Place, Stand},
  List, Memory, Trailer, Word, MAX_HEIGHT,
};

/// The places of a key, one for each level.
pub(super) type Places = [MaybeUninit<Place>; MAX_HEIGHT];

/// Where an insert begins to look for its place: at the head of the list, or at a [`Finger`].
///
/// # Safety
/// If [`find`](Self::find) returns `Ok`, it has written the first `height` places, and each of them is
/// the place of the probe on its level.
pub(super) unsafe trait Begin {
  /// What `find` tells [`keep`](Self::keep).
  type Found;

  /// Finds the place of `probe` on every level that a node of this height has. Fails with the entry
  /// that has its key and version.
  ///
  /// # Safety
  /// A finger is used with one list only.
  unsafe fn find<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, P: Probe>(
    &mut self,
    list: &List<O, M, VERSIONS, T>,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut Places,
  ) -> Result<Self::Found, Node>;

  /// Keeps the place of an entry that was linked there.
  ///
  /// # Safety
  /// `found` and `places` are what the last [`find`](Self::find) has returned and written, and `node`
  /// is an entry of the same list that is on `linked` levels.
  unsafe fn keep(&mut self, found: Self::Found, node: Node, linked: usize, places: &Places);
}

// SAFETY: `places` writes one for each level up to `height`.
unsafe impl Begin for () {
  type Found = ();

  #[inline(always)]
  unsafe fn find<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, P: Probe>(
    &mut self,
    list: &List<O, M, VERSIONS, T>,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut Places,
  ) -> Result<(), Node> {
    list.places(probe, stand, height, places)?;
    Ok(())
  }

  #[inline(always)]
  unsafe fn keep(&mut self, (): (), _: Node, _: usize, _: &Places) {}
}

/// After so many more misses than hits a finger rests: these keys do not come in order.
const MISSES: u8 = 4;
/// At every so many entries a resting finger looks where they come, since other keys can come.
const REST: u8 = 16;

/// The place of the last entry that a writer has inserted.
///
/// Everything in it can be out of date, since others insert too. That does no harm. Nodes stay where
/// they are, so a node that stood before the last entry still does. What can have changed is what
/// stands behind it, so its link is always read anew.
pub(crate) struct Finger {
  /// The last entry.
  last: Node,
  /// On how many levels it is.
  linked: usize,
  /// On how many levels `before` knows a node, from the lowest one on. 0: the last place is not
  /// known.
  levels: usize,
  /// A node before the last entry on each level, none of them before the one on the level above.
  ///
  /// The code of the last entry relative to a node is **the smallest one from the lowest level up to
  /// this one**. So a search that goes up only a few levels changes only these.
  before: [(Node, Code); MAX_HEIGHT],
  /// How many searches have missed. A hit makes up for a miss.
  misses: u8,
  /// At which entry from here on a resting finger looks again. 0: it does not rest.
  rest: u8,
  /// How long it rests the next time.
  pause: u8,
  /// The node that stood before the last entry that a resting finger has looked at, on a level near
  /// the middle.
  middle: Node,
}

/// How far a search has come.
pub(super) struct Found {
  /// On how many levels it has written a place, from the lowest one on.
  written: usize,
  /// On how many levels a node is known with them.
  levels: usize,
}

impl Finger {
  /// Makes a finger that rests, and looks at the first entry, the second, the fourth, and so on up to
  /// the sixteenth. So keys in order do not wait long for it, and a batch of a few keys in no order
  /// pays almost nothing.
  pub(super) const fn new() -> Self {
    Self {
      last: Node(0),
      linked: 0,
      levels: 0,
      before: [(Node(0), Code::END); MAX_HEIGHT],
      misses: 0,
      rest: 1,
      pause: 1,
      middle: Node(0),
    }
  }

  /// Whether the next insert begins at the head, as if there were no finger: see [`Resting`].
  #[inline(always)]
  pub(super) const fn rests(&self) -> bool {
    self.rest > 0
  }

  /// Keeps the place of an entry for the next search.
  ///
  /// # Safety
  /// As for [`keep`](Begin::keep).
  #[inline(always)]
  unsafe fn remember(&mut self, found: Found, node: Node, linked: usize, places: &Places) {
    self.last = node;
    self.linked = linked;
    for (before, place) in self.before.iter_mut().zip(places).take(found.written) {
      let place = place.assume_init_ref();
      *before = (place.prev, place.code);
    }
    self.levels = found.levels;
  }

  /// Looks where an entry has come, and rests from now on, unless the keys seem to be in order.
  ///
  /// It compares the entry with the one that it looked at before. If both came between the same two
  /// nodes near the middle of the levels, then those between them probably did too, and a climb finds
  /// such a place.
  ///
  /// # Safety
  /// As for [`keep`](Begin::keep). There is a place on each of the `levels` levels.
  #[cold]
  unsafe fn look(&mut self, levels: usize, node: Node, linked: usize, places: &Places) {
    // One level below the middle. Higher up there are so few nodes that keys in no order often come
    // between the same two as well.
    let level = levels.saturating_sub(2) / 2;
    let middle = places[level].assume_init_ref().prev;
    if mem::replace(&mut self.middle, middle) == middle {
      self.rest = 0;
      // It can be chance. So at the next miss it looks again.
      self.misses = MISSES - 1;
      let found = Found {
        written: levels,
        levels,
      };
      self.remember(found, node, linked, places);
    } else {
      self.rest = self.pause;
      self.pause = REST.min(2 * self.pause);
    }
  }

  /// Goes up from the last entry to a level on which `probe` lies between two neighbours, and then
  /// down as every search does. Returns on how many levels it has written a place, or `None` if the
  /// key lies far away from the last one.
  ///
  /// # Safety
  /// `before` knows a node of this list on `levels` levels, and `last` is an entry of it.
  #[inline]
  unsafe fn climb<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, P: Probe>(
    &mut self,
    list: &List<O, M, VERSIONS, T>,
    probe: &P,
    stand: Stand,
    (height, levels): (usize, usize),
    places: &mut Places,
  ) -> Result<Option<usize>, Node> {
    let last = self.last;
    let key = list.key(last);
    let (side, shared) = probe.compare(key, 0);
    let same_key = side.is_eq();
    let side = if same_key {
      list.side(last, stand)
    } else {
      side
    };
    let behind = match side {
      cmp::Ordering::Less => true,
      cmp::Ordering::Equal => return Err(last),
      cmp::Ordering::Greater => false,
    };
    if behind {
      // On the levels that the last entry has, no other node is as near.
      let here = (last, probe.code(shared));
      self
        .before
        .iter_mut()
        .take(self.linked)
        .for_each(|before| *before = here);
    }

    // The code of the later one of the two keys, relative to the node of the level.
    let mut smallest = Code(u32::MAX);
    // The lowest level from which on the place is known on all levels up to the present one.
    let mut lowest = None;
    let mut top = 0;
    let steps = places.iter_mut().zip(&self.before);
    for (level, (place, &(prev, known))) in steps.enumerate().take(levels) {
      // The upper levels have few nodes, and the cache has all of them. A search from the head comes
      // there as soon as this one.
      if lowest.is_none() && level > levels / 2 {
        return Ok(None);
      }
      top = level;

      let (code_here, is_before) = if prev == list.head() {
        // It has no key, and it stands before all.
        (probe.code(0), true)
      } else {
        smallest = smallest.min(known);
        let parts_earlier = O::DIRECTION.is_some() && smallest.shared() < shared;
        (smallest, behind || parts_earlier)
      };

      let mut next = None;
      let mut old = Link::new(list.tail(), Code::END);
      if is_before {
        old = list.next(prev, level);
        if !behind && old.to() == last {
          next = Some(Link::new(last, code(&list.order, key, shared)));
        } else if old.code() < code_here || old.to() == list.tail() {
          next = Some(old);
        }
        // If the codes are equal, only the keys can tell. They are not read here.
      }
      let Some(next) = next else {
        lowest = None;
        continue;
      };
      place.write(Place {
        prev,
        code: code_here,
        old,
        next,
        hit: same_key && next.to() == last,
      });
      lowest = lowest.or(Some(level));
      if level + 1 >= height {
        break;
      }
    }
    let Some(lowest) = lowest else {
      return Ok(None);
    };

    // The levels above `top` keep their nodes. What was learned below counts for the first of them,
    // and so for all.
    if let Some((_, code)) = self.before.get_mut(top + 1) {
      *code = smallest.min(*code);
    }
    let mut written = top + 1;
    if height > levels {
      // As far as the finger knows, there is nothing up there. `find` has looked at the height.
      let start = list.start(probe);
      for place in &mut places[levels..height] {
        place.write(start);
      }
      written = height;
    }

    let mut place = places[lowest].assume_init();
    for level in (0..lowest).rev() {
      // `place.prev` has this level, since it was found on a higher one.
      if let Some(node) = list.walk(level, probe, stand, &mut place) {
        return Err(node);
      }
      places[level].write(place);
    }
    Ok(Some(written))
  }
}

// SAFETY: Each of the two ways writes a place on every level below `height`: `climb` from `lowest` up
// while it goes up, and below that while it goes down, and `places` as for the list itself.
unsafe impl Begin for &mut Finger {
  type Found = Found;

  #[inline]
  unsafe fn find<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, P: Probe>(
    &mut self,
    list: &List<O, M, VERSIONS, T>,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut Places,
  ) -> Result<Found, Node> {
    // Taken away until `keep`. An order can panic, and an entry that is there already only gets
    // another value: both times nobody says where the next search can begin.
    let levels = mem::take(&mut self.levels);
    // A list has at least one level. If others have made it higher, the finger knows nothing of the
    // levels above, and there the way of a high entry would be as long as the list.
    if levels >= list.levels() {
      if let Some(written) = self.climb(list, probe, stand, (height, levels), places)? {
        self.misses = self.misses.saturating_sub(1);
        return Ok(Found {
          written,
          levels: levels.max(height),
        });
      }
      self.misses += 1;
    }
    let levels = list.places(probe, stand, height, places)?;
    Ok(Found {
      written: levels,
      levels,
    })
  }

  #[inline]
  unsafe fn keep(&mut self, found: Found, node: Node, linked: usize, places: &Places) {
    if self.misses == MISSES {
      // The last one of these searches has gone all the way, so it has written each place.
      self.look(found.levels, node, linked, places);
    } else {
      self.remember(found, node, linked, places);
    }
  }
}

/// A finger that rests.
///
/// The search begins at the head, as that of the list itself does, and the finger only counts the
/// entries. So keys in no order pay a few instructions for it, and no climb each time that somebody
/// asks whether they are in order again.
pub(super) struct Resting<'f>(pub(super) &'f mut Finger);

// SAFETY: `places` writes one for each level up to `height`.
unsafe impl Begin for Resting<'_> {
  /// On how many levels there is a place.
  type Found = usize;

  #[inline(always)]
  unsafe fn find<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer, P: Probe>(
    &mut self,
    list: &List<O, M, VERSIONS, T>,
    probe: &P,
    stand: Stand,
    height: usize,
    places: &mut Places,
  ) -> Result<usize, Node> {
    list.places(probe, stand, height, places)
  }

  #[inline(always)]
  unsafe fn keep(&mut self, levels: usize, node: Node, linked: usize, places: &Places) {
    self.0.rest -= 1;
    if self.0.rest == 0 {
      self.0.look(levels, node, linked, places);
    }
  }
}
