//! The place of the last insert, where the next one begins to look.
//!
//! Keys often come in order: a table that is loaded, the rows of one transaction, times. Then each
//! key has its place right behind or right before the one before it. A search from the head goes
//! down every level of the list and comes to the same nodes again on most.
//!
//! A [`Finger`] keeps those nodes and their links, one pair for each level. If the next key lies
//! directly behind or directly before the last entry on the lowest level, and the kept links on the
//! upper levels still match what is in the list, then those are the places on every level and only
//! one or two keys were compared.

use core::{
  cmp,
  mem::{self, MaybeUninit},
};

use super::{
  node::{Code, Link, Node},
  order::{code, Policy, Probe},
  search::{Place, Stand},
  List, Memory, Trailer, MAX_HEIGHT,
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
  /// A node before the last entry on each level and the link it held at the time of that insert.
  before: [(Node, Link); MAX_HEIGHT],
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
      before: [(Node(0), Link::new(Node(0), Code::END)); MAX_HEIGHT],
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
      *before = (place.prev, place.next);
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

  /// Checks whether `probe` lies directly behind or directly before the last entry and the kept
  /// upper links are unchanged. Returns on how many levels it has written a place, or `None` if the
  /// search has to start at the head.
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
    let side = probe.compare(key);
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

    let probe_code = probe.code();
    let reach = height.min(levels);
    if behind {
      // On the levels that the last entry has, no other node is as near.
      for before in self.before.iter_mut().take(self.linked) {
        before.0 = last;
      }
      let link0 = list.next(last, 0);
      let after = link0.to();
      let same_after = if after == list.tail() || (P::CODED && link0.code() < probe_code) {
        false
      } else {
        let side = probe.compare(list.key(after));
        let same = side.is_eq();
        let side = if same { list.side(after, stand) } else { side };
        match side {
          cmp::Ordering::Less => return Ok(None),
          cmp::Ordering::Equal => return Err(after),
          cmp::Ordering::Greater => same,
        }
      };
      places[0].write(Place {
        prev: last,
        code: probe_code,
        old: link0,
        next: link0,
        hit: same_after,
      });
      for level in 1..reach {
        let (prev, expected) = self.before[level];
        let cur = list.next(prev, level);
        if cur != expected {
          return Ok(None);
        }
        places[level].write(Place {
          prev,
          code: probe_code,
          old: cur,
          next: cur,
          hit: same_after && cur.to() == after,
        });
      }
    } else {
      let last_link = Link::new(last, code(&list.order, key));
      for before in self.before.iter_mut().take(self.linked) {
        before.1 = last_link;
      }
      let (prev0, expected0) = self.before[0];
      let link0 = list.next(prev0, 0);
      if link0 != expected0 {
        return Ok(None);
      }
      if prev0 != list.head() {
        let side = probe.compare(list.key(prev0));
        let side = if side.is_eq() {
          list.side(prev0, stand)
        } else {
          side
        };
        match side {
          cmp::Ordering::Less => {}
          cmp::Ordering::Equal => return Err(prev0),
          cmp::Ordering::Greater => return Ok(None),
        }
      }
      places[0].write(Place {
        prev: prev0,
        code: probe_code,
        old: link0,
        next: link0,
        hit: same_key,
      });
      for level in 1..reach {
        let (prev, expected) = self.before[level];
        let cur = list.next(prev, level);
        if cur != expected {
          return Ok(None);
        }
        places[level].write(Place {
          prev,
          code: probe_code,
          old: cur,
          next: cur,
          hit: same_key && cur.to() == last,
        });
      }
    }

    if height > levels {
      // As far as the finger knows, there is nothing up there. `find` has looked at the height.
      let start = list.start(probe);
      for place in &mut places[levels..height] {
        place.write(start);
      }
    }
    Ok(Some(height))
  }
}

// SAFETY: Each of the two ways writes a place on every level below `height`: `climb` writes every
// level from `0` to `height`, and `places` does so as for the list itself.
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
