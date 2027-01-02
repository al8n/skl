//! From the head to the place of a key.

use core::{cmp, sync::atomic::Ordering::Relaxed};

use super::{
  node::{Code, Link, Node},
  order::{code, Policy, Probe},
  Entry, List, Memory, Trailer, Word,
};

/// Where a probe stands among the entries that have its key.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Stand {
  Before,
  /// Where the entry with this version stands. If entries have no versions, there is but one.
  At(u64),
  Behind,
}

/// The place of a probe on one level, between two nodes that are neighbours there.
///
/// `old` and `next` lead to the same node. So an entry that is linked at the place always comes
/// between neighbours, whatever an order says.
#[derive(Debug, Clone, Copy)]
pub(super) struct Place {
  /// The last node before the place.
  pub(super) prev: Node,
  /// The code of the probe relative to `prev`.
  pub(super) code: Code,
  /// The link of `prev`, as it was read.
  pub(super) old: Link,
  /// The link that an entry at the place has to have.
  pub(super) next: Link,
  /// Whether `next` leads to an entry with the key of the probe.
  pub(super) hit: bool,
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Where a search begins: every key stands between the head and the tail.
  #[inline(always)]
  pub(super) fn start<P: Probe>(&self, probe: &P) -> Place {
    let end = Link::new(self.tail(), Code::END);
    Place {
      prev: self.head(),
      code: probe.code(0),
      old: end,
      next: end,
      hit: false,
    }
  }

  /// Goes along one level to the place of `probe`. Returns the entry that has its key and version if
  /// it comes to it.
  ///
  /// `place` is the one on the level above, or one that was found on this level before.
  ///
  /// # Safety
  /// `place.prev` is a node of this list other than the tail, and it is higher than `level`.
  #[inline(always)]
  pub(super) unsafe fn walk<P: Probe>(
    &self,
    level: usize,
    probe: &P,
    stand: Stand,
    place: &mut Place,
  ) -> Option<Node> {
    loop {
      let link = self.next(place.prev, level);
      let node = link.to();
      // Never true for the tail, since no code is smaller than its code.
      if P::CODED && link.code() > place.code {
        place.prev = node;
        continue;
      }
      place.old = link;
      if P::CODED && link.code() < place.code || node == self.tail() {
        place.next = link;
        place.hit = false;
        return None;
      }
      // Compared before, and nothing came between.
      if node == place.next.to() {
        return None;
      }

      let key = self.key(node);
      let (side, shared) = probe.compare(key, link.code().columns());
      let hit = side.is_eq();
      let side = if hit { self.side(node, stand) } else { side };
      match side {
        cmp::Ordering::Less => {
          place.prev = node;
          place.code = probe.code(shared);
        }
        cmp::Ordering::Equal => return Some(node),
        cmp::Ordering::Greater => {
          place.next = Link::new(node, code(&self.order, key, shared));
          place.hit = hit;
          return None;
        }
      }
    }
  }

  /// On which side of a probe an entry stands that has its key.
  ///
  /// # Safety
  /// `node` is an entry of this list.
  #[inline(always)]
  pub(super) unsafe fn side(&self, node: Node, stand: Stand) -> cmp::Ordering {
    match stand {
      Stand::Before => cmp::Ordering::Greater,
      Stand::Behind => cmp::Ordering::Less,
      // The newer version stands first.
      Stand::At(version) if VERSIONS => version.cmp(&self.version(node)),
      Stand::At(_) => cmp::Ordering::Equal,
    }
  }

  /// On how many levels a search goes through the list.
  ///
  /// `Relaxed`, because the head has a link on every level, and each of them is acquired by itself.
  /// An outdated height makes a search longer, not wrong.
  #[inline(always)]
  pub(super) fn levels(&self) -> usize {
    self.header().height.load(Relaxed) as usize
  }

  /// Goes down to the place of `probe` on the lowest level. `note` gets the place on every level that
  /// the search comes to, the highest first. Fails with the entry that has the key and the version,
  /// as soon as it comes to it.
  #[inline(always)]
  pub(super) fn search<P: Probe>(
    &self,
    probe: &P,
    stand: Stand,
    note: impl FnMut(usize, &Place),
  ) -> Result<Place, Node> {
    let start = self.start(probe);
    // SAFETY: The list has these levels.
    unsafe { self.descend(start, self.levels(), probe, stand, note) }
  }

  /// Does the same on the lowest `levels` levels, for somebody who has to know how many they are.
  ///
  /// # Safety
  /// - `place` is the [`start`](Self::start) of this probe.
  /// - `levels` is no more than [`MAX_HEIGHT`](super::MAX_HEIGHT).
  #[inline(always)]
  pub(super) unsafe fn descend<P: Probe>(
    &self,
    mut place: Place,
    levels: usize,
    probe: &P,
    stand: Stand,
    mut note: impl FnMut(usize, &Place),
  ) -> Result<Place, Node> {
    for level in (0..levels).rev() {
      // The head has every level. Another node was reached by a link on this level or on a higher
      // one, so it has this one.
      if let Some(node) = self.walk(level, probe, stand, &mut place) {
        return Err(node);
      }
      note(level, &place);
    }
    Ok(place)
  }

  /// The first equivalent entry at or after the probe that the version sees, even if removed or
  /// invalid. An exact hit already satisfies both conditions.
  #[inline]
  pub(crate) fn get<P: Probe>(
    &self,
    probe: &P,
    version: u64,
  ) -> Option<Entry<'_, O, M, VERSIONS, T>> {
    let node = match self.search(probe, Stand::At(version), |_, _| {}) {
      Ok(place) if place.hit => place.next.to(),
      // SAFETY: The search leads to an entry or the tail.
      Ok(place) if O::COARSER => unsafe { self.first_same(place.next.to(), probe, version) }?,
      Ok(_) => return None,
      Err(node) => node,
    };
    // SAFETY: The key of this node was compared, so it is an entry.
    Some(unsafe { self.entry(node) })
  }

  /// The entry with exactly this key and version, even if removed or invalid. [`get`](Self::get)
  /// also finds an older version, and another key that is the same for a reader.
  #[inline]
  pub(crate) fn get_exact<P: Probe>(
    &self,
    probe: &P,
    version: u64,
  ) -> Option<Entry<'_, O, M, VERSIONS, T>> {
    let node = self.search(probe, Stand::At(version), |_, _| {}).err()?;
    // SAFETY: The key of this node was compared, so it is an entry.
    Some(unsafe { self.entry(node) })
  }

  /// The first entry from `node` on that is the same as the probe for a reader and that the version
  /// sees.
  ///
  /// # Safety
  /// `node` is an entry of this list or its tail.
  #[inline(always)]
  pub(super) unsafe fn first_same<P: Probe>(
    &self,
    mut node: Node,
    probe: &P,
    version: u64,
  ) -> Option<Node> {
    // Each lowest link leads to an entry or the tail.
    while node != self.tail() && probe.same(self.key(node)) {
      if !VERSIONS || self.version(node) <= version {
        return Some(node);
      }
      // Every entry has the lowest link.
      node = self.next(node, 0).to();
    }
    None
  }

  /// A removal or an invalid trailer hides the rest of the group. Only a hit needs the clock.
  #[inline]
  pub(crate) fn get_visible<P: Probe>(
    &self,
    probe: &P,
    version: u64,
  ) -> Option<Entry<'_, O, M, VERSIONS, T>> {
    self
      .get(probe, version)
      .filter(|entry| entry.is_there(T::now()))
  }
}
