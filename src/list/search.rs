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
      let _ = core::hint::black_box(probe.compare(key, link.code().columns()));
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
  unsafe fn side(&self, node: Node, stand: Stand) -> cmp::Ordering {
    match stand {
      Stand::Before => cmp::Ordering::Greater,
      Stand::Behind => cmp::Ordering::Less,
      // The newer version stands first.
      Stand::At(version) if VERSIONS => version.cmp(&self.version(node)),
      Stand::At(_) => cmp::Ordering::Equal,
    }
  }

  /// Goes down to the place of `probe` on the lowest level. `note` gets the place on every level that
  /// the search comes to, the highest first. Fails with the entry that has the key and the version,
  /// as soon as it comes to it.
  #[inline(always)]
  pub(super) fn search<P: Probe>(
    &self,
    probe: &P,
    stand: Stand,
    mut note: impl FnMut(usize, &Place),
  ) -> Result<Place, Node> {
    let mut place = self.start(probe);
    // `Relaxed`, because the head has a link on every level, and each of them is acquired by itself.
    // An outdated height makes a search longer, not wrong.
    let height = self.header().height.load(Relaxed) as usize;
    for level in (0..height).rev() {
      // SAFETY: The head has every level. Another node was reached by a link on this level or on a
      // higher one, so it has this one.
      if let Some(node) = unsafe { self.walk(level, probe, stand, &mut place) } {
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
      Ok(place) if O::COARSER => {
        let mut node = place.next.to();
        loop {
          // SAFETY: The search and each lowest link lead to an entry or the tail.
          if node == self.tail() || !probe.same(unsafe { self.key(node) }) {
            return None;
          }
          // SAFETY: The tail was excluded above.
          if !VERSIONS || unsafe { self.version(node) } <= version {
            break node;
          }
          // SAFETY: Every entry has the lowest link.
          node = unsafe { self.next(node, 0) }.to();
        }
      }
      Ok(_) => return None,
      Err(node) => node,
    };
    // SAFETY: The key of this node was compared, so it is an entry.
    Some(unsafe { self.entry(node) })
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
