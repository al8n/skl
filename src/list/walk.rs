//! From entry to entry, in both directions.

use core::{mem, ops::Bound, sync::atomic::Ordering::Acquire};

use super::{
  node::{Code, Link, Node, MOST},
  order::{code, Policy, Probe},
  search::{Place, Stand},
  Entry, List, Memory, Trailer, Word,
};

/// An end of a range: a place before all entries with a key, or behind them all.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Edge<P> {
  probe: P,
  behind: bool,
}

impl<P: Probe> Edge<P> {
  /// Where a range begins, `None` for the beginning of the list.
  #[inline]
  pub(crate) fn start(bound: Bound<P>) -> Option<Self> {
    match bound {
      Bound::Included(probe) => Some(Self {
        probe,
        behind: false,
      }),
      Bound::Excluded(probe) => Some(Self {
        probe,
        behind: true,
      }),
      Bound::Unbounded => None,
    }
  }

  /// Where a range ends, `None` for the end of the list.
  #[inline]
  pub(crate) fn end(bound: Bound<P>) -> Option<Self> {
    match bound {
      Bound::Included(probe) => Some(Self {
        probe,
        behind: true,
      }),
      Bound::Excluded(probe) => Some(Self {
        probe,
        behind: false,
      }),
      Bound::Unbounded => None,
    }
  }

  /// Returns whether a key stands before this edge, and how many columns both have in common. At
  /// least `known` are known to be the same.
  #[inline(always)]
  fn is_behind(&self, key: &[u8], known: u32) -> (bool, u32) {
    let (side, shared) = self.probe.compare(key, known);
    (side.is_lt() || self.behind && side.is_eq(), shared)
  }
}

/// A walk over the entries between two edges, from both of its ends.
///
/// The first entry that `version` sees in each equivalent group inside the range represents that
/// group, even if removed or invalid. Only `ALL` returns those and the rest of each group.
///
/// It does not have the edges. Whoever has them gives the same ones to every call.
///
/// An entry that another thread inserts meanwhile is on the way, or it is not. None comes twice.
///
/// A step or a seek asks the order and the trailers, and they can panic. The walk is then where it
/// was, and it can be used again.
pub(crate) struct Walk<'a, O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer = ()> {
  list: &'a List<O, M, VERSIONS, T>,
  version: u64,
  now: T::Now,
  /// The entries that came last from the two ends.
  front: Option<Entry<'a, O, M, VERSIONS, T>>,
  back: Option<Entry<'a, O, M, VERSIONS, T>>,
  /// The code of the far edge relative to `front`.
  limit: Code,
  /// How many columns the near edge has in common with `back`.
  shared: u32,
  finished: bool,
}

impl<O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer> Clone
  for Walk<'_, O, M, VERSIONS, ALL, T>
{
  #[inline]
  fn clone(&self) -> Self {
    *self
  }
}

impl<O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer> Copy
  for Walk<'_, O, M, VERSIONS, ALL, T>
{
}

/// A step that is not finished.
///
/// The walk looks at one entry after the other, and notes at once what it learns about its edges.
/// Then it asks the order and the trailer whether the entry is the next one. If one of them panics,
/// the notes belong to an entry that the walk has not come to, and with them it would end too early.
/// So this takes them back.
///
/// It costs nothing where nothing can panic. Notes in locals, stored when the step is finished, would
/// be simpler, but then a walk back needs up to 5 % more instructions.
struct Step<'w, 'a, O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer> {
  walk: &'w mut Walk<'a, O, M, VERSIONS, ALL, T>,
  limit: Code,
  shared: u32,
}

impl<O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer> Drop
  for Step<'_, '_, O, M, VERSIONS, ALL, T>
{
  #[inline]
  fn drop(&mut self) {
    self.walk.limit = self.limit;
    self.walk.shared = self.shared;
  }
}

impl<'a, O, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer>
  Walk<'a, O, M, VERSIONS, ALL, T>
{
  #[inline]
  pub(crate) fn new(list: &'a List<O, M, VERSIONS, T>, version: u64) -> Self {
    Self::at(list, version, T::now())
  }

  /// Both ends and every seek use this same observation of the clock.
  #[inline]
  pub(crate) const fn at(list: &'a List<O, M, VERSIONS, T>, version: u64, now: T::Now) -> Self {
    Self {
      list,
      version,
      now,
      front: None,
      back: None,
      limit: Code::END,
      shared: 0,
      finished: false,
    }
  }

  /// Returns the entry that came last from the front.
  #[inline]
  pub(crate) const fn front(&self) -> Option<&Entry<'a, O, M, VERSIONS, T>> {
    self.front.as_ref()
  }

  /// Returns the entry that came last from the back.
  #[inline]
  pub(crate) const fn back(&self) -> Option<&Entry<'a, O, M, VERSIONS, T>> {
    self.back.as_ref()
  }

  /// Starts again.
  #[inline]
  pub(crate) fn reset(&mut self) {
    *self = Self::at(self.list, self.version, self.now);
  }

  fn finish(&mut self) {
    self.reset();
    self.finished = true;
  }

  /// Looks for the next entry. If that panics, the walk is what it was.
  #[inline(always)]
  fn step<R>(&mut self, look: impl FnOnce(&mut Self) -> R) -> R {
    let step = Step {
      limit: self.limit,
      shared: self.shared,
      walk: self,
    };
    let found = look(step.walk);
    // It is finished, so nothing is taken back.
    mem::forget(step);
    found
  }
}

impl<'a, O: Policy, M: Memory, const VERSIONS: bool, const ALL: bool, T: Trailer>
  Walk<'a, O, M, VERSIONS, ALL, T>
{
  /// A walk that has come to `entry` from the front. It goes on with the next key, or with the next
  /// entry if it gets all of them.
  #[inline]
  pub(crate) fn behind<P: Probe>(
    entry: Entry<'a, O, M, VERSIONS, T>,
    version: u64,
    now: T::Now,
    end: Option<&Edge<P>>,
  ) -> Self {
    let limit = end.map_or(Code::END, |end| {
      end.probe.code(end.is_behind(entry.key(), 0).1)
    });
    Self {
      front: Some(entry),
      limit,
      ..Self::at(entry.list, version, now)
    }
  }

  /// A walk that has come to `entry` from the back.
  #[inline]
  pub(crate) fn before<P: Probe>(
    entry: Entry<'a, O, M, VERSIONS, T>,
    version: u64,
    now: T::Now,
    start: Option<&Edge<P>>,
  ) -> Self {
    let shared = start.map_or(0, |start| start.is_behind(entry.key(), 0).1);
    Self {
      back: Some(entry),
      shared,
      ..Self::at(entry.list, version, now)
    }
  }

  /// Returns the next entry from the front.
  #[inline]
  pub(crate) fn next<P: Probe>(
    &mut self,
    start: Option<&Edge<P>>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    if self.finished {
      return None;
    }
    let first = match (&self.front, start) {
      (None, Some(start)) => Some(self.list.first(start, self.version)),
      (None, None) => {
        self.limit = end.map_or(Code::END, |end| end.probe.code(0));
        None
      }
      (Some(_), _) => None,
    };
    self.forward(first, end)
  }

  /// Returns the next entry from the back.
  #[inline]
  pub(crate) fn next_back<P: Probe>(
    &mut self,
    start: Option<&Edge<P>>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    if self.finished {
      return None;
    }
    let first = match self.back {
      Some(_) => None,
      None => Some(self.list.last(end)),
    };
    let next = self.step(|walk| walk.backward(first, start));
    if next.is_some() {
      self.back = next;
    } else {
      self.finish();
    }
    next
  }

  /// Starts again with the first entry behind `edge` that is between the two others. The front goes
  /// on behind it, and the back begins at the end.
  pub(crate) fn seek_forward<Q: Probe, P: Probe>(
    &mut self,
    edge: Option<&Edge<Q>>,
    start: Option<&Edge<P>>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    let list = self.list;
    // This walk stays as it is until the new one has found its first entry.
    let mut walk = Self::at(list, self.version, self.now);
    let next = if let Some(edge) = edge {
      let mut first = list.first(edge, self.version);
      if let Some(start) = start {
        // SAFETY: Neither end of the list, so an entry.
        if first != list.tail() && start.is_behind(unsafe { list.key(first) }, 0).0 {
          first = list.first(start, self.version);
        }
      }
      walk.forward(Some(first), end)
    } else {
      walk.next(start, end)
    };
    *self = walk;
    next
  }

  /// Starts again with the last entry before `edge` that is between the two others. The front goes on
  /// behind it, and the back begins at the end.
  pub(crate) fn seek_backward<Q: Probe, P: Probe>(
    &mut self,
    edge: Option<&Edge<Q>>,
    start: Option<&Edge<P>>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    let list = self.list;
    let mut last = list.last(edge);
    if let Some(end) = end {
      // SAFETY: Neither end of the list, so an entry.
      if last != list.head() && !end.is_behind(unsafe { list.key(last) }, 0).0 {
        last = list.last(Some(end));
      }
    }
    let found = Self::at(list, self.version, self.now).backward(Some(last), start);
    match found {
      Some(entry) => *self = Self::behind(entry, self.version, self.now, end),
      None => self.finish(),
    }
    found
  }

  /// Goes forward to the next entry that belongs to the walk, from `front`, or from `first`, which
  /// can be the tail. Makes it the new `front`.
  #[inline(always)]
  fn forward<P: Probe>(
    &mut self,
    first: Option<Node>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    let next = self.step(|walk| walk.find_forward(first, end));
    if next.is_some() {
      self.front = next;
    } else {
      self.finish();
    }
    next
  }

  #[inline(always)]
  fn find_forward<P: Probe>(
    &mut self,
    mut first: Option<Node>,
    end: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    let list = self.list;
    // An entry that came from the back stands before the far edge. It is on this way, because no
    // entry is ever unlinked.
    let (stop, end) = match &self.back {
      Some(back) => (back.node, None),
      None => (list.tail(), end),
    };
    let mut at = self.front.as_ref().map_or(list.head(), |front| front.node);
    // Whether it is known what the walk gets of the key of `at`. More entries can have it, and it
    // does not get those.
    let mut settled = self.front.is_some();

    loop {
      let link = match first {
        Some(node) => Link::new(node, Code::END),
        // SAFETY: `at` is the head or an entry, and those are on the lowest level.
        None => unsafe { list.next(at, 0) },
      };
      let node = link.to();
      if node == stop || node == list.tail() {
        return None;
      }
      // SAFETY of all blocks from here on: `node` is an entry, since it is neither end of the list,
      // and `at` is one if `settled` says that it was looked at.
      if let Some(end) = end {
        // The code decides, as in a search. There is none for the first entry.
        if !P::CODED || first.is_some() || link.code() == self.limit {
          let known = if !P::CODED || first.is_some() {
            0
          } else {
            link.code().columns()
          };
          let (inside, shared) = end.is_behind(unsafe { list.key(node) }, known);
          if !inside {
            return None;
          }
          self.limit = end.probe.code(shared);
        } else if link.code() < self.limit {
          return None;
        }
      }
      first = None;

      let before = core::mem::replace(&mut at, node);
      if VERSIONS || O::COARSER {
        if settled && !ALL {
          if unsafe { list.same_key(before, link, node) } {
            continue;
          }
          settled = false;
        }
        if VERSIONS && unsafe { list.version(node) } > self.version {
          continue;
        }
      }
      let entry = unsafe { list.entry(node) };
      if !ALL {
        settled = true;
        if !entry.is_there(self.now) {
          continue;
        }
        if let (true, Some(back)) = (VERSIONS || O::COARSER, &self.back) {
          // Another entry of the group that came last from the back.
          let same = if O::COARSER {
            list.order.equivalent(entry.key(), back.key())
          } else {
            list.order.compare(entry.key(), back.key()).is_eq()
          };
          if same {
            return None;
          }
        }
      }
      return Some(entry);
    }
  }

  /// Goes backward to the next entry that belongs to the walk, from `back`, or from `first`, which
  /// can be the head.
  #[inline(always)]
  fn backward<P: Probe>(
    &mut self,
    mut first: Option<Node>,
    start: Option<&Edge<P>>,
  ) -> Option<Entry<'a, O, M, VERSIONS, T>> {
    let list = self.list;
    // As in `find_forward`: `before` leaves out no entry either.
    let (stop, start) = match &self.front {
      Some(front) => (front.node, None),
      None => (list.head(), start),
    };
    let mut at = self.back.as_ref().map_or(list.tail(), |back| back.node);
    let mut settled = self.back.is_some();

    loop {
      let (node, link) = match first {
        Some(node) => (node, Link::new(at, Code::END)),
        // SAFETY: `at` is an entry: the walk has come to it.
        None => unsafe { list.before(at) },
      };
      if node == stop || node == list.head() {
        return None;
      }
      // SAFETY of all blocks from here on: `node` is an entry, since it is neither end of the list,
      // and `at` is one if `settled` says that it was looked at.
      if let Some(start) = start {
        let inside = if first.is_some() {
          let (outside, shared) = start.is_behind(unsafe { list.key(node) }, 0);
          self.shared = shared;
          !outside
        } else {
          unsafe { self.stays_behind(start, node, link.code()) }
        };
        if !inside {
          return None;
        }
      }
      first = None;

      let behind = core::mem::replace(&mut at, node);
      if VERSIONS || O::COARSER {
        if settled && !ALL {
          if unsafe { list.same_key(node, link, behind) } {
            continue;
          }
          settled = false;
        }
        if VERSIONS && unsafe { list.version(node) } > self.version {
          continue;
        }
        if !ALL {
          // The first visible member of this group comes last this way. Across distinct keys
          // versions need not be monotone. Remember the edge state at the candidate too, since
          // the next call resumes there even if we pass over newer entries before it.
          let mut candidate = (at, self.shared);
          loop {
            let (newer, link) = unsafe { list.before(at) };
            if newer == stop && self.front.is_some() {
              // The newest one, if it has this key, came from the front.
              if unsafe { list.same_key(newer, link, at) } {
                return None;
              }
              break;
            }
            if newer == list.head() || !unsafe { list.same_key(newer, link, at) } {
              break;
            }
            if O::COARSER {
              if let Some(start) = start {
                if !unsafe { self.stays_behind(start, newer, link.code()) } {
                  break;
                }
              }
            }
            at = newer;
            if VERSIONS && unsafe { list.version(newer) } > self.version {
              if O::COARSER {
                continue;
              }
              break;
            }
            candidate = (at, self.shared);
          }
          (at, self.shared) = candidate;
        }
      }
      let entry = unsafe { list.entry(at) };
      if !ALL {
        settled = true;
        if !entry.is_there(self.now) {
          continue;
        }
      }
      return Some(entry);
    }
  }

  /// Returns whether an entry stands behind the near edge as the one behind it does, to which it has
  /// a link with this code.
  ///
  /// Say that the edge and the entry behind have the first `s` columns in common, and the two entries
  /// the first `c`. If `c` is larger, then the edge parts from both entries in the same column, and
  /// stands before both. If `s` is larger, then this entry parts from the edge and the other one, and
  /// stands before both. If they are the same, the next column decides. Each time that the answer is
  /// yes, the edge has as many columns in common with this entry as with the one behind.
  ///
  /// # Safety
  /// `node` is an entry of the list.
  #[inline(always)]
  unsafe fn stays_behind<P: Probe>(&mut self, edge: &Edge<P>, node: Node, link: Code) -> bool {
    let key = self.list.key(node);
    let mut known = 0;
    if P::CODED && O::DIRECTION.is_some() {
      let common = link.shared();
      if common != self.shared {
        return common > self.shared;
      }
      let its = code(&self.list.order, key, common);
      let that_of_the_edge = edge.probe.code(common);
      if its != that_of_the_edge {
        // The larger code is the earlier key.
        return its < that_of_the_edge;
      }
      known = its.columns();
    }
    let (outside, shared) = edge.is_behind(key, known);
    self.shared = shared;
    !outside
  }
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Returns the first entry behind an edge, or the tail. Newer versions than `version` of the key of
  /// the edge can be left out.
  #[inline]
  fn first<P: Probe>(&self, edge: &Edge<P>, version: u64) -> Node {
    let stand = if edge.behind {
      Stand::Behind
    } else if P::CODED {
      Stand::At(version)
    } else {
      Stand::Before
    };
    match self.search(&edge.probe, stand, |_, _| {}) {
      Ok(place) => place.next.to(),
      Err(node) => node,
    }
  }

  /// Returns the last entry before an edge, or before the end of the list. It can be the head.
  #[inline]
  fn last<P: Probe>(&self, edge: Option<&Edge<P>>) -> Node {
    let Some(edge) = edge else {
      // SAFETY: The tail has a way back.
      return unsafe { self.before(self.tail()) }.0;
    };
    let stand = if edge.behind {
      Stand::Behind
    } else {
      Stand::Before
    };
    // No entry stands at an edge, so the search comes to the end.
    let (Ok(Place { prev: node, .. }) | Err(node)) = self.search(&edge.probe, stand, |_, _| {});
    node
  }

  /// Returns the node directly before another one on the lowest level, and its link to that one.
  ///
  /// # Safety
  /// `node` is an entry of this list or its tail.
  #[inline(always)]
  unsafe fn before(&self, node: Node) -> (Node, Link) {
    let mut prev = Node(self.back(node).load(Acquire));
    loop {
      let link = self.next(prev, 0);
      if link.to() == node {
        return (prev, link);
      }
      // An entry came between, and the way back does not lead to it yet.
      prev = link.to();
    }
  }

  /// Returns whether two entries have the same key. `link` was the link of the first when the second
  /// was behind it, or is any that it has had since.
  ///
  /// # Safety
  /// Both are entries of this list, the first before the second.
  #[inline(always)]
  unsafe fn same_key(&self, first: Node, link: Link, second: Node) -> bool {
    if O::COARSER {
      self.order.equivalent(self.key(first), self.key(second))
    } else if O::DIRECTION.is_some() {
      // Everything between two entries with the same key has this key too.
      link.code() == Code::SAME && self.key(first) == self.key(second)
    } else {
      self
        .order
        .compare(self.key(first), self.key(second))
        .is_eq()
    }
  }
}

const _: () = assert!(MOST == Code::SAME.shared());
