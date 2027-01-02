//! From entry to entry, in both directions.

use core::{ops::Bound, sync::atomic::Ordering::Acquire};

use super::{
  node::{Code, Link, Node},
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

  /// Returns whether a key stands before this edge.
  #[inline(always)]
  fn is_behind(&self, key: &[u8]) -> bool {
    let side = self.probe.compare(key);
    side.is_lt() || self.behind && side.is_eq()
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
  /// The code of `front`'s key when skipping older versions of the same key.
  front_code: Code,
  /// A node directly before `back` already proven to have a different key.
  back_prev: Node,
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
      front_code: Code::END,
      back_prev: Node(0),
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

  #[cold]
  #[inline(never)]
  fn finish(&mut self) {
    self.reset();
    self.finished = true;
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
    _end: Option<&Edge<P>>,
  ) -> Self {
    let front_code = if VERSIONS && !ALL && !O::COARSER {
      code(&entry.list.order, entry.key())
    } else {
      Code::END
    };
    Self {
      front: Some(entry),
      front_code,
      ..Self::at(entry.list, version, now)
    }
  }

  /// A walk that has come to `entry` from the back.
  #[inline]
  pub(crate) fn before<P: Probe>(
    entry: Entry<'a, O, M, VERSIONS, T>,
    version: u64,
    now: T::Now,
    _start: Option<&Edge<P>>,
  ) -> Self {
    Self {
      back: Some(entry),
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
      _ => None,
    };
    self.forward(first, end)
  }

  /// Returns the next entry from the back.
  #[inline(always)]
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
    let next = self.backward(first, start);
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
        if first != list.tail() && start.is_behind(unsafe { list.key(first) }) {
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
      if last != list.head() && !end.is_behind(unsafe { list.key(last) }) {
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
    let next = self.find_forward(first, end);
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
    let mut prev_code = self.front_code;
    let limit = end.map_or(Code::END, |end| end.probe.code());

    loop {
      let link = match first {
        Some(node) => Link::new(node, Code::END),
        // SAFETY: `at` is the head or an entry, and those are on the lowest level.
        None => unsafe { list.next(at, 0) },
      };
      let node = link.to();
      if node == stop || node == list.tail() {
        break None;
      }
      // SAFETY of all blocks from here on: `node` is an entry, since it is neither end of the list,
      // and `at` is one if `settled` says that it was looked at.
      if let Some(end) = end {
        // The code decides, as in a search. There is none for the first entry.
        if !P::CODED || first.is_some() || link.code() == limit {
          if !end.is_behind(unsafe { list.key(node) }) {
            break None;
          }
        } else if link.code() < limit {
          break None;
        }
      }
      let from_first = first.is_some();
      first = None;

      let before = core::mem::replace(&mut at, node);
      if VERSIONS || O::COARSER {
        if settled && !ALL {
          let same = if !O::COARSER && !from_first && link.code() != prev_code {
            false
          } else {
            unsafe { list.same_key(before, node) }
          };
          if same {
            continue;
          }
          settled = false;
        }
        if VERSIONS && !ALL && !O::COARSER {
          prev_code = if from_first {
            code(&list.order, unsafe { list.key(node) })
          } else {
            link.code()
          };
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
          if list.same_entry_key(entry.key(), back.key()) {
            break None;
          }
        }
      }
      if VERSIONS && !ALL && !O::COARSER {
        self.front_code = prev_code;
      }
      break Some(entry);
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
    let mut back_prev = self.back_prev;
    let start_code = start.map_or(Code::END, |start| start.probe.code());

    'walk: loop {
      let node = match first {
        Some(node) => node,
        // SAFETY: `at` is an entry: the walk has come to it.
        None => unsafe { list.before(at) }.0,
      };
      if node == stop || node == list.head() {
        break None;
      }
      // SAFETY of all blocks from here on: `node` is an entry, since it is neither end of the list,
      // and `at` is one if `settled` says that it was looked at.
      if let Some(start) = start {
        if !unsafe { list.stays_behind(start, start_code, node) } {
          break None;
        }
      }
      let from_first = first.is_some();
      first = None;

      let behind = core::mem::replace(&mut at, node);
      let mut next_prev = Node(0);
      if VERSIONS || O::COARSER {
        if settled && !ALL {
          let distinct = VERSIONS && !O::COARSER && !from_first && node == back_prev;
          if !distinct && unsafe { list.same_key(node, behind) } {
            continue;
          }
          settled = false;
        }
        back_prev = Node(0);
        if VERSIONS && unsafe { list.version(node) } > self.version {
          continue;
        }
        if !ALL {
          // The first visible member of this group comes last this way. Across distinct keys
          // versions need not be monotone.
          let mut candidate = at;
          loop {
            let newer = unsafe { list.before(at) }.0;
            if newer == stop && self.front.is_some() {
              // The newest one, if it has this key, came from the front.
              if unsafe { list.same_key(newer, at) } {
                break 'walk None;
              }
              break;
            }
            if newer == list.head() {
              break;
            }
            if !unsafe { list.same_key(newer, at) } {
              if VERSIONS && !O::COARSER && at == candidate {
                next_prev = newer;
              }
              break;
            }
            if O::COARSER {
              if let Some(start) = start {
                if !unsafe { list.stays_behind(start, start_code, newer) } {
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
            candidate = at;
          }
          at = candidate;
        }
      }
      let entry = unsafe { list.entry(at) };
      if !ALL {
        settled = true;
        if !entry.is_there(self.now) {
          back_prev = next_prev;
          continue;
        }
      }
      if VERSIONS && !ALL && !O::COARSER {
        self.back_prev = next_prev;
      }
      break Some(entry);
    }
  }
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Returns whether an entry stands behind the near edge.
  ///
  /// # Safety
  /// `node` is an entry of the list.
  #[inline(always)]
  unsafe fn stays_behind<P: Probe>(&self, edge: &Edge<P>, start_code: Code, node: Node) -> bool {
    let key = self.key(node);
    if P::CODED {
      let its = code(&self.order, key);
      if its != start_code {
        // The larger code is the earlier key.
        return its < start_code;
      }
    }
    !edge.is_behind(key)
  }

  /// Returns the first entry behind an edge, or the tail. Newer versions than `version` of the key of
  /// the edge can be left out.
  #[inline(never)]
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
  #[inline(never)]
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

  /// Returns whether two entry keys belong to the same group when the two ends of a walk meet.
  #[cold]
  #[inline(never)]
  fn same_entry_key(&self, a: &[u8], b: &[u8]) -> bool {
    if O::COARSER {
      self.order.equivalent(a, b)
    } else if O::DIRECTION.is_some() {
      a == b
    } else {
      self.order.compare(a, b).is_eq()
    }
  }

  /// Returns whether two entries have the same key.
  ///
  /// # Safety
  /// Both are entries of this list, the first before the second.
  #[inline(always)]
  unsafe fn same_key(&self, first: Node, second: Node) -> bool {
    if O::COARSER {
      self.order.equivalent(self.key(first), self.key(second))
    } else if O::DIRECTION.is_some() {
      eq_bytes(self.key(first), self.key(second))
    } else {
      self
        .order
        .compare(self.key(first), self.key(second))
        .is_eq()
    }
  }
}

/// Checks byte equality cheaply from the end first so neighbouring keys in a sorted list diverge
/// without scanning a shared prefix or calling `bcmp`.
#[inline(always)]
fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
  if a.len() != b.len() {
    return false;
  }
  if let (Some(x), Some(y)) = (a.last_chunk::<8>(), b.last_chunk::<8>()) {
    if u64::from_ne_bytes(*x) != u64::from_ne_bytes(*y) {
      return false;
    }
  }
  eq_bytes_rest(a, b)
}

#[cold]
#[inline(never)]
fn eq_bytes_rest(a: &[u8], b: &[u8]) -> bool {
  a == b
}
