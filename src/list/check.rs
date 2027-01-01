//! Whether a list is one.

use core::{cmp, fmt, sync::atomic::Ordering::Relaxed};

use rarena_allocator::segment::AnySegment;

use super::{
  memory::BLOCK,
  node::{compare, key_at, Code, Node, BACK, LINK, VERSION},
  order::{code, Policy},
  List, Memory, Trailer, Word, MAX_HEIGHT,
};

/// What is wrong with a map, and where.
///
/// A `node` is the place of an entry in the memory of the map, in bytes from its beginning. The
/// lowest `level` is 0. Both are for a report; a program can do nothing with them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
#[allow(
  missing_docs,
  reason = "the fields are always the same two, and the type says what they are"
)]
pub enum Damage {
  /// A link leads to a place where no entry can be, or to one that is not on this level.
  Node { level: u32, node: u32 },
  /// The key or the value of an entry does not lie in the memory of the map.
  Bytes { node: u32 },
  /// The key or the value of an entry is no valid one of its type.
  Invalid { node: u32 },
  /// An entry does not stand behind the one that leads to it.
  Order { level: u32, node: u32 },
  /// The link to an entry does not say how its key differs from the one before.
  Code { level: u32, node: u32 },
  /// An entry is not on the level below this one, or stands elsewhere there.
  Below { level: u32, node: u32 },
  /// The way back from an entry, or from the end, does not lead to the entry before it.
  Back { node: u32 },
  /// The version of an entry is not between those that the map names as the oldest and the newest.
  Version { node: u32 },
  /// The map has another height, or another number of entries, than it says: these.
  Header { height: u32, len: u32 },
}

impl Damage {
  /// A list has other numbers in its header than these. Neither is ever more than a `u32` can count.
  pub(super) const fn header(height: usize, len: usize) -> Self {
    Self::Header {
      height: height as u32,
      len: len as u32,
    }
  }
}

impl fmt::Display for Damage {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("the map is damaged: ")?;
    match self {
      Self::Node { level, node } => write!(
        f,
        "a link of level {level} leads to byte {node}, where no entry is"
      ),
      Self::Bytes { node } => write!(f, "the entry at byte {node} ends outside of the map"),
      Self::Invalid { node } => write!(
        f,
        "the entry at byte {node} has a key or a value that is none of its type"
      ),
      Self::Order { level, node } => write!(
        f,
        "the entry at byte {node} is in the wrong place on level {level}"
      ),
      Self::Code { level, node } => write!(
        f,
        "the link of level {level} to byte {node} says something wrong about its key"
      ),
      Self::Below { level, node } => write!(
        f,
        "the entry at byte {node} is on level {level} and not on the one below"
      ),
      Self::Back { node } => write!(
        f,
        "the way back from byte {node} does not lead to the entry before it"
      ),
      Self::Version { node } => write!(
        f,
        "the entry at byte {node} has a version that the map does not know of"
      ),
      Self::Header { height, len } => write!(
        f,
        "it has {len} entries on {height} levels, and it says something else"
      ),
    }
  }
}

impl core::error::Error for Damage {}

/// Whether the disk has a map as it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum State {
  /// Nobody has changed the map since it was [flushed](crate::SkipMap::flush).
  Flushed,
  /// The map has changed since, or it was never flushed. A map without a file is always in this
  /// state.
  Unflushed,
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Looks at every link of the list, and wants everything to be right, also what only lags behind
  /// when a process ends.
  #[cfg(test)]
  pub(crate) fn check(&self) -> Result<(), Damage> {
    if let Some(behind) = self.inspect(|_| true, |_| true)? {
      return Err(behind);
    }
    let height = self.tallest();
    if self.levels() != height {
      return Err(Damage::header(height, self.len()));
    }
    Ok(())
  }

  /// Looks at every link of the list. Nothing is read that does not lie in the arena, whatever the
  /// links say.
  ///
  /// `is_key` and `is_value` say whether these bytes are one. No key goes to the order before `is_key`
  /// has seen it.
  ///
  /// Returns `Some` if something lags behind. That is what the end of a process leaves, and it harms
  /// no reader: see [`file`](super::file).
  ///
  /// While another thread inserts, it can find damage where there is none.
  pub(crate) fn inspect(
    &self,
    is_key: impl Fn(&[u8]) -> bool,
    is_value: impl Fn(&[u8]) -> bool,
  ) -> Result<Option<Damage>, Damage> {
    let tail = self.tail();
    let (mut height, mut len) = (1, 0);
    let mut behind = None;
    for level in 0..MAX_HEIGHT {
      let here = level as u32;
      let mut prev = self.head();
      // On the lowest level, the node before `prev`.
      let mut before_prev = None;
      let mut before: Option<(&[u8], u64)> = None;
      let mut below = self.head();
      loop {
        // SAFETY: The head has every level, and `checked` has looked for it in any other node.
        let link = unsafe { self.next(prev, level) };
        let node = link.to();
        if node == tail {
          if link.code() != Code::END {
            return Err(Damage::Code {
              level: here,
              node: node.0,
            });
          }
          break;
        }

        let at = node.0;
        let (key, version) = self.checked(level, node)?;
        // Whether the bytes are a key is asked once, on the lowest level. So on the others it comes
        // first that the entry is on the level below.
        if level == 0 && !is_key(key) {
          return Err(Damage::Invalid { node: at });
        }
        // Each step on this level is one or more on the level below. That one has come to its end, so
        // this one does too.
        if level > 0 {
          loop {
            // SAFETY: The level below has been looked at, and `below` is on it.
            below = unsafe { self.next(below, level - 1) }.to();
            if below == node {
              break;
            }
            if below == tail {
              return Err(Damage::Below {
                level: here,
                node: at,
              });
            }
          }
        }
        let (side, shared) = match before {
          Some((key_before, version_before)) => {
            let (_, shared) = compare(key_before, key, 0);
            let side = self.order.compare(key_before, key);
            (side.then(version.cmp(&version_before)), shared)
          }
          None => (cmp::Ordering::Less, 0),
        };
        if side.is_ge() {
          return Err(Damage::Order {
            level: here,
            node: at,
          });
        }
        if link.code() != code(&self.order, key, shared) {
          return Err(Damage::Code {
            level: here,
            node: at,
          });
        }
        height = level + 1;

        if level == 0 {
          self.check_entry(node, version, &is_value)?;
          // This also ends a walk that would go round and round, if the order has nothing against it:
          // the first entry of a ring is reached from two sides, and has one way back.
          behind = behind.or(self.check_back(node, prev, before_prev)?);
          before_prev = Some(prev);
          len += 1;
        }
        prev = node;
        before = Some((key, version));
      }
      if level == 0 {
        behind = behind.or(self.check_back(tail, prev, before_prev)?);
      }
    }

    // An entry is linked first. Then it is counted, and then the height is raised. So neither number
    // is ever too large.
    let header = self.header();
    let said = (
      header.height.load(Relaxed) as usize,
      header.counts.len.load(Relaxed) as usize,
    );
    let damage = Damage::header(height, len);
    if said.0 == 0 || said.0 > height || said.1 > len {
      return Err(damage);
    }
    // A height that is too small is nothing to report. A search begins lower then, and it finds the
    // same.
    if said.1 < len {
      behind = behind.or(Some(damage));
    }
    Ok(behind)
  }

  /// Where the first entry can begin. The list has taken its block before anything else, so all its
  /// entries and their values lie behind that.
  fn entries_from(&self) -> usize {
    self.start as usize + BLOCK
  }

  /// Returns the key and the version of a node that a link on `level` leads to, if there can be one.
  pub(super) fn checked(&self, level: usize, node: Node) -> Result<(&[u8], u64), Damage> {
    let at = node.0 as usize;
    let damage = Damage::Node {
      level: level as u32,
      node: node.0,
    };
    let (first, end) = (self.entries_from(), self.arena.allocated());
    let last = end.saturating_sub(key_at(VERSIONS));
    let aligned = self.base.addr().get().wrapping_add(at).is_multiple_of(LINK);
    if !aligned || at < first || at > last {
      return Err(damage);
    }
    // SAFETY: These bytes lie in the arena, and they are aligned. The caller does not write.
    let (shape, version) = unsafe { (self.shape(node), self.version(node)) };
    let height = shape.height();
    if height <= level || at - first < LINK * (height - 1) {
      return Err(damage);
    }
    if shape.key_len() > last - at {
      return Err(Damage::Bytes { node: node.0 });
    }
    // SAFETY: The key lies in the arena too.
    Ok((unsafe { self.key(node) }, version))
  }

  /// Looks at the way back from a node. Returns `Some` if it leads past `prev`, to the node before
  /// that one: so it is until the thread that linked `prev` has moved it.
  fn check_back(
    &self,
    node: Node,
    prev: Node,
    before_prev: Option<Node>,
  ) -> Result<Option<Damage>, Damage> {
    // SAFETY: `checked` has looked at the node, or it is the tail, which has a way back too.
    let back = Node(unsafe { self.back(node) }.load(Relaxed));
    let damage = Damage::Back { node: node.0 };
    if back == prev {
      Ok(None)
    } else if Some(back) == before_prev {
      Ok(Some(damage))
    } else {
      Err(damage)
    }
  }

  /// Looks at what an entry has only once, whatever its height is.
  fn check_entry(
    &self,
    node: Node,
    version: u64,
    is_value: impl Fn(&[u8]) -> bool,
  ) -> Result<(), Damage> {
    // SAFETY: `checked` has looked at the node.
    let value = unsafe { self.entry(node).value };
    let offset = value.offset() as usize;
    let end = self.arena.allocated();
    let span = value.span(T::SIZE);
    // Empty values may have no allocation. A removal without a trailer always has offset zero.
    if span < T::SIZE
      || offset > end
      || span > end - offset
      || (span != 0 || offset != 0) && offset < self.entries_from()
      || value.is_removed() && T::SIZE == 0 && offset != 0
    {
      return Err(Damage::Bytes { node: node.0 });
    }
    // SAFETY: The value lies in the arena, as was just found.
    if !unsafe { self.value_bytes(value) }.is_none_or(is_value) {
      return Err(Damage::Invalid { node: node.0 });
    }
    if VERSIONS && (version < self.oldest() || version > self.newest()) {
      return Err(Damage::Version { node: node.0 });
    }
    Ok(())
  }
}

// What `checked` holds against the end of the arena covers every field of a node.
const _: () = assert!(BACK + 4 <= key_at(false) && VERSION + 8 <= key_at(true));
