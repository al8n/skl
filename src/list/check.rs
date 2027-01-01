//! Whether a list is one.

use core::{cmp, sync::atomic::Ordering::Relaxed};

use rarena_allocator::segment::AnySegment;

use super::{
  node::{compare, key_at, Code, Node, BACK, LINK, VERSION},
  order::{code, Policy},
  List, Memory, Trailer, Word, MAX_HEIGHT,
};

/// What is wrong with a list. Nodes are named by their offsets in the arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Damage {
  /// A link leads to a place where no node can be, or one that is not on this level.
  Node { level: usize, node: u32 },
  /// The key or the value of an entry does not lie in the arena.
  Bytes { node: u32 },
  /// An entry does not stand behind the one that leads to it.
  Order { level: usize, node: u32 },
  /// The link to an entry does not say how its key differs from the one before.
  Code { level: usize, node: u32 },
  /// An entry is not on the level below this one.
  Below { level: usize, node: u32 },
  /// The way back from a node does not lead to the one before it.
  Back { node: u32 },
  /// The version of an entry is not between those that the header names.
  Version { node: u32 },
  /// The header has the wrong height, or the wrong number of entries.
  Header { height: usize, len: usize },
}

impl<O: Policy, M: Memory, const VERSIONS: bool, T: Trailer> List<O, M, VERSIONS, T> {
  /// Looks at every link of the list. Nothing is read that does not lie in the arena, whatever the
  /// links say.
  ///
  /// While another thread inserts, it can find damage where there is none.
  pub(crate) fn check(&self) -> Result<(), Damage> {
    let tail = self.tail();
    let (mut height, mut len) = (1, 0);
    for level in 0..MAX_HEIGHT {
      let mut prev = self.head();
      let mut before: Option<(&[u8], u64)> = None;
      let mut below = self.head();
      loop {
        // SAFETY: The head has every level, and `checked` has looked for it in any other node.
        let link = unsafe { self.next(prev, level) };
        let node = link.to();
        if node == tail {
          if link.code() != Code::END {
            return Err(Damage::Code {
              level,
              node: node.0,
            });
          }
          break;
        }

        let at = node.0;
        let (key, version) = self.checked(level, node)?;
        let (side, shared) = match before {
          Some((key_before, version_before)) => {
            let (_, shared) = compare(key_before, key, 0);
            let side = self.order.compare(key_before, key);
            (side.then(version.cmp(&version_before)), shared)
          }
          None => (cmp::Ordering::Less, 0),
        };
        if side.is_ge() {
          return Err(Damage::Order { level, node: at });
        }
        if link.code() != code(&self.order, key, shared) {
          return Err(Damage::Code { level, node: at });
        }
        height = level + 1;

        if level == 0 {
          self.check_entry(prev, node, version)?;
          len += 1;
          // An order that contradicts itself could lead round and round.
          if len > self.arena.capacity() / key_at(VERSIONS) {
            return Err(Damage::Order { level, node: at });
          }
        } else {
          while below != node {
            if below == tail {
              return Err(Damage::Below { level, node: at });
            }
            // SAFETY: The level below has been looked at, and `below` is on it.
            below = unsafe { self.next(below, level - 1) }.to();
          }
        }
        prev = node;
        before = Some((key, version));
      }
      // SAFETY: The tail has a way back.
      if level == 0 && unsafe { self.back(tail) }.load(Relaxed) != prev.0 {
        return Err(Damage::Back { node: tail.0 });
      }
    }

    let header = self.header();
    let counted = (
      header.height.load(Relaxed) as usize,
      header.counts.len.load(Relaxed) as usize,
    );
    // The tallest entry may have been linked in part, if its order panicked.
    if counted.0 < height || counted.0 > MAX_HEIGHT || counted.1 != len {
      return Err(Damage::Header { height, len });
    }
    Ok(())
  }

  /// Returns the key and the version of a node that a link on `level` leads to, if there can be one.
  fn checked(&self, level: usize, node: Node) -> Result<(&[u8], u64), Damage> {
    let at = node.0 as usize;
    let (from, to) = (self.arena.data_offset(), self.arena.allocated());
    let damage = Damage::Node {
      level,
      node: node.0,
    };
    let last = to.saturating_sub(key_at(VERSIONS));
    let aligned = self.base.addr().get().wrapping_add(at).is_multiple_of(LINK);
    if !aligned || at < from + LINK * level || at > last {
      return Err(damage);
    }
    // SAFETY: These bytes lie in the arena, and they are aligned. The caller does not write.
    let (shape, version) = unsafe { (self.shape(node), self.version(node)) };
    let height = shape.height();
    if height <= level || at < from + LINK * (height - 1) {
      return Err(damage);
    }
    if shape.key_len() > last - at {
      return Err(Damage::Bytes { node: node.0 });
    }
    // SAFETY: The key lies in the arena too.
    Ok((unsafe { self.key(node) }, version))
  }

  /// Looks at what an entry has only once, whatever its height is.
  fn check_entry(&self, prev: Node, node: Node, version: u64) -> Result<(), Damage> {
    // SAFETY: `checked` has looked at the node.
    let (value, back) = unsafe { (self.entry(node).value, self.back(node)) };
    let offset = value.offset() as usize;
    let end = self.arena.allocated();
    let span = value.span(T::SIZE);
    // Empty values may have no allocation. A removal without a trailer always has offset zero.
    if span < T::SIZE
      || offset > end
      || span > end - offset
      || (span != 0 || offset != 0) && offset < self.arena.data_offset()
      || value.is_removed() && T::SIZE == 0 && offset != 0
    {
      return Err(Damage::Bytes { node: node.0 });
    }
    if back.load(Relaxed) != prev.0 {
      return Err(Damage::Back { node: node.0 });
    }
    if VERSIONS && (version < self.oldest() || version > self.newest()) {
      return Err(Damage::Version { node: node.0 });
    }
    Ok(())
  }
}

// What `checked` holds against the end of the arena covers every field of a node.
const _: () = assert!(BACK + 4 <= key_at(false) && VERSION + 8 <= key_at(true));
