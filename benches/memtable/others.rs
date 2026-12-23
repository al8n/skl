//! The other ordered maps that somebody might reach for, each used as its README says.
//!
//! What a map is lent, it copies on insert: into the types named at each of them.

use std::{
  borrow::Borrow,
  collections::BTreeMap,
  ops::{Bound, ControlFlow, Range},
  sync::Arc,
};

use arc_swap::ArcSwap;
use arctic::{ConcurrentMap as ArcticTree, Order};
use concurrent_map::{ConcurrentMap, Minimum};
use masstree::{MassTree15, RangeBound};
use parking_lot::{Mutex, RwLock};
use scc::{Guard, TreeIndex};

use super::{add_back, digest, value_of, Keys, Table, VALUE_LEN};

/// The B+ tree of `scc`, whose reads take no lock. A key and a value are a box each.
pub(super) struct Scc(TreeIndex<Box<[u8]>, Box<[u8]>>);

impl Table for Scc {
  const NAME: &'static str = "scc_treeindex";

  fn new(_entries: usize) -> Self {
    Self(TreeIndex::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    assert!(self.0.insert_sync(key.into(), value.into()).is_ok());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.peek_with(key, |key, value| digest(key, value))
  }

  fn scan(&self) -> u64 {
    let guard = Guard::new();
    let sum = self.0.iter(&guard).fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key, value))
    });
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let guard = Guard::new();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range::<[u8], _>(range, &guard);
    entries.fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key, value))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let guard = Guard::new();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range::<[u8], _>(range, &guard).rev();
    entries.fold(0, |sum, (key, value)| add_back(sum, digest(key, value)))
  }
}

/// A trie of B+ trees. A key lies in the leaves and a value in a box of its own.
pub(super) struct Masstree(MassTree15<[u8; VALUE_LEN]>);

impl Table for Masstree {
  const NAME: &'static str = "masstree";

  fn new(_entries: usize) -> Self {
    Self(MassTree15::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let value: [u8; VALUE_LEN] = value.try_into().unwrap();
    let guard = self.0.guard();
    let _ = self.0.insert_with_guard(key, value, &guard);
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    // A thread keeps one guard for all of its inserts, as the crate has it for many operations.
    let guard = self.0.guard();
    for key in keys.part(part) {
      let _ = self.0.insert_with_guard(key, value_of(key), &guard);
    }
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let guard = self.0.guard();
    let value = self.0.get_ref(key, &guard)?;
    Some(digest(key, &value[..]))
  }

  fn scan(&self) -> u64 {
    let guard = self.0.guard();
    let mut sum = 0u64;
    let _ = self.0.scan_intra_leaf_batch_ref(
      RangeBound::Unbounded,
      RangeBound::Unbounded,
      |key, value| {
        sum = sum.wrapping_add(digest(key, value));
        true
      },
      &guard,
    );
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let guard = self.0.guard();
    let mut sum = 0u64;
    let _ = self.0.scan_intra_leaf_batch_ref(
      RangeBound::Included(from),
      RangeBound::Excluded(to),
      |key, value| {
        sum = sum.wrapping_add(digest(key, value));
        true
      },
      &guard,
    );
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let guard = self.0.guard();
    let mut sum = 0u64;
    let _ = self.0.scan_rev_batch_ref(
      RangeBound::Included(from),
      RangeBound::Excluded(to),
      |key, value| {
        sum = add_back(sum, digest(key, value));
        true
      },
      &guard,
    );
    sum
  }
}

/// A key of `concurrent-map`, which clones keys when it copies a node and wants a least one.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Key(Option<Arc<[u8]>>);

impl Minimum for Key {
  const MIN: Self = Key(None);
}

impl Key {
  fn bytes(&self) -> &[u8] {
    self.0.as_deref().unwrap_or_default()
  }
}

impl Borrow<[u8]> for Key {
  fn borrow(&self) -> &[u8] {
    self.bytes()
  }
}

/// A lock-free B+ tree. It is `Send` and not `Sync`: every thread inserts and reads through a clone
/// of its own, and the lock here is only for making one. While there is no clone, an insert changes
/// a node in place; with clones, it copies the node, and so keys and values are `Arc`s.
pub(super) struct ConcurrentMapTable(Mutex<ConcurrentMap<Key, Arc<[u8]>>>);

impl Table for ConcurrentMapTable {
  const NAME: &'static str = "concurrent_map";

  fn new(_entries: usize) -> Self {
    Self(Mutex::new(ConcurrentMap::new()))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.lock().insert(Key(Some(key.into())), value.into());
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    let map = self.0.lock().clone();
    for key in keys.part(part) {
      map.insert(Key(Some(key.into())), value_of(key).as_slice().into());
    }
  }

  fn load(&mut self, keys: &Keys, part: Range<usize>) {
    let map = self.0.get_mut();
    for key in keys.part(part) {
      map.insert(Key(Some(key.into())), value_of(key).as_slice().into());
    }
  }

  fn reader(&self) -> impl Fn(&[u8]) -> Option<u64> + '_ {
    let map = self.0.lock().clone();
    move |key: &[u8]| {
      let value = map.get(key)?;
      Some(digest(key, &value))
    }
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let value = self.0.lock().get(key)?;
    Some(digest(key, &value))
  }

  fn scan(&self) -> u64 {
    let map = self.0.lock();
    let sum = map.iter().fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key.bytes(), &value))
    });
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.lock();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let sum = map
      .range::<[u8], _>(range)
      .fold(0, |sum: u64, (key, value)| {
        sum.wrapping_add(digest(key.bytes(), &value))
      });
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.lock();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = map.range::<[u8], _>(range).rev();
    let sum = entries.fold(0, |sum, (key, value)| {
      add_back(sum, digest(key.bytes(), &value))
    });
    sum
  }
}

/// What people take who look for nothing else: the standard map behind a lock.
pub(super) struct Locked(RwLock<BTreeMap<Box<[u8]>, Box<[u8]>>>);

impl Table for Locked {
  const NAME: &'static str = "btreemap_rwlock";

  fn new(_entries: usize) -> Self {
    Self(RwLock::new(BTreeMap::new()))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    self.0.write().insert(key.into(), value.into());
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let map = self.0.read();
    let value = map.get(key)?;
    Some(digest(key, value))
  }

  fn scan(&self) -> u64 {
    let map = self.0.read();
    let sum = map.iter().fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(key, value))
    });
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.read();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let sum = map
      .range::<[u8], _>(range)
      .fold(0, |sum: u64, (key, value)| {
        sum.wrapping_add(digest(key, value))
      });
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let map = self.0.read();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = map.range::<[u8], _>(range).rev();
    let sum = entries.fold(0, |sum, (key, value)| add_back(sum, digest(key, value)));
    sum
  }
}

/// A lock-free radix tree. Its keys must not begin one another, so they are arrays, of a length that
/// the compiler knows. A key lies in the tree. A value is a pointer to 16 bytes in a box.
pub(super) struct Arctic<const N: usize>(ArcticTree<[u8; N], Box<[u8; VALUE_LEN]>>);

/// What a walk has added up, whether it stopped early or not.
fn added(walk: ControlFlow<u64, u64>) -> u64 {
  match walk {
    ControlFlow::Break(sum) | ControlFlow::Continue(sum) => sum,
  }
}

impl<const N: usize> Table for Arctic<N> {
  const NAME: &'static str = "arctic";

  fn holds(key_len: usize) -> bool {
    key_len == N
  }

  fn new(_entries: usize) -> Self {
    Self(ArcticTree::new())
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let key: &[u8; N] = key.try_into().unwrap();
    let value: [u8; VALUE_LEN] = value.try_into().unwrap();
    let _ = self.0.upsert(key, Box::new(value));
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    let key: &[u8; N] = key.try_into().unwrap();
    let value = self.0.get(key)?;
    let sum = digest(key, &value[..]);
    Some(sum)
  }

  fn scan(&self) -> u64 {
    let all = self.0.all();
    let walk = all
      .entries(Order::Ascend)
      .try_fold(0u64, |sum, (key, value)| {
        ControlFlow::Continue(sum.wrapping_add(digest(key, value)))
      });
    added(walk)
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    // The crate has no range that leaves out its end, so the walk stops there.
    let from: &[u8; N] = from.try_into().unwrap();
    let to: &[u8; N] = to.try_into().unwrap();
    let range = self.0.range(from..=to);
    let walk = range
      .entries(Order::Ascend)
      .try_fold(0u64, |sum, (key, value)| {
        if key == to {
          ControlFlow::Break(sum)
        } else {
          ControlFlow::Continue(sum.wrapping_add(digest(key, value)))
        }
      });
    added(walk)
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let from: &[u8; N] = from.try_into().unwrap();
    let to: &[u8; N] = to.try_into().unwrap();
    let range = self.0.range(from..=to);
    let walk = range
      .entries(Order::Descend)
      .try_fold(0u64, |sum, (key, value)| {
        ControlFlow::Continue(if key == to {
          sum
        } else {
          add_back(sum, digest(key, value))
        })
      });
    added(walk)
  }
}

/// A radix tree that shares its nodes with copies of it, written through `&mut`. A key is the path
/// to its value, which lies in the node. A walk makes a `Vec` for the key of every entry.
pub(super) struct IradixUnsync(iradix::unsync::Radix<u8, [u8; VALUE_LEN]>);

impl Table for IradixUnsync {
  const NAME: &'static str = "iradix_unsync";
  const ONE_WRITER: bool = true;

  fn new(_entries: usize) -> Self {
    Self(iradix::unsync::Radix::new())
  }

  fn insert(&self, _key: &[u8], _value: &[u8]) {
    unreachable!("iradix_unsync is filled by `load`, and has no row with threads");
  }

  fn load(&mut self, keys: &Keys, part: Range<usize>) {
    for key in keys.part(part) {
      self.0.insert::<[u8]>(key, value_of(key));
    }
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self.0.get::<[u8]>(key).map(|value| digest(key, value))
  }

  fn scan(&self) -> u64 {
    self.0.iter().fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(&key, value))
    })
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range::<[u8], _>(range);
    entries.fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(&key, value))
    })
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = self.0.range_rev::<[u8], _>(range);
    entries.fold(0, |sum, (key, value)| add_back(sum, digest(&key, value)))
  }
}

/// The same tree with counted references that threads can share. A version of it never changes: the
/// one writer makes the next and publishes it, after every `BATCH` inserts, and a reader takes the
/// one that is there, through `arc_swap` as the crate has it.
pub(super) struct IradixSync<const BATCH: usize>(ArcSwap<iradix::sync::Radix<u8, [u8; VALUE_LEN]>>);

impl<const BATCH: usize> Table for IradixSync<BATCH> {
  const NAME: &'static str = if BATCH == 1 {
    "iradix_sync"
  } else {
    "iradix_sync_64"
  };

  fn new(_entries: usize) -> Self {
    Self(ArcSwap::from_pointee(iradix::sync::Radix::new()))
  }

  fn insert(&self, key: &[u8], value: &[u8]) {
    let value: [u8; VALUE_LEN] = value.try_into().unwrap();
    let _ = self.0.rcu(|tree| {
      let mut txn = tree.txn();
      txn.insert::<[u8]>(key, value);
      txn.commit()
    });
  }

  fn insert_all(&self, keys: &Keys, part: Range<usize>) {
    for first in part.clone().step_by(BATCH) {
      let batch = first..part.end.min(first + BATCH);
      let _ = self.0.rcu(|tree| {
        let mut txn = tree.txn();
        for key in keys.part(batch.clone()) {
          txn.insert::<[u8]>(key, value_of(key));
        }
        txn.commit()
      });
    }
  }

  fn load(&mut self, keys: &Keys, part: Range<usize>) {
    let mut txn = self.0.load().txn();
    for key in keys.part(part) {
      txn.insert::<[u8]>(key, value_of(key));
    }
    self.0.store(Arc::new(txn.commit()));
  }

  fn get(&self, key: &[u8]) -> Option<u64> {
    self
      .0
      .load()
      .get::<[u8]>(key)
      .map(|value| digest(key, value))
  }

  fn scan(&self) -> u64 {
    let tree = self.0.load();
    let sum = tree.iter().fold(0, |sum: u64, (key, value)| {
      sum.wrapping_add(digest(&key, value))
    });
    sum
  }

  fn range(&self, from: &[u8], to: &[u8]) -> u64 {
    let tree = self.0.load();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let sum = tree
      .range::<[u8], _>(range)
      .fold(0, |sum: u64, (key, value)| {
        sum.wrapping_add(digest(&key, value))
      });
    sum
  }

  fn range_back(&self, from: &[u8], to: &[u8]) -> u64 {
    let tree = self.0.load();
    let range = (Bound::Included(from), Bound::Excluded(to));
    let entries = tree.range_rev::<[u8], _>(range);
    let sum = entries.fold(0, |sum, (key, value)| add_back(sum, digest(&key, value)));
    sum
  }
}
