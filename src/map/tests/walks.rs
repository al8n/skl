//! Searches and iteration on the new maps: where a walk ends, how often it compares, what each end
//! yields, coarser equivalence, lying comparators, and concurrent writers while iterating.

use core::{
  cmp::Ordering,
  ops::Bound,
  sync::atomic::{AtomicUsize, Ordering as Atomic},
};
use std::{sync::Arc, vec, vec::Vec};

use keyway::{Comparator, Equivalentor};

use crate::{unsync, versioned, By, SkipMap};

use super::{key, Random};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OrderKind {
  Ascend,
  Descend,
  /// As `Ascend`, but keys are equivalent if they begin with the same byte.
  FirstByte,
  /// Contradicts itself across calls.
  Lies,
}

/// A comparator that records how often it is called and which keys are compared.
#[derive(Debug, Clone)]
struct Probe {
  order: OrderKind,
  calls: Arc<AtomicUsize>,
  equal: Arc<AtomicUsize>,
  #[cfg(feature = "std")]
  log: Arc<std::sync::Mutex<Option<Vec<Vec<u8>>>>>,
}

impl Probe {
  fn new(order: OrderKind) -> Self {
    Self {
      order,
      calls: Arc::new(AtomicUsize::new(0)),
      equal: Arc::new(AtomicUsize::new(0)),
      #[cfg(feature = "std")]
      log: Arc::new(std::sync::Mutex::new(None)),
    }
  }

  fn order(&self, a: &[u8], b: &[u8]) -> Ordering {
    #[cfg(feature = "std")]
    if let Some(log) = self.log.lock().unwrap().as_mut() {
      log.push(a.to_vec());
      log.push(b.to_vec());
    }
    self.answer(a, b)
  }

  fn answer(&self, a: &[u8], b: &[u8]) -> Ordering {
    let call = self.calls.fetch_add(1, Atomic::Relaxed);
    match self.order {
      OrderKind::Ascend | OrderKind::FirstByte => a.cmp(b),
      OrderKind::Descend => b.cmp(a),
      OrderKind::Lies if crate::splitmix64(call as u64 + 1).is_multiple_of(2) => Ordering::Less,
      OrderKind::Lies => Ordering::Greater,
    }
  }

  fn same(&self, a: &[u8], b: &[u8]) -> bool {
    self.equal.fetch_add(1, Atomic::Relaxed);
    let equal = self.answer(a, b).is_eq();
    match self.order {
      OrderKind::FirstByte => a.first() == b.first(),
      _ => equal,
    }
  }

  fn count<T>(&self, f: impl FnOnce() -> T) -> (T, usize) {
    let before = self.calls.load(Atomic::Relaxed);
    let out = f();
    (out, self.calls.load(Atomic::Relaxed) - before)
  }

  #[cfg(feature = "std")]
  fn keys_of(&self, key: &[u8], f: impl FnOnce()) -> Vec<Vec<u8>> {
    *self.log.lock().unwrap() = Some(Vec::new());
    f();
    let log = self.log.lock().unwrap().take().unwrap();
    log.into_iter().filter(|other| other != key).collect()
  }
}

impl Equivalentor<&[u8]> for Probe {
  fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
    self.same(a, b)
  }
}

impl Comparator<&[u8]> for Probe {
  fn compare(&self, a: &[u8], b: &[u8]) -> Ordering {
    self.order(a, b)
  }
}

fn even_height(i: usize) -> usize {
  (i.trailing_zeros().min(13) + 1) as usize
}

const CAPACITY: u32 = 4 << 20;

#[cfg(miri)]
const LARGE: usize = 300;
#[cfg(not(miri))]
const LARGE: usize = 5_000;

/// More comparisons than two searches of the largest list take.
const TWO_SEARCHES: usize = 80;

macro_rules! both_unversioned {
  ($probe:expr, |$map:ident| $body:block) => {{
    {
      let $map = SkipMap::<[u8], [u8], By<Probe>>::with_comparator(CAPACITY, By($probe)).unwrap();
      $body
    }
    {
      let $map =
        unsync::SkipMap::<[u8], [u8], By<Probe>>::with_comparator(CAPACITY, By($probe)).unwrap();
      $body
    }
  }};
}

macro_rules! both_versioned {
  ($probe:expr, |$map:ident| $body:block) => {{
    {
      let $map =
        versioned::SkipMap::<[u8], [u8], By<Probe>>::with_comparator(CAPACITY, By($probe)).unwrap();
      $body
    }
    {
      let $map =
        unsync::versioned::SkipMap::<[u8], [u8], By<Probe>>::with_comparator(CAPACITY, By($probe))
          .unwrap();
      $body
    }
  }};
}

#[test]
fn a_scan_ends_at_the_bound() {
  for order in [OrderKind::Ascend, OrderKind::Descend] {
    for len in [100, LARGE] {
      let probe = Probe::new(order);
      both_unversioned!(probe.clone(), |map| {
        for i in 0..len {
          map
            .insert_at_height(even_height(i + 1), &key(i), b"v", ())
            .unwrap();
        }
        let (from, to) = match order {
          OrderKind::Ascend => (key(40), key(50)),
          _ => (key(49), key(39)),
        };
        let range = || map.range(from.as_slice()..to.as_slice());
        let wanted: Vec<_> = match order {
          OrderKind::Ascend => (40..50).map(key).collect(),
          _ => (40..50).rev().map(key).collect(),
        };

        // Forward: 10 end-bound checks (9 entries + 1 stop) and 9 equivalence checks.
        let mut it = range();
        let mut seen = vec![it.next().unwrap().key().to_vec()];
        let ((), calls) = probe.count(|| seen.extend(it.by_ref().map(|e| e.key().to_vec())));
        assert_eq!(seen, wanted);
        assert_eq!(calls, 10 + 9);

        // Backward under `By` (`COARSER = true`): 10 start-bound checks + 9 settled-group skips
        // + 9 backward-group peeks (1 per yielded entry).
        let mut it = range();
        let mut seen = vec![it.next_back().unwrap().key().to_vec()];
        let ((), calls) = probe.count(|| seen.extend(it.by_ref().rev().map(|e| e.key().to_vec())));
        seen.reverse();
        assert_eq!(seen, wanted);
        assert_eq!(calls, 10 + 9 + 9);

        // Seek inside range from either side.
        let mut it = range();
        let fifth = wanted[5].as_slice();
        for forward in [true, false] {
          let found = if forward {
            it.seek_lower_bound(Bound::Included(fifth))
          } else {
            it.seek_upper_bound(Bound::Included(fifth))
          };
          assert_eq!(found.unwrap().key(), fifth);
          let (rest, calls) =
            probe.count(|| it.by_ref().map(|e| e.key().to_vec()).collect::<Vec<_>>());
          assert_eq!(rest, wanted[6..]);
          assert_eq!(calls, 5 + 4);
        }

        // Seeks outside the range do not walk across the whole list.
        let (before, behind) = match order {
          OrderKind::Ascend => (key(3), key(len - 3)),
          _ => (key(len - 3), key(3)),
        };
        for bound in [
          Bound::Included(before.as_slice()),
          Bound::Excluded(before.as_slice()),
        ] {
          let (found, calls) =
            probe.count(|| range().seek_lower_bound(bound).map(|e| e.key().to_vec()));
          assert_eq!(found.as_ref(), wanted.first());
          assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
          let (found, calls) =
            probe.count(|| range().seek_upper_bound(bound).map(|e| e.key().to_vec()));
          assert_eq!(found, None);
          assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
        }
        for bound in [
          Bound::Included(behind.as_slice()),
          Bound::Excluded(behind.as_slice()),
        ] {
          let (found, calls) =
            probe.count(|| range().seek_upper_bound(bound).map(|e| e.key().to_vec()));
          assert_eq!(found.as_ref(), wanted.last());
          assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
          let (found, calls) =
            probe.count(|| range().seek_lower_bound(bound).map(|e| e.key().to_vec()));
          assert_eq!(found, None);
          assert!(calls <= TWO_SEARCHES, "{calls} comparisons");
        }
        map.check().unwrap();
      });
    }
  }
}

#[test]
fn a_scan_of_versions_ends_at_the_bound() {
  let mut takes = Vec::new();
  for len in [60, LARGE / 4] {
    let probe = Probe::new(OrderKind::Ascend);
    both_versioned!(probe.clone(), |map| {
      for i in 0..len {
        for version in [1, 2, 9] {
          map
            .insert_at_height(
              version,
              even_height(3 * i + version as usize),
              &key(i),
              b"v",
              (),
            )
            .unwrap();
        }
      }
      let (from, to) = (key(40), key(50));
      let view = map.at(5);
      let range = || view.range(from.as_slice()..to.as_slice());
      let wanted: Vec<_> = (40..50).map(|i| (key(i), 2u64)).collect();

      let mut it = range();
      let first = {
        let e = it.next().unwrap();
        (e.key().to_vec(), e.version())
      };
      let (rest, forward) = probe.count(|| {
        it.by_ref()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect::<Vec<_>>()
      });
      assert_eq!(first, wanted[0]);
      assert_eq!(rest, wanted[1..]);

      let mut it = range();
      let last = {
        let e = it.next_back().unwrap();
        (e.key().to_vec(), e.version())
      };
      let (mut rest, backward) = probe.count(|| {
        it.by_ref()
          .rev()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect::<Vec<_>>()
      });
      rest.reverse();
      rest.push(last);
      assert_eq!(rest, wanted);
      takes.push((len, forward, backward));
      map.check().unwrap();
    });
  }
  // Cost depends only on the range width, not total map length.
  assert_eq!(takes[0].1, takes[2].1);
  assert_eq!(takes[0].2, takes[2].2);
}

#[cfg(feature = "std")]
#[test]
fn a_search_compares_no_node_twice() {
  let probe = Probe::new(OrderKind::Ascend);
  both_unversioned!(probe.clone(), |map| {
    let once = |k: &[u8], f: &dyn Fn()| {
      let mut asked = probe.keys_of(k, f);
      let all = asked.len();
      asked.sort();
      asked.dedup();
      assert_eq!(asked.len(), all, "a node was compared twice");
    };
    for i in 0..LARGE / 10 {
      let k = key(2 * i);
      once(&k, &|| {
        map
          .insert_at_height(even_height(i + 1), &k, b"v", ())
          .unwrap();
      });
    }
    for i in (0..LARGE / 5).step_by(37) {
      let k = key(i);
      let equal = probe.equal.load(Atomic::Relaxed);
      once(&k, &|| {
        assert_eq!(map.get(&k).is_some(), i.is_multiple_of(2))
      });
      // Under `By`, a miss before the tail checks `equivalent` once against the node behind it.
      let before_tail = i < 2 * (LARGE / 10 - 1);
      assert_eq!(
        probe.equal.load(Atomic::Relaxed) - equal,
        usize::from(!i.is_multiple_of(2) && before_tail)
      );
    }
  });

  let probe = Probe::new(OrderKind::Ascend);
  both_versioned!(probe.clone(), |map| {
    for i in 0..200 {
      map
        .insert_at_height(1, even_height(i + 1), &key(i), b"v", ())
        .unwrap();
    }
    for i in (0..200).step_by(7) {
      let k = key(i);
      let (found, calls) = probe.count(|| map.at(5).get(&k).is_some());
      assert!(found);
      assert!(calls <= 16, "{calls} comparisons");
    }
  });
}

#[test]
fn an_iterator_that_has_ended_stays_so() {
  let probe = Probe::new(OrderKind::Ascend);
  both_unversioned!(probe.clone(), |map| {
    for i in 0..20 {
      map.insert(&key(i), b"v").unwrap();
    }
    let (from, to) = (key(5), key(9));

    macro_rules! check {
      ($it:expr, $len:expr) => {{
        let mut it = $it;
        assert_eq!(it.by_ref().count(), $len);
        for _ in 0..3 {
          assert!(it.next().is_none());
          assert!(it.next_back().is_none());
        }
        assert!(it.clone().last().is_none());

        let ent = it
          .seek_lower_bound(Bound::Included(from.as_slice()))
          .unwrap();
        assert_eq!(ent.key(), from.as_slice());
        assert!(it.next().is_some());

        let mut it = $it;
        assert_eq!(it.by_ref().rev().count(), $len);
        for _ in 0..3 {
          assert!(it.next_back().is_none());
          assert!(it.next().is_none());
        }

        let mut it = $it;
        for i in 0usize..$len {
          assert!(if i.is_multiple_of(2) {
            it.next()
          } else {
            it.next_back()
          }
          .is_some());
        }
        for _ in 0..3 {
          assert!(it.next().is_none());
          assert!(it.next_back().is_none());
        }
      }};
    }
    check!(map.iter(), 20);
    check!(map.all().iter(), 20);
    check!(map.range(from.as_slice()..to.as_slice()), 4);
    check!(map.range(from.as_slice()..=to.as_slice()), 5);

    let mut it = map.iter();
    it.next();
    it.next_back();
    assert_eq!(it.clone().last().unwrap().key(), key(18).as_slice());
    assert_eq!(it.next().unwrap().key(), key(1).as_slice());

    assert!(map.range(from.as_slice()..from.as_slice()).next().is_none());
    assert!(map.range(to.as_slice()..from.as_slice()).next().is_none());
    assert!(map
      .range(to.as_slice()..from.as_slice())
      .next_back()
      .is_none());
  });
}

#[test]
fn both_ends_meet_anywhere() {
  for order in [OrderKind::Ascend, OrderKind::Descend] {
    both_versioned!(Probe::new(order), |map| {
      for i in 0..5 {
        for version in 1..=4 {
          map.insert(version, &key(i), b"v").unwrap();
        }
      }
      map.remove(3, &key(2)).unwrap();
      let (from, to) = match order {
        OrderKind::Ascend => (key(1), key(3)),
        _ => (key(3), key(1)),
      };

      macro_rules! check {
        ($it:expr, $len:expr) => {{
          let all: Vec<_> = $it.map(|e| (e.key().to_vec(), e.version())).collect();
          assert_eq!(all.len(), $len);
          for split in 0..=all.len() {
            let mut it = $it;
            let mut seen: Vec<_> = it
              .by_ref()
              .take(split)
              .map(|e| (e.key().to_vec(), e.version()))
              .collect();
            let mut rest: Vec<_> = it.rev().map(|e| (e.key().to_vec(), e.version())).collect();
            rest.reverse();
            seen.extend(rest);
            assert_eq!(seen, all, "split {split}");
          }
        }};
      }
      check!(map.at(3).all().iter(), 15);
      check!(map.at(3).all().range(from.as_slice()..=to.as_slice()), 9);
      check!(map.at(3).iter(), 4);
      check!(map.at(3).range(from.as_slice()..=to.as_slice()), 2);
    });
  }
}

#[test]
fn the_neighbour_of_an_entry_has_another_key() {
  both_versioned!(Probe::new(OrderKind::Ascend), |map| {
    for i in 0..4 {
      for version in 1..=3 {
        map.insert(version, &key(i), b"v").unwrap();
      }
    }
    map.remove(2, &key(1)).unwrap();

    let ent = map.at(2).get(&key(0)).unwrap();
    let next = ent.next().unwrap();
    assert_eq!((next.key(), next.version()), (key(2).as_slice(), 2));
    assert_eq!(
      (next.prev().unwrap().key(), next.prev().unwrap().version()),
      (key(0).as_slice(), 2)
    );
    assert_eq!(
      (next.next().unwrap().key(), next.next().unwrap().version()),
      (key(3).as_slice(), 2)
    );
    assert!(next.next().unwrap().next().is_none());
    assert!(ent.prev().is_none());

    let ent = map.at(2).all().first().unwrap();
    let next = ent.next().unwrap();
    assert_eq!((next.key(), next.version()), (key(0).as_slice(), 1));
  });
}

#[test]
fn a_comparator_that_lies_stays_inside_the_list() {
  both_unversioned!(Probe::new(OrderKind::Lies), |map| {
    for i in 0..64 {
      let _ = map.insert(&key(i), b"v");
    }
    for i in 0..64 {
      let _ = map.get(&key(i));
      let _ = map.lower_bound(Bound::Included(&key(i)));
      let _ = map.upper_bound(Bound::Included(&key(i)));
    }
    let _ = map.iter().count();
    let _ = map.iter().rev().count();
  });
}

#[test]
fn an_insert_returns_what_it_replaced_and_revives_removed() {
  both_unversioned!(Probe::new(OrderKind::Ascend), |map| {
    assert!(map.insert(b"k", b"v1").unwrap().is_none());
    assert_eq!(map.insert(b"k", b"v2").unwrap().unwrap().value(), b"v1");
    assert_eq!(map.remove(b"k").unwrap().value(), b"v2");
    assert!(map.remove(b"k").is_none());
    // `get_or_insert` revives a removed entry and returns `None`.
    assert!(map.get_or_insert(b"k", b"v3").unwrap().is_none());
    assert_eq!(map.get(b"k").unwrap().value(), b"v3");
    // `get_or_insert` on a live entry keeps it.
    assert_eq!(
      map.get_or_insert(b"k", b"v4").unwrap().unwrap().value(),
      b"v3"
    );
    assert_eq!(map.get(b"k").unwrap().value(), b"v3");
    map.check().unwrap();
  });
}

fn equivalent(order: OrderKind, a: &[u8], b: &[u8]) -> bool {
  match order {
    OrderKind::FirstByte => a.first() == b.first(),
    _ => a == b,
  }
}

fn is_between(key: &[u8], start: Bound<&[u8]>, end: Bound<&[u8]>) -> bool {
  let ge = match start {
    Bound::Included(s) => key >= s,
    Bound::Excluded(s) => key > s,
    Bound::Unbounded => true,
  };
  let le = match end {
    Bound::Included(e) => key <= e,
    Bound::Excluded(e) => key < e,
    Bound::Unbounded => true,
  };
  ge && le
}

type Row = (Vec<u8>, u64, bool);

fn model_rows(
  rows: &[Row],
  order: OrderKind,
  version: u64,
  all: bool,
  inside: impl Fn(&[u8]) -> bool,
) -> Vec<(Vec<u8>, u64)> {
  let mut sorted: Vec<_> = rows
    .iter()
    .filter(|(k, v, _)| inside(k) && *v <= version)
    .cloned()
    .collect();
  sorted.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
  if all {
    return sorted.into_iter().map(|(k, v, _)| (k, v)).collect();
  }
  let mut out = Vec::new();
  let mut prev_key: Option<Vec<u8>> = None;
  for (k, v, removed) in sorted {
    if prev_key.as_ref().is_some_and(|p| equivalent(order, p, &k)) {
      continue;
    }
    prev_key = Some(k.clone());
    if !removed {
      out.push((k, v));
    }
  }
  out
}

fn model_get(rows: &[Row], order: OrderKind, version: u64, query: &[u8]) -> Option<(Vec<u8>, u64)> {
  let mut sorted: Vec<_> = rows
    .iter()
    .filter(|(k, v, _)| k.as_slice() >= query && *v <= version)
    .cloned()
    .collect();
  sorted.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
  let (k, v, removed) = sorted.into_iter().next()?;
  if equivalent(order, &k, query) && !removed {
    Some((k, v))
  } else {
    None
  }
}

#[test]
fn an_iterator_yields_the_first_of_equivalent_keys() {
  const ROUNDS: usize = if cfg!(miri) { 4 } else { 15 };
  let keys: Vec<Vec<u8>> = (0..3u8)
    .flat_map(|g| (0..4u8).map(move |s| vec![b'a' + g, b'0' + s]))
    .collect();

  let mut rng = Random(0x5761_6c6b);
  for order in [OrderKind::Ascend, OrderKind::FirstByte] {
    for _ in 0..ROUNDS {
      // Unversioned rows.
      let mut urows: Vec<Row> = Vec::new();
      for k in &keys {
        if rng.below(3) != 0 {
          urows.push((k.clone(), 0, rng.below(3) == 0));
        }
      }
      both_unversioned!(Probe::new(order), |map| {
        for (i, (k, _, removed)) in urows.iter().enumerate() {
          map
            .insert_at_height(even_height(i + 1), k, b"v", ())
            .unwrap();
          if *removed {
            map.remove(k);
          }
        }
        for q in &keys {
          let got = map.get(q).map(|e| (e.key().to_vec(), 0));
          assert_eq!(got, model_get(&urows, order, 0, q));
        }
        let fwd: Vec<_> = map.iter().map(|e| (e.key().to_vec(), 0)).collect();
        let mut bwd: Vec<_> = map.iter().rev().map(|e| (e.key().to_vec(), 0)).collect();
        bwd.reverse();
        let want = model_rows(&urows, order, 0, false, |_| true);
        assert_eq!(fwd, want);
        assert_eq!(bwd, want);

        for _ in 0..6 {
          let start = match rng.below(3) {
            0 => Bound::Unbounded,
            1 => Bound::Included(keys[rng.below(keys.len())].as_slice()),
            _ => Bound::Excluded(keys[rng.below(keys.len())].as_slice()),
          };
          let end = match rng.below(3) {
            0 => Bound::Unbounded,
            1 => Bound::Included(keys[rng.below(keys.len())].as_slice()),
            _ => Bound::Excluded(keys[rng.below(keys.len())].as_slice()),
          };
          let want = model_rows(&urows, order, 0, false, |k| is_between(k, start, end));
          let fwd: Vec<_> = map
            .range((start, end))
            .map(|e| (e.key().to_vec(), 0))
            .collect();
          let mut bwd: Vec<_> = map
            .range((start, end))
            .rev()
            .map(|e| (e.key().to_vec(), 0))
            .collect();
          bwd.reverse();
          assert_eq!(fwd, want);
          assert_eq!(bwd, want);
        }
        map.check().unwrap();
      });

      // Versioned rows.
      let mut vrows: Vec<Row> = Vec::new();
      for k in &keys {
        for v in [1u64, 2, 3, 4] {
          if rng.below(3) == 0 {
            vrows.push((k.clone(), v, rng.below(3) == 0));
          }
        }
      }
      both_versioned!(Probe::new(order), |map| {
        for (i, (k, v, removed)) in vrows.iter().enumerate() {
          map
            .insert_at_height(*v, even_height(i + 1), k, b"v", ())
            .unwrap();
          if *removed {
            map.remove(*v, k).unwrap();
          }
        }
        let ver = (rng.below(5) as u64) + 1;
        for q in &keys {
          let got = map.at(ver).get(q).map(|e| (e.key().to_vec(), e.version()));
          assert_eq!(got, model_get(&vrows, order, ver, q));
        }
        let want = model_rows(&vrows, order, ver, false, |_| true);
        let fwd: Vec<_> = map
          .at(ver)
          .iter()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect();
        let mut bwd: Vec<_> = map
          .at(ver)
          .iter()
          .rev()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect();
        bwd.reverse();
        assert_eq!(fwd, want);
        assert_eq!(bwd, want);

        let want_all = model_rows(&vrows, order, ver, true, |_| true);
        let fwd_all: Vec<_> = map
          .at(ver)
          .all()
          .iter()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect();
        let mut bwd_all: Vec<_> = map
          .at(ver)
          .all()
          .iter()
          .rev()
          .map(|e| (e.key().to_vec(), e.version()))
          .collect();
        bwd_all.reverse();
        assert_eq!(fwd_all, want_all);
        assert_eq!(bwd_all, want_all);
        map.check().unwrap();
      });
    }
  }
}

#[cfg(feature = "std")]
#[test]
fn others_insert_while_an_iterator_walks() {
  const GROUPS: usize = if cfg!(miri) { 8 } else { 100 };
  const INSERTS: usize = if cfg!(miri) { 25 } else { 5_000 };

  for order in [OrderKind::Ascend, OrderKind::FirstByte] {
    let map =
      SkipMap::<[u8], [u8], By<Probe>>::with_comparator(CAPACITY, By(Probe::new(order))).unwrap();
    let from_the_start: Vec<_> = (0..GROUPS as u8)
      .step_by(2)
      .map(|group| vec![group, 128])
      .collect();
    for k in &from_the_start {
      map.insert(k, b"v").unwrap();
    }
    let check = |keys: &[Vec<u8>]| {
      for two in keys.windows(2) {
        assert!(two[0] < two[1] && !equivalent(order, &two[0], &two[1]));
      }
      for k in &from_the_start {
        let found = match order {
          OrderKind::FirstByte => keys.binary_search_by_key(&k[0], |x| x[0]),
          _ => keys.binary_search(k),
        };
        assert!(found.is_ok(), "{k:?} missing");
      }
    };

    let left = AtomicUsize::new(2);
    std::thread::scope(|s| {
      for seed in 0..2u64 {
        let (map, left) = (&map, &left);
        s.spawn(move || {
          let mut rng = Random(seed + 1);
          for _ in 0..INSERTS {
            let k = [rng.below(GROUPS) as u8, rng.below(256) as u8];
            map.insert(&k, b"w").unwrap();
          }
          left.fetch_sub(1, Atomic::Release);
        });
      }
      let mut rng = Random(3);
      loop {
        let last = left.load(Atomic::Acquire) == 0;
        let forward: Vec<_> = map.iter().map(|e| e.key().to_vec()).collect();
        check(&forward);
        let mut backward: Vec<_> = map.iter().rev().map(|e| e.key().to_vec()).collect();
        backward.reverse();
        check(&backward);
        let mut it = map.iter();
        let split = rng.below(2 * GROUPS);
        let mut both: Vec<_> = it.by_ref().take(split).map(|e| e.key().to_vec()).collect();
        let mut rest: Vec<_> = it.rev().map(|e| e.key().to_vec()).collect();
        rest.reverse();
        both.append(&mut rest);
        check(&both);
        if last {
          break;
        }
      }
    });
    map.check().unwrap();
  }
}

#[cfg(feature = "std")]
#[test]
fn removals_and_readers_do_not_disturb_each_other() {
  const KEYS: usize = if cfg!(miri) { 16 } else { 200 };
  const ROUNDS: usize = if cfg!(miri) { 20 } else { 2_000 };

  let map = SkipMap::<[u8], [u8]>::new(CAPACITY).unwrap();
  for i in 0..KEYS {
    map.insert(&key(i), b"init").unwrap();
  }
  let done = AtomicUsize::new(0);
  std::thread::scope(|s| {
    let map_ref = &map;
    let done_ref = &done;
    s.spawn(move || {
      let mut rng = Random(11);
      for r in 0..ROUNDS {
        let k = key(rng.below(KEYS));
        if r.is_multiple_of(2) {
          let _ = map_ref.remove(&k);
        } else {
          let _ = map_ref.insert(&k, b"next").unwrap();
        }
      }
      done_ref.store(1, Atomic::Release);
    });
    loop {
      let last = done.load(Atomic::Acquire) != 0;
      let fwd: Vec<_> = map.iter().map(|e| e.key().to_vec()).collect();
      assert!(fwd.windows(2).all(|w| w[0] < w[1]));
      let bwd: Vec<_> = map.iter().rev().map(|e| e.key().to_vec()).collect();
      assert!(bwd.windows(2).all(|w| w[0] > w[1]));
      if last {
        break;
      }
    }
  });
  map.check().unwrap();
}
