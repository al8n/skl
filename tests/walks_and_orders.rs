use core::{cmp::Ordering, ops::Bound};
use std::collections::BTreeMap;

use skl::{
  keyway::Descend, unsync::SkipMap as LocalSkipMap, By, Comparator, Equivalentor, Invalid, Out,
  SkipMap as SyncSkipMap, Stored,
};

const ARENA: u32 = 1 << 17;

struct Lcg(u64);

impl Lcg {
  fn next_u64(&mut self) -> u64 {
    self.0 = self
      .0
      .wrapping_mul(6364136223846793005)
      .wrapping_add(1442695040888963407);
    self.0
  }

  fn below(&mut self, n: usize) -> usize {
    (self.next_u64() as usize) % n
  }
}

#[derive(Clone, Copy, Debug, Default)]
struct ReverseU64;

impl Equivalentor<u64> for ReverseU64 {
  fn equivalent(&self, a: u64, b: u64) -> bool {
    a == b
  }
}

impl Comparator<u64> for ReverseU64 {
  fn compare(&self, a: u64, b: u64) -> Ordering {
    b.cmp(&a)
  }
}

#[derive(Clone, Copy, Debug, Default)]
struct AsciiFold;

impl Equivalentor<&str> for AsciiFold {
  fn equivalent(&self, a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
  }
}

impl Comparator<&str> for AsciiFold {
  fn compare(&self, a: &str, b: &str) -> Ordering {
    for (x, y) in a
      .bytes()
      .map(|b| b.to_ascii_lowercase())
      .zip(b.bytes().map(|b| b.to_ascii_lowercase()))
    {
      match x.cmp(&y) {
        Ordering::Equal => continue,
        ord => return ord,
      }
    }
    a.len().cmp(&b.len())
  }
}

struct StoredF32;

impl Stored for StoredF32 {
  type View<'a> = f32;
  const ORDERED: bool = false;

  fn size(_: &f32) -> usize {
    4
  }

  fn encode(v: &f32, mut out: Out<'_>) -> Result<(), Invalid> {
    out.put(&v.to_le_bytes())
  }

  fn decode(bytes: &[u8]) -> Result<f32, Invalid> {
    bytes
      .try_into()
      .map(f32::from_le_bytes)
      .map_err(|_| Invalid::new("expected 4 bytes for f32"))
  }
}

#[derive(Clone, Copy, Debug, Default)]
struct ZeroNormalizedFloat;

impl ZeroNormalizedFloat {
  fn norm(v: f32) -> f32 {
    if v == 0.0 {
      0.0
    } else {
      v
    }
  }
}

impl Equivalentor<f32> for ZeroNormalizedFloat {
  fn equivalent(&self, a: f32, b: f32) -> bool {
    Self::norm(a).total_cmp(&Self::norm(b)).is_eq()
  }
}

impl Comparator<f32> for ZeroNormalizedFloat {
  fn compare(&self, a: f32, b: f32) -> Ordering {
    Self::norm(a).total_cmp(&Self::norm(b))
  }
}

fn filter_in_order<K: Copy>(
  ordered: &[(K, u64)],
  start: Bound<K>,
  end: Bound<K>,
  cmp: impl Fn(&K, &K) -> Ordering,
) -> Vec<(K, u64)> {
  // Check whether the requested interval itself is inverted or empty.
  let empty = match (start, end) {
    (Bound::Included(s), Bound::Included(e)) => cmp(&s, &e).is_gt(),
    (Bound::Included(s) | Bound::Excluded(s), Bound::Excluded(e))
    | (Bound::Excluded(s), Bound::Included(e)) => !cmp(&s, &e).is_lt(),
    _ => false,
  };
  if empty {
    return Vec::new();
  }
  ordered
    .iter()
    .copied()
    .filter(|&(k, _)| {
      let ok_start = match start {
        Bound::Unbounded => true,
        Bound::Included(s) => !cmp(&k, &s).is_lt(),
        Bound::Excluded(s) => cmp(&k, &s).is_gt(),
      };
      let ok_end = match end {
        Bound::Unbounded => true,
        Bound::Included(e) => !cmp(&k, &e).is_gt(),
        Bound::Excluded(e) => cmp(&k, &e).is_lt(),
      };
      ok_start && ok_end
    })
    .collect()
}

macro_rules! walks_and_orders_suite {
  ($mod_name:ident, $map:ident) => {
    mod $mod_name {
      use super::*;

      #[test]
      fn fresh_iter_and_range_cursors_and_empty_map_ranges() {
        let empty = $map::<[u8], [u8]>::new(ARENA).unwrap();
        let mut it = empty.iter();
        assert!(it.front().is_none());
        assert!(it.back().is_none());
        assert!(it.next().is_none());
        assert!(it.next_back().is_none());

        let mut full_r = empty.range(..);
        assert!(full_r.front().is_none());
        assert!(full_r.back().is_none());
        assert!(full_r.next().is_none());
        assert!(full_r.next_back().is_none());
        assert!(empty.range(..).rev().next().is_none());

        let mut bounded_r = empty.range(b"a".as_slice()..=b"z".as_slice());
        assert!(bounded_r.front().is_none());
        assert!(bounded_r.back().is_none());
        assert!(bounded_r.next().is_none());
        assert!(bounded_r.next_back().is_none());

        // Populated map: cursors remain `None` until advanced or sought.
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30] {
          map.insert(k, k * 10).unwrap();
        }
        let mut it = map.iter();
        assert!(it.front().is_none());
        assert!(it.back().is_none());
        assert_eq!(it.next().unwrap().key(), 10);
        assert_eq!(it.front().unwrap().key(), 10);
        assert!(it.back().is_none());
        assert_eq!(it.next_back().unwrap().key(), 30);
        assert_eq!(it.front().unwrap().key(), 10);
        assert_eq!(it.back().unwrap().key(), 30);

        let mut r = map.range(10..=30);
        assert!(r.front().is_none());
        assert!(r.back().is_none());
        assert_eq!(r.next_back().unwrap().key(), 30);
        assert!(r.front().is_none());
        assert_eq!(r.back().unwrap().key(), 30);
      }

      #[test]
      fn double_ended_iteration_meets_cleanly_including_singleton() {
        // Pure singleton map.
        let single = $map::<u64, u64>::new(ARENA).unwrap();
        single.insert(42, 420).unwrap();

        let mut it = single.iter();
        assert_eq!(it.next().unwrap().key(), 42);
        assert!(it.next_back().is_none());
        assert!(it.next().is_none());

        let mut it = single.iter();
        assert_eq!(it.next_back().unwrap().key(), 42);
        assert!(it.next().is_none());
        assert!(it.next_back().is_none());

        for range_bounds in [
          (Bound::Unbounded, Bound::Unbounded),
          (Bound::Included(42), Bound::Included(42)),
        ] {
          let mut r = single.range(range_bounds);
          assert_eq!(r.next().unwrap().key(), 42);
          assert!(r.next_back().is_none());
          assert!(r.next().is_none());

          let mut r = single.range(range_bounds);
          assert_eq!(r.next_back().unwrap().key(), 42);
          assert!(r.next().is_none());
          assert!(r.next_back().is_none());
        }

        // Singleton visible entry surrounded by tombstones.
        let boxed_single = $map::<u64, u64>::new(ARENA).unwrap();
        boxed_single.insert(10, 1).unwrap();
        boxed_single.insert(42, 2).unwrap();
        boxed_single.insert(90, 3).unwrap();
        boxed_single.remove(10);
        boxed_single.remove(90);

        let mut it = boxed_single.iter();
        assert_eq!(it.next().unwrap().key(), 42);
        assert!(it.next_back().is_none());

        let mut it = boxed_single.iter();
        assert_eq!(it.next_back().unwrap().key(), 42);
        assert!(it.next().is_none());

        // Multi-element unversioned maps with every front/back split point.
        for n in [2u64, 3, 7, 16] {
          let map = $map::<u64, u64>::new(ARENA).unwrap();
          let mut expected = Vec::new();
          for i in 0..n {
            map.insert(i * 10, i).unwrap();
            expected.push((i * 10, i));
          }
          // Add interior tombstones to ensure double-ended meeting skips them cleanly.
          map.insert(5, 999).unwrap();
          map.remove(5);

          for split in 0..=expected.len() {
            let mut it = map.iter();
            let mut seen: Vec<(u64, u64)> = it
              .by_ref()
              .take(split)
              .map(|e| (e.key(), e.value()))
              .collect();
            let mut tail: Vec<(u64, u64)> =
              it.by_ref().rev().map(|e| (e.key(), e.value())).collect();
            tail.reverse();
            seen.extend(tail);
            assert_eq!(seen, expected, "iter n={n}, split={split}");
            assert!(it.next().is_none());
            assert!(it.next_back().is_none());

            let mut r = map.range(0..=n * 10);
            let mut r_seen: Vec<(u64, u64)> = r
              .by_ref()
              .take(split)
              .map(|e| (e.key(), e.value()))
              .collect();
            let mut r_tail: Vec<(u64, u64)> =
              r.by_ref().rev().map(|e| (e.key(), e.value())).collect();
            r_tail.reverse();
            r_seen.extend(r_tail);
            assert_eq!(r_seen, expected, "range n={n}, split={split}");
            assert!(r.next().is_none());
            assert!(r.next_back().is_none());
          }
        }
      }

      #[test]
      fn range_exhaustive_nine_bound_combinations() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        let mut model = BTreeMap::<u64, u64>::new();
        for k in [10u64, 20, 25, 30, 40, 45, 50] {
          map.insert(k, k * 3).unwrap();
          model.insert(k, k * 3);
        }
        for rm in [25u64, 45] {
          map.remove(rm);
          model.remove(&rm);
        }
        let ordered: Vec<(u64, u64)> = model.into_iter().collect();
        let probes = [5u64, 10, 15, 20, 25, 30, 40, 45, 50, 55];

        let mut start_bounds = vec![Bound::Unbounded];
        let mut end_bounds = vec![Bound::Unbounded];
        for &p in &probes {
          start_bounds.push(Bound::Included(p));
          start_bounds.push(Bound::Excluded(p));
          end_bounds.push(Bound::Included(p));
          end_bounds.push(Bound::Excluded(p));
        }

        for &start in &start_bounds {
          for &end in &end_bounds {
            let want = filter_in_order(&ordered, start, end, u64::cmp);
            let fwd: Vec<(u64, u64)> = map
              .range((start, end))
              .map(|e| (e.key(), e.value()))
              .collect();
            let mut bwd: Vec<(u64, u64)> = map
              .range((start, end))
              .rev()
              .map(|e| (e.key(), e.value()))
              .collect();
            bwd.reverse();
            assert_eq!(fwd, want, "fwd range ({start:?}, {end:?})");
            assert_eq!(bwd, want, "bwd range ({start:?}, {end:?})");
          }
        }
      }

      #[test]
      fn iter_seeks_multi_step_and_randomized_state_machine() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        let mut model = BTreeMap::<u64, u64>::new();
        for k in [10u64, 15, 20, 30, 35, 40, 50, 60, 65, 70] {
          map.insert(k, k * 10).unwrap();
          model.insert(k, k * 10);
        }
        for rm in [15u64, 35, 65] {
          map.remove(rm);
          model.remove(&rm);
        }
        let ordered: Vec<(u64, u64)> = model.iter().map(|(&k, &v)| (k, v)).collect();
        let probes = [0u64, 10, 15, 20, 25, 35, 40, 55, 65, 70, 80];

        // Deterministic multi-step `seek_lower_bound` + `next()` across all bound kinds.
        let mut lower_bounds = vec![Bound::Unbounded];
        for &q in &probes {
          lower_bounds.push(Bound::Included(q));
          lower_bounds.push(Bound::Excluded(q));
        }
        for bound in lower_bounds {
          let want: Vec<(u64, u64)> = ordered
            .iter()
            .copied()
            .filter(|&(k, _)| match bound {
              Bound::Unbounded => true,
              Bound::Included(q) => k >= q,
              Bound::Excluded(q) => k > q,
            })
            .collect();
          let mut it = map.iter();
          let mut got = Vec::new();
          if let Some(first) = it.seek_lower_bound(bound) {
            got.push((first.key(), first.value()));
            got.extend(it.map(|e| (e.key(), e.value())));
          }
          assert_eq!(got, want, "seek_lower_bound({bound:?}) + next()");
        }

        // Deterministic multi-step `seek_upper_bound` + `entry.prev()` across all bound kinds.
        let mut upper_bounds = vec![Bound::Unbounded];
        for &q in &probes {
          upper_bounds.push(Bound::Included(q));
          upper_bounds.push(Bound::Excluded(q));
        }
        for bound in upper_bounds {
          let want: Vec<(u64, u64)> = ordered
            .iter()
            .copied()
            .filter(|&(k, _)| match bound {
              Bound::Unbounded => true,
              Bound::Included(q) => k <= q,
              Bound::Excluded(q) => k < q,
            })
            .collect();
          let mut it = map.iter();
          let mut got = Vec::new();
          if let Some(mut cur) = it.seek_upper_bound(bound) {
            got.push((cur.key(), cur.value()));
            while let Some(prev) = cur.prev() {
              got.push((prev.key(), prev.value()));
              cur = prev;
            }
            got.reverse();
          }
          assert_eq!(got, want, "seek_upper_bound({bound:?}) + prev()");
        }

        // Randomized interleaved seek/step state machine against an index shadow cursor.
        let mut rng = Lcg(0x00c0_ffee_1234_5678);
        let big = $map::<u64, u64>::new(ARENA).unwrap();
        let mut ref_map = BTreeMap::<u64, u64>::new();
        for i in 0..64u64 {
          let k = i * 3 + 1;
          big.insert(k, k ^ 0x55aa).unwrap();
          ref_map.insert(k, k ^ 0x55aa);
        }
        for i in (0..64u64).step_by(5) {
          let k = i * 3 + 1;
          big.remove(k);
          ref_map.remove(&k);
        }
        let entries: Vec<(u64, u64)> = ref_map.into_iter().collect();
        let n = entries.len();

        let mut it = big.iter();
        // Shadow state mirrors `Walk`: front index (last yielded from front), back index (last
        // yielded from back), and whether the walk is exhausted.
        let mut front: Option<usize> = None;
        let mut back: Option<usize> = None;
        let mut finished = false;

        for step in 0..250 {
          let q = rng.below(205) as u64;
          match rng.below(6) {
            0 => {
              let bound = match rng.below(3) {
                0 => Bound::Unbounded,
                1 => Bound::Included(q),
                _ => Bound::Excluded(q),
              };
              let idx = entries.iter().position(|&(k, _)| match bound {
                Bound::Unbounded => true,
                Bound::Included(t) => k >= t,
                Bound::Excluded(t) => k > t,
              });
              let got = it.seek_lower_bound(bound).map(|e| (e.key(), e.value()));
              assert_eq!(got, idx.map(|i| entries[i]), "step {step} seek_lower");
              back = None;
              if let Some(i) = idx {
                front = Some(i);
                finished = false;
              } else {
                front = None;
                finished = true;
              }
            }
            1 => {
              let bound = match rng.below(3) {
                0 => Bound::Unbounded,
                1 => Bound::Included(q),
                _ => Bound::Excluded(q),
              };
              let idx = entries.iter().rposition(|&(k, _)| match bound {
                Bound::Unbounded => true,
                Bound::Included(t) => k <= t,
                Bound::Excluded(t) => k < t,
              });
              let got = it.seek_upper_bound(bound).map(|e| (e.key(), e.value()));
              assert_eq!(got, idx.map(|i| entries[i]), "step {step} seek_upper");
              back = None;
              if let Some(i) = idx {
                front = Some(i);
                finished = false;
              } else {
                front = None;
                finished = true;
              }
            }
            2 | 3 => {
              let exp = if finished {
                None
              } else {
                let next_i = front.map_or(0, |f| f + 1);
                let stop = back.unwrap_or(n);
                if next_i < stop {
                  front = Some(next_i);
                  Some(entries[next_i])
                } else {
                  front = None;
                  back = None;
                  finished = true;
                  None
                }
              };
              let got = it.next().map(|e| (e.key(), e.value()));
              assert_eq!(got, exp, "step {step} next");
            }
            _ => {
              let exp = if finished {
                None
              } else {
                let next_b = match back {
                  Some(0) => None,
                  Some(b) => Some(b - 1),
                  None if n > 0 => Some(n - 1),
                  None => None,
                };
                match next_b {
                  Some(b) if front.is_none_or(|f| b > f) => {
                    back = Some(b);
                    Some(entries[b])
                  }
                  _ => {
                    front = None;
                    back = None;
                    finished = true;
                    None
                  }
                }
              };
              let got = it.next_back().map(|e| (e.key(), e.value()));
              assert_eq!(got, exp, "step {step} next_back");
            }
          }
        }
      }

      #[test]
      fn bounded_range_seeks_clamp_strictly_in_ascend_and_descend() {
        let up = $map::<u64, u64>::new(ARENA).unwrap();
        let down = $map::<u64, u64, Descend>::with_comparator(ARENA, Descend).unwrap();
        let keys = [10u64, 20, 30, 40, 50, 60, 70];
        for &k in &keys {
          up.insert(k, k).unwrap();
          down.insert(k, k).unwrap();
        }
        let ordered_up: Vec<(u64, u64)> = keys.iter().map(|&k| (k, k)).collect();
        let ordered_down: Vec<(u64, u64)> = keys.iter().rev().map(|&k| (k, k)).collect();
        let probes = [5u64, 10, 20, 25, 40, 55, 60, 70, 75];

        let mut seek_bounds = vec![Bound::Unbounded];
        for &q in &probes {
          seek_bounds.push(Bound::Included(q));
          seek_bounds.push(Bound::Excluded(q));
        }

        // Ascend: range bounds around (20, 60) with live backing keys 10, 20, 60, 70 right at/outside edges.
        for &(r_start, r_end) in &[
          (Bound::Included(20u64), Bound::Included(60u64)),
          (Bound::Included(20), Bound::Excluded(60)),
          (Bound::Excluded(20), Bound::Included(60)),
          (Bound::Excluded(20), Bound::Excluded(60)),
        ] {
          let window = filter_in_order(&ordered_up, r_start, r_end, u64::cmp);
          for &sb in &seek_bounds {
            let exp_fwd: Vec<(u64, u64)> = window
              .iter()
              .copied()
              .filter(|&(k, _)| match sb {
                Bound::Unbounded => true,
                Bound::Included(q) => k >= q,
                Bound::Excluded(q) => k > q,
              })
              .collect();
            let mut r = up.range((r_start, r_end));
            let mut got_fwd = Vec::new();
            if let Some(first) = r.seek_lower_bound(sb) {
              got_fwd.push((first.key(), first.value()));
              got_fwd.extend(r.map(|e| (e.key(), e.value())));
            }
            assert_eq!(
              got_fwd, exp_fwd,
              "ascend range ({r_start:?}, {r_end:?}) seek_lower({sb:?})"
            );

            let exp_up = window.iter().copied().rfind(|&(k, _)| match sb {
              Bound::Unbounded => true,
              Bound::Included(q) => k <= q,
              Bound::Excluded(q) => k < q,
            });
            let mut r2 = up.range((r_start, r_end));
            let got_up = r2.seek_upper_bound(sb).map(|e| (e.key(), e.value()));
            assert_eq!(
              got_up, exp_up,
              "ascend range ({r_start:?}, {r_end:?}) seek_upper({sb:?})"
            );
          }
        }

        // Descend: range bounds around (60, 20) where map order is descending (`b.cmp(&a)`).
        for &(r_start, r_end) in &[
          (Bound::Included(60u64), Bound::Included(20u64)),
          (Bound::Included(60), Bound::Excluded(20)),
          (Bound::Excluded(60), Bound::Included(20)),
          (Bound::Excluded(60), Bound::Excluded(20)),
        ] {
          let window = filter_in_order(&ordered_down, r_start, r_end, |a, b| b.cmp(a));
          for &sb in &seek_bounds {
            let exp_fwd: Vec<(u64, u64)> = window
              .iter()
              .copied()
              .filter(|&(k, _)| match sb {
                Bound::Unbounded => true,
                Bound::Included(q) => b_cmp_desc(k, q) != Ordering::Less,
                Bound::Excluded(q) => b_cmp_desc(k, q) == Ordering::Greater,
              })
              .collect();
            let mut r = down.range((r_start, r_end));
            let mut got_fwd = Vec::new();
            if let Some(first) = r.seek_lower_bound(sb) {
              got_fwd.push((first.key(), first.value()));
              got_fwd.extend(r.map(|e| (e.key(), e.value())));
            }
            assert_eq!(
              got_fwd, exp_fwd,
              "descend range ({r_start:?}, {r_end:?}) seek_lower({sb:?})"
            );

            let exp_up = window.iter().copied().rfind(|&(k, _)| match sb {
              Bound::Unbounded => true,
              Bound::Included(q) => b_cmp_desc(k, q) != Ordering::Greater,
              Bound::Excluded(q) => b_cmp_desc(k, q) == Ordering::Less,
            });
            let mut r2 = down.range((r_start, r_end));
            let got_up = r2.seek_upper_bound(sb).map(|e| (e.key(), e.value()));
            assert_eq!(
              got_up, exp_up,
              "descend range ({r_start:?}, {r_end:?}) seek_upper({sb:?})"
            );
          }
        }
      }

      #[test]
      fn held_entry_navigation_across_removal_and_revival() {
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        map.insert(10, 100).unwrap();
        map.insert(20, 200).unwrap();
        map.insert(30, 300).unwrap();

        let held = map.get(20).unwrap();
        assert_eq!(held.value(), 200);

        assert_eq!(map.remove(20).unwrap().value(), 200);
        let prev = held.prev().unwrap();
        assert_eq!((prev.key(), prev.value()), (10, 100));
        let skipped_next = prev.next().unwrap();
        assert_eq!((skipped_next.key(), skipped_next.value()), (30, 300));

        let next = held.next().unwrap();
        assert_eq!((next.key(), next.value()), (30, 300));
        let skipped_prev = next.prev().unwrap();
        assert_eq!((skipped_prev.key(), skipped_prev.value()), (10, 100));

        // Revive the removed key with a new value; stepping back across it sees the new value.
        assert!(map.insert(20, 2222).unwrap().is_none());
        let revived_fwd = held.prev().unwrap().next().unwrap();
        assert_eq!((revived_fwd.key(), revived_fwd.value()), (20, 2222));
        let revived_bwd = held.next().unwrap().prev().unwrap();
        assert_eq!((revived_bwd.key(), revived_bwd.value()), (20, 2222));
      }

      #[test]
      fn live_iter_and_range_skip_entries_removed_mid_walk() {
        // Forward iteration with first, middle, and last entries removed while iterator is live.
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30, 40, 50, 60] {
          map.insert(k, k).unwrap();
        }
        let mut it = map.iter();
        map.remove(10);
        assert_eq!(it.next().unwrap().key(), 20);
        map.remove(30);
        map.remove(40);
        map.remove(60);
        assert_eq!(it.next().unwrap().key(), 50);
        assert!(it.next().is_none());

        // Reverse iteration with back, middle, and front entries removed while live.
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30, 40, 50, 60] {
          map.insert(k, k).unwrap();
        }
        let mut it = map.iter();
        map.remove(60);
        assert_eq!(it.next_back().unwrap().key(), 50);
        map.remove(40);
        map.remove(30);
        map.remove(10);
        assert_eq!(it.next_back().unwrap().key(), 20);
        assert!(it.next_back().is_none());

        // Bounded range with boundary and interior entries removed mid-walk.
        let map = $map::<u64, u64>::new(ARENA).unwrap();
        for k in [10u64, 20, 30, 40, 50, 60] {
          map.insert(k, k).unwrap();
        }
        let mut r = map.range(20..=50);
        map.remove(20);
        assert_eq!(r.next().unwrap().key(), 30);
        map.remove(40);
        map.remove(50);
        assert!(r.next().is_none());
      }

      #[test]
      fn boundary_keys_empty_zero_and_all_ff_ascend_and_descend() {
        let keys: [&[u8]; 11] = [
          b"",
          b"\x00",
          b"\x00\x00",
          b"\x00\xff",
          b"\x7f",
          b"\xff",
          b"\xff\x00",
          b"\xff\xff",
          b"\xff\xff\xff",
          b"\xff\xff\xff\xff",
          b"\xff\xff\xff\xff\xff",
        ];

        // Sole-key round trip for empty key and all-0xFF sentinel-like key in both orders.
        for sole in [b"".as_slice(), b"\xff\xff\xff\xff".as_slice()] {
          let up = $map::<[u8], [u8]>::new(ARENA).unwrap();
          assert!(up.insert(sole, b"v").unwrap().is_none());
          assert!(up.contains(sole));
          assert_eq!(up.get(sole).unwrap().value(), b"v");
          assert_eq!(up.first().unwrap().key(), sole);
          assert_eq!(up.last().unwrap().key(), sole);
          assert_eq!(up.lower_bound(Bound::Included(sole)).unwrap().key(), sole);
          assert_eq!(up.upper_bound(Bound::Included(sole)).unwrap().key(), sole);
          assert!(up.lower_bound(Bound::Excluded(sole)).is_none());
          assert!(up.upper_bound(Bound::Excluded(sole)).is_none());
          assert_eq!(up.iter().map(|e| e.key()).collect::<Vec<_>>(), [sole]);
          assert_eq!(up.iter().rev().map(|e| e.key()).collect::<Vec<_>>(), [sole]);
          assert_eq!(up.range(..).map(|e| e.key()).collect::<Vec<_>>(), [sole]);
          assert_eq!(up.remove(sole).unwrap().value(), b"v");
          assert!(up.first().is_none());

          let down = $map::<[u8], [u8], Descend>::with_comparator(ARENA, Descend).unwrap();
          assert!(down.insert(sole, b"v").unwrap().is_none());
          assert!(down.contains(sole));
          assert_eq!(down.get(sole).unwrap().value(), b"v");
          assert_eq!(down.first().unwrap().key(), sole);
          assert_eq!(down.last().unwrap().key(), sole);
          assert_eq!(down.lower_bound(Bound::Included(sole)).unwrap().key(), sole);
          assert_eq!(down.upper_bound(Bound::Included(sole)).unwrap().key(), sole);
          assert!(down.lower_bound(Bound::Excluded(sole)).is_none());
          assert!(down.upper_bound(Bound::Excluded(sole)).is_none());
          assert_eq!(down.iter().map(|e| e.key()).collect::<Vec<_>>(), [sole]);
          assert_eq!(
            down.iter().rev().map(|e| e.key()).collect::<Vec<_>>(),
            [sole]
          );
          assert_eq!(down.range(..).map(|e| e.key()).collect::<Vec<_>>(), [sole]);
          assert_eq!(down.remove(sole).unwrap().value(), b"v");
          assert!(down.first().is_none());
        }

        // Full set inserted in shuffled order under Ascend and Descend.
        let insert_order = [9usize, 0, 5, 10, 2, 7, 1, 8, 4, 6, 3];
        let up = $map::<[u8], u64>::new(ARENA).unwrap();
        let down = $map::<[u8], u64, Descend>::with_comparator(ARENA, Descend).unwrap();
        for &idx in &insert_order {
          up.insert(keys[idx], idx as u64).unwrap();
          down.insert(keys[idx], idx as u64).unwrap();
        }

        let up_keys: Vec<&[u8]> = up.iter().map(|e| e.key()).collect();
        assert_eq!(up_keys, keys);
        let up_rev: Vec<&[u8]> = up.iter().rev().map(|e| e.key()).collect();
        let mut keys_rev = keys.to_vec();
        keys_rev.reverse();
        assert_eq!(up_rev, keys_rev);
        assert_eq!(up.first().unwrap().key(), b"");
        assert_eq!(up.last().unwrap().key(), b"\xff\xff\xff\xff\xff");
        assert_eq!(up.lower_bound(Bound::Excluded(b"")).unwrap().key(), b"\x00");
        assert_eq!(
          up.upper_bound(Bound::Excluded(b"\xff\xff\xff\xff"))
            .unwrap()
            .key(),
          b"\xff\xff\xff"
        );
        let up_slice: Vec<&[u8]> = up
          .range(b"".as_slice()..=b"\xff\xff\xff\xff".as_slice())
          .map(|e| e.key())
          .collect();
        assert_eq!(up_slice, &keys[..10]);

        let down_keys: Vec<&[u8]> = down.iter().map(|e| e.key()).collect();
        assert_eq!(down_keys, keys_rev);
        let down_rev: Vec<&[u8]> = down.iter().rev().map(|e| e.key()).collect();
        assert_eq!(down_rev, keys);
        assert_eq!(down.first().unwrap().key(), b"\xff\xff\xff\xff\xff");
        assert_eq!(down.last().unwrap().key(), b"");
        assert_eq!(
          down
            .lower_bound(Bound::Excluded(b"\xff\xff\xff\xff\xff"))
            .unwrap()
            .key(),
          b"\xff\xff\xff\xff"
        );
        assert_eq!(
          down.upper_bound(Bound::Excluded(b"")).unwrap().key(),
          b"\x00"
        );

        assert!(up.remove(b"").is_some());
        assert!(up.remove(b"\xff\xff\xff\xff\xff").is_some());
        assert_eq!(up.first().unwrap().key(), b"\x00");
        assert_eq!(up.last().unwrap().key(), b"\xff\xff\xff\xff");

        assert!(down.remove(b"").is_some());
        assert!(down.remove(b"\xff\xff\xff\xff\xff").is_some());
        assert_eq!(down.first().unwrap().key(), b"\xff\xff\xff\xff");
        assert_eq!(down.last().unwrap().key(), b"\x00");
      }

      #[test]
      fn descend_and_custom_reverse_comparator_bounds_and_extrema() {
        let down = $map::<u64, u64, Descend>::with_comparator(ARENA, Descend).unwrap();
        let custom =
          $map::<u64, u64, By<ReverseU64>>::with_comparator(ARENA, By(ReverseU64)).unwrap();

        for k in [10u64, 20, 30, 40, 50] {
          down.insert(k, k * 10).unwrap();
          custom.insert(k, k * 10).unwrap();
        }

        macro_rules! check_reverse {
          ($m:expr) => {{
            assert_eq!($m.first().unwrap().key(), 50);
            assert_eq!($m.last().unwrap().key(), 10);
            assert_eq!(
              $m.iter().map(|e| e.key()).collect::<Vec<_>>(),
              [50, 40, 30, 20, 10]
            );
            assert_eq!(
              $m.iter().rev().map(|e| e.key()).collect::<Vec<_>>(),
              [10, 20, 30, 40, 50]
            );

            // Remove both ends and verify extrema, bounds, and ranges skip tombstones.
            assert_eq!($m.remove(50).unwrap().value(), 500);
            assert_eq!($m.remove(10).unwrap().value(), 100);
            assert_eq!($m.first().unwrap().key(), 40);
            assert_eq!($m.last().unwrap().key(), 20);
            assert_eq!($m.lower_bound(Bound::Unbounded).unwrap().key(), 40);
            assert_eq!($m.upper_bound(Bound::Unbounded).unwrap().key(), 20);

            let live = [(40u64, 400u64), (30, 300), (20, 200)];
            for q in [5u64, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55] {
              let exp_ge = live
                .iter()
                .copied()
                .find(|&(k, _)| b_cmp_desc(k, q) != Ordering::Less);
              let exp_gt = live
                .iter()
                .copied()
                .find(|&(k, _)| b_cmp_desc(k, q) == Ordering::Greater);
              let exp_le = live
                .iter()
                .copied()
                .rfind(|&(k, _)| b_cmp_desc(k, q) != Ordering::Greater);
              let exp_lt = live
                .iter()
                .copied()
                .rfind(|&(k, _)| b_cmp_desc(k, q) == Ordering::Less);

              assert_eq!(
                $m.lower_bound(Bound::Included(q))
                  .map(|e| (e.key(), e.value())),
                exp_ge
              );
              assert_eq!(
                $m.lower_bound(Bound::Excluded(q))
                  .map(|e| (e.key(), e.value())),
                exp_gt
              );
              assert_eq!(
                $m.upper_bound(Bound::Included(q))
                  .map(|e| (e.key(), e.value())),
                exp_le
              );
              assert_eq!(
                $m.upper_bound(Bound::Excluded(q))
                  .map(|e| (e.key(), e.value())),
                exp_lt
              );
            }

            assert_eq!(
              $m.range(40..20).map(|e| e.key()).collect::<Vec<_>>(),
              [40, 30]
            );
            assert_eq!(
              $m.range(40..20).rev().map(|e| e.key()).collect::<Vec<_>>(),
              [30, 40]
            );
            assert_eq!(
              $m.range((Bound::Excluded(40), Bound::Included(20)))
                .map(|e| e.key())
                .collect::<Vec<_>>(),
              [30, 20]
            );
            assert!($m.range(20..=40).next().is_none());
            assert!($m.range(20..=40).next_back().is_none());
          }};
        }

        check_reverse!(down);
        check_reverse!(custom);
      }

      #[test]
      fn custom_comparator_equivalent_distinct_bytes() {
        // Case-insensitive ASCII strings with distinct byte encodings comparing equal.
        let words = $map::<str, u64, By<AsciiFold>>::with_comparator(ARENA, By(AsciiFold)).unwrap();
        assert!(words.insert("Alpha", 1).unwrap().is_none());
        assert_eq!(words.len(), 1);
        assert!(words.contains("alpha"));
        assert!(words.contains("ALPHA"));
        assert_eq!(words.get("aLpHa").unwrap().value(), 1);

        let old = words.insert("ALPHA", 2).unwrap().unwrap();
        assert_eq!(old.value(), 1);
        assert_eq!(words.len(), 1);
        assert_eq!(words.get("alpha").unwrap().value(), 2);

        let kept = words.get_or_insert("alpha", 3).unwrap().unwrap();
        assert_eq!(kept.value(), 2);
        assert_eq!(words.len(), 1);

        let removed = words.remove("aLpHa").unwrap();
        assert_eq!(removed.value(), 2);
        assert!(!words.contains("Alpha"));
        assert!(!words.contains("ALPHA"));
        assert!(!words.contains("alpha"));
        assert!(words.get("Alpha").is_none());

        // Floating-point keys where `+0.0f32` and `-0.0f32` have distinct bytes but compare equal.
        let floats = $map::<StoredF32, u64, By<ZeroNormalizedFloat>>::with_comparator(
          ARENA,
          By(ZeroNormalizedFloat),
        )
        .unwrap();
        assert!(floats.insert(-1.0f32, 10).unwrap().is_none());
        assert!(floats.insert(0.0f32, 20).unwrap().is_none());
        assert!(floats.insert(1.0f32, 30).unwrap().is_none());
        assert_eq!(floats.len(), 3);

        assert!(floats.contains(-0.0f32));
        assert_eq!(floats.get(-0.0f32).unwrap().value(), 20);

        let old = floats.insert(-0.0f32, 25).unwrap().unwrap();
        assert_eq!(old.value(), 20);
        assert_eq!(floats.len(), 3);
        assert_eq!(floats.get(0.0f32).unwrap().value(), 25);
        assert_eq!(floats.get(-0.0f32).unwrap().value(), 25);

        let ordered_vals: Vec<u64> = floats.iter().map(|e| e.value()).collect();
        assert_eq!(ordered_vals, [10, 25, 30]);

        let removed = floats.remove(-0.0f32).unwrap();
        assert_eq!(removed.value(), 25);
        assert!(!floats.contains(0.0f32));
        assert!(!floats.contains(-0.0f32));
        assert!(floats.get(0.0f32).is_none());
      }
    }
  };
}

fn b_cmp_desc(a: u64, b: u64) -> Ordering {
  b.cmp(&a)
}

walks_and_orders_suite!(sync_walks_and_orders, SyncSkipMap);
walks_and_orders_suite!(local_walks_and_orders, LocalSkipMap);
