//! Differential model tests against `BTreeMap` for all four maps, `Ascend`, `Descend`, `By`,
//! `With`, trailers (`Ttl` and `Expires`), and `*_by` queries, forwards and backwards.

use core::{cmp::Ordering, ops::Bound};
use std::{collections::BTreeMap, vec, vec::Vec};

use keyway::{Ascend, Comparable, Descend, Natural};

use crate::{By, With};

use super::{
  ByPersonId, FirstByte, FirstThree, LeU64, Person, PersonStore, Prefix, Random, Ttl, ARENA_SIZE,
};

const OPS: usize = if cfg!(miri) { 60 } else { 300 };

fn check_bounds<T: PartialEq + core::fmt::Debug>(fwd: &[T], mut bwd: Vec<T>, model: &[T]) {
  bwd.reverse();
  assert_eq!(fwd, model);
  assert_eq!(bwd.as_slice(), model);
}

fn prefix_cmp(key: &str, prefix: Prefix<'_>, descending: bool) -> Ordering {
  let ord = Comparable::compare(&key, &prefix);
  if descending {
    ord.reverse()
  } else {
    ord
  }
}

fn visible_prefix_model(
  rows: &[(&'static str, u64, Option<u64>)],
  descending: bool,
  coarser: bool,
  snapshot: u64,
) -> Vec<(&'static str, u64, u64)> {
  let mut sorted: Vec<_> = rows
    .iter()
    .copied()
    .filter(|&(_, v, _)| v <= snapshot)
    .collect();
  sorted.sort_by(|a, b| {
    let key_ord = if descending {
      b.0.cmp(a.0)
    } else {
      a.0.cmp(b.0)
    };
    key_ord.then(b.1.cmp(&a.1))
  });
  let mut out = Vec::new();
  let mut prev_group: Option<&str> = None;
  for (k, v, val) in sorted {
    let group = if coarser { &k[..k.len().min(3)] } else { k };
    if prev_group == Some(group) {
      continue;
    }
    prev_group = Some(group);
    if let Some(val) = val {
      out.push((k, v, val));
    }
  }
  out
}

fn filter_prefix_range(
  visible: &[(&'static str, u64, u64)],
  start: Bound<Prefix<'_>>,
  end: Bound<Prefix<'_>>,
  descending: bool,
) -> Vec<(&'static str, u64, u64)> {
  visible
    .iter()
    .copied()
    .filter(|&(k, _, _)| {
      let ge = match start {
        Bound::Unbounded => true,
        Bound::Included(p) => prefix_cmp(k, p, descending) != Ordering::Less,
        Bound::Excluded(p) => prefix_cmp(k, p, descending) == Ordering::Greater,
      };
      let le = match end {
        Bound::Unbounded => true,
        Bound::Included(p) => prefix_cmp(k, p, descending) != Ordering::Greater,
        Bound::Excluded(p) => prefix_cmp(k, p, descending) == Ordering::Less,
      };
      ge && le
    })
    .collect()
}

macro_rules! model_unversioned {
  ($mod_name:ident, $map:path) => {
    mod $mod_name {
      use $map as Map;

      use super::*;

      #[test]
      fn ascend_and_descend_against_btreemap() {
        let mut rng = Random(0x1111_2222);
        let up = Map::<u64, u64>::new(ARENA_SIZE).unwrap();
        let down = Map::<u64, u64, Descend>::with_comparator(ARENA_SIZE, Descend).unwrap();
        let mut model = BTreeMap::<u64, u64>::new();

        for step in 0..OPS {
          let k = rng.below(40) as u64;
          let v = step as u64;
          match rng.below(4) {
            0 => {
              let exp = model.insert(k, v);
              assert_eq!(up.insert(k, v).unwrap().map(|e| e.value()), exp);
              assert_eq!(down.insert(k, v).unwrap().map(|e| e.value()), exp);
            }
            1 => {
              let exp = model.get(&k).copied();
              if exp.is_none() {
                model.insert(k, v);
              }
              assert_eq!(up.get_or_insert(k, v).unwrap().map(|e| e.value()), exp);
              assert_eq!(down.get_or_insert(k, v).unwrap().map(|e| e.value()), exp);
            }
            2 => {
              let exp = model.remove(&k);
              assert_eq!(up.remove(k).map(|e| e.value()), exp);
              assert_eq!(down.remove(k).map(|e| e.value()), exp);
            }
            _ => {
              let exp = model.get(&k).copied();
              assert_eq!(up.get(k).map(|e| e.value()), exp);
              assert_eq!(down.get(k).map(|e| e.value()), exp);
              assert_eq!(up.contains(k), exp.is_some());
              assert_eq!(down.contains(k), exp.is_some());
            }
          }
        }

        let want_up: Vec<_> = model.iter().map(|(&k, &v)| (k, v)).collect();
        let mut want_down = want_up.clone();
        want_down.reverse();

        let fwd_up: Vec<_> = up.iter().map(|e| (e.key(), e.value())).collect();
        let bwd_up: Vec<_> = up.iter().rev().map(|e| (e.key(), e.value())).collect();
        check_bounds(&fwd_up, bwd_up, &want_up);

        let fwd_down: Vec<_> = down.iter().map(|e| (e.key(), e.value())).collect();
        let bwd_down: Vec<_> = down.iter().rev().map(|e| (e.key(), e.value())).collect();
        check_bounds(&fwd_down, bwd_down, &want_down);

        // Ranges and bounds.
        for (a, b) in [(5u64, 25u64), (0, 39), (10, 10), (20, 10)] {
          let want: Vec<_> = if a <= b {
            model.range(a..=b).map(|(&k, &v)| (k, v)).collect()
          } else {
            Vec::new()
          };
          let fwd: Vec<_> = up.range(a..=b).map(|e| (e.key(), e.value())).collect();
          let bwd: Vec<_> = up
            .range(a..=b)
            .rev()
            .map(|e| (e.key(), e.value()))
            .collect();
          check_bounds(&fwd, bwd, &want);

          let want_rev: Vec<_> = want.iter().copied().rev().collect();
          let fwd_d: Vec<_> = down.range(b..=a).map(|e| (e.key(), e.value())).collect();
          let bwd_d: Vec<_> = down
            .range(b..=a)
            .rev()
            .map(|e| (e.key(), e.value()))
            .collect();
          check_bounds(&fwd_d, bwd_d, &want_rev);
        }

        // `first`, `last`, `next`, `prev`.
        assert_eq!(
          up.first().map(|e| (e.key(), e.value())),
          want_up.first().copied()
        );
        assert_eq!(
          up.last().map(|e| (e.key(), e.value())),
          want_up.last().copied()
        );
        if let Some(mut cur) = up.first() {
          let mut walked = vec![(cur.key(), cur.value())];
          while let Some(next) = cur.next() {
            walked.push((next.key(), next.value()));
            cur = next;
          }
          assert_eq!(walked, want_up);
          let mut back = vec![(cur.key(), cur.value())];
          while let Some(prev) = cur.prev() {
            back.push((prev.key(), prev.value()));
            cur = prev;
          }
          back.reverse();
          assert_eq!(back, want_up);
        }

        up.check().unwrap();
        down.check().unwrap();
      }

      #[test]
      fn by_natural_and_query_by_against_btreemap() {
        let mut rng = Random(0x3333_4444);
        let map = Map::<LeU64, u64, By<Natural>>::with_comparator(ARENA_SIZE, By(Natural)).unwrap();
        let mut model = BTreeMap::<u64, u64>::new();

        for step in 0..OPS {
          let k = (rng.below(50) as u64) * 257;
          let v = step as u64;
          match rng.below(3) {
            0 => {
              let exp = model.insert(k, v);
              assert_eq!(map.insert(k, v).unwrap().map(|e| e.value()), exp);
            }
            1 => {
              let exp = model.remove(&k);
              assert_eq!(map.remove(k).map(|e| e.value()), exp);
            }
            _ => {
              assert_eq!(map.get(k).map(|e| e.value()), model.get(&k).copied());
            }
          }
        }
        let want: Vec<_> = model.iter().map(|(&k, &v)| (k, v)).collect();
        let fwd: Vec<_> = map.iter().map(|e| (e.key(), e.value())).collect();
        let bwd: Vec<_> = map.iter().rev().map(|e| (e.key(), e.value())).collect();
        check_bounds(&fwd, bwd, &want);
        map.check().unwrap();

        // `By(ByPersonId)` with `*_by` queries taking `u64` directly.
        let people =
          Map::<PersonStore, u64, By<ByPersonId>>::with_comparator(ARENA_SIZE, By(ByPersonId))
            .unwrap();
        let rows = [
          (Person { id: 1, name: "ada" }, 10u64),
          (Person { id: 3, name: "bob" }, 30),
          (
            Person {
              id: 3,
              name: "cleo",
            },
            31,
          ),
          (Person { id: 7, name: "dan" }, 70),
          (Person { id: 9, name: "eve" }, 90),
        ];
        for (p, v) in rows {
          people.insert(p, v).unwrap();
        }
        assert!(people.contains_by(3u64));
        assert!(!people.contains_by(5u64));
        assert_eq!(people.get_by(3u64).unwrap().value(), 30);
        assert_eq!(
          people
            .lower_bound_by(Bound::Included(4u64))
            .unwrap()
            .key()
            .id,
          7
        );
        assert_eq!(
          people
            .upper_bound_by(Bound::Excluded(7u64))
            .unwrap()
            .key()
            .id,
          3
        );
        let range_fwd: Vec<_> = people.range_by(2u64..=8u64).map(|e| e.value()).collect();
        let mut range_bwd: Vec<_> = people
          .range_by(2u64..=8u64)
          .rev()
          .map(|e| e.value())
          .collect();
        range_bwd.reverse();
        assert_eq!(range_fwd, [30, 31, 70]);
        assert_eq!(range_bwd, [30, 31, 70]);
        people.check().unwrap();
      }

      #[test]
      fn with_coarser_equivalence_against_model() {
        let mut rng = Random(0x5555_6666);
        let map = Map::<[u8], u64, With<Ascend, FirstByte>>::with_comparator(
          ARENA_SIZE,
          With(Ascend, FirstByte),
        )
        .unwrap();
        // Model maps exact 2-byte key -> Option<u64> (None = removed).
        let mut model = BTreeMap::<[u8; 2], Option<u64>>::new();

        for step in 0..OPS {
          let k = [b'a' + (rng.below(6) as u8), b'0' + (rng.below(5) as u8)];
          match rng.below(3) {
            0 => {
              map.insert(&k, step as u64).unwrap();
              model.insert(k, Some(step as u64));
            }
            1 => {
              map.remove(&k);
              if let Some(slot) = model.get_mut(&k) {
                *slot = None;
              }
            }
            _ => {
              if let Some(Some(prev)) = model.get(&k).copied() {
                assert_eq!(
                  map.get_or_insert(&k, step as u64).unwrap().unwrap().value(),
                  prev
                );
              } else {
                assert!(map.get_or_insert(&k, step as u64).unwrap().is_none());
                model.insert(k, Some(step as u64));
              }
            }
          }
        }

        let expected = |start: Bound<[u8; 2]>, end: Bound<[u8; 2]>| -> Vec<([u8; 2], u64)> {
          let empty = match (start, end) {
            (Bound::Included(a), Bound::Included(b)) => a > b,
            (Bound::Included(a) | Bound::Excluded(a), Bound::Excluded(b))
            | (Bound::Excluded(a), Bound::Included(b)) => a >= b,
            _ => false,
          };
          if empty {
            return Vec::new();
          }
          let mut out = Vec::new();
          let mut last_group: Option<u8> = None;
          for (&k, &v) in model.range((start, end)) {
            if last_group == Some(k[0]) {
              continue;
            }
            last_group = Some(k[0]);
            if let Some(v) = v {
              out.push((k, v));
            }
          }
          out
        };

        let want = expected(Bound::Unbounded, Bound::Unbounded);
        let fwd: Vec<_> = map
          .iter()
          .map(|e| ([e.key()[0], e.key()[1]], e.value()))
          .collect();
        let bwd: Vec<_> = map
          .iter()
          .rev()
          .map(|e| ([e.key()[0], e.key()[1]], e.value()))
          .collect();
        check_bounds(&fwd, bwd, &want);

        // Ranges that start in the middle of an equivalence group.
        for g1 in 0..6u8 {
          for s1 in 0..5u8 {
            let start = [b'a' + g1, b'0' + s1];
            let end = [b'a' + (g1 + 2).min(5), b'3'];
            let want = expected(Bound::Included(start), Bound::Excluded(end));
            let fwd: Vec<_> = map
              .range(start.as_slice()..end.as_slice())
              .map(|e| ([e.key()[0], e.key()[1]], e.value()))
              .collect();
            let bwd: Vec<_> = map
              .range(start.as_slice()..end.as_slice())
              .rev()
              .map(|e| ([e.key()[0], e.key()[1]], e.value()))
              .collect();
            check_bounds(&fwd, bwd, &want);
          }
        }
        map.check().unwrap();
      }

      #[test]
      fn trailer_against_btreemap() {
        let mut rng = Random(0x7777_8888);
        let map = Map::<u64, u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        // Exact state: key -> (Option<value>, expiry)
        let mut model = BTreeMap::<u64, (Option<u64>, u64)>::new();

        for step in 0..OPS {
          let k = rng.below(30) as u64;
          let ttl = (rng.below(50) + 1) as u64;
          match rng.below(3) {
            0 => {
              map.insert_with_trailer(k, step as u64, Ttl(ttl)).unwrap();
              model.insert(k, (Some(step as u64), ttl));
            }
            1 => {
              map.remove_with_trailer(k, Ttl(ttl)).unwrap();
              if let Some(slot) = model.get_mut(&k) {
                if slot.0.is_some() {
                  *slot = (None, ttl);
                }
              }
            }
            _ => {
              // `get_or_insert_with_trailer` uses `Ttl::now() == 0`, so every `ttl >= 1` is live.
              let live = model.get(&k).and_then(|&(v, t)| (0 < t).then_some(v)?);
              if let Some(prev) = live {
                assert_eq!(
                  map
                    .get_or_insert_with_trailer(k, step as u64, Ttl(ttl))
                    .unwrap()
                    .unwrap()
                    .value(),
                  prev
                );
              } else {
                assert!(map
                  .get_or_insert_with_trailer(k, step as u64, Ttl(ttl))
                  .unwrap()
                  .is_none());
                model.insert(k, (Some(step as u64), ttl));
              }
            }
          }
        }

        for now in [0u64, 10, 25, 40, 100] {
          let want: Vec<_> = model
            .iter()
            .filter_map(|(&k, &(v, t))| (now < t).then_some(v.map(|val| (k, val, t)))?)
            .collect();
          let view = map.valid_at(now);
          let fwd: Vec<_> = view
            .iter()
            .map(|e| (e.key(), e.value(), e.trailer().0))
            .collect();
          let bwd: Vec<_> = view
            .iter()
            .rev()
            .map(|e| (e.key(), e.value(), e.trailer().0))
            .collect();
          check_bounds(&fwd, bwd, &want);

          let want_all: Vec<_> = model
            .iter()
            .map(|(&k, &(v, t))| (k, v, t, now < t))
            .collect();
          let all_view = map.all().valid_at(now);
          let fwd_all: Vec<_> = all_view
            .iter()
            .map(|e| (e.key(), e.value(), e.trailer().0, e.is_valid()))
            .collect();
          let bwd_all: Vec<_> = all_view
            .iter()
            .rev()
            .map(|e| (e.key(), e.value(), e.trailer().0, e.is_valid()))
            .collect();
          check_bounds(&fwd_all, bwd_all, &want_all);
        }
        map.check().unwrap();
      }

      #[test]
      fn prefix_by_queries_against_model() {
        // Middle key `ab4a` has height 5 while first keys `ab0a` and `ab8a` have height 1, so
        // `Stand::At` in `first` stops on `ab4a` and misses earlier matching keys.
        const BASE: &[(&str, usize, u64)] = &[
          ("aa0a", 2, 1),
          ("ab0a", 1, 10),
          ("ab1a", 1, 11),
          ("ab2a", 2, 12),
          ("ab3a", 1, 13),
          ("ab4a", 5, 14),
          ("ab5a", 1, 15),
          ("ab6a", 2, 16),
          ("ab7a", 1, 17),
          ("ab8a", 1, 18),
          ("ac0a", 2, 20),
          ("ba0a", 2, 30),
        ];
        const WITH_EXTRA: &[(&str, usize, u64)] = &[("ab0b", 1, 110), ("ab4b", 1, 114)];

        macro_rules! check_order {
          ($target:expr, $descending:expr, $coarser:expr) => {{
            let map = $target;
            let mut rows: Vec<(&'static str, u64, Option<u64>)> = Vec::new();
            for &(k, h, v) in BASE {
              map.insert_at_height(h, k, v, ()).unwrap();
              rows.push((k, 0, Some(v)));
            }
            if $coarser {
              for &(k, h, v) in WITH_EXTRA {
                map.insert_at_height(h, k, v, ()).unwrap();
                rows.push((k, 0, Some(v)));
              }
            }

            let verify = |rows: &[(&'static str, u64, Option<u64>)]| {
              let visible = visible_prefix_model(rows, $descending, $coarser, 0);
              for p in ["aa", "ab", "ac", "az", "ba"] {
                let q = Prefix(p);
                let want_all = filter_prefix_range(
                  &visible,
                  Bound::Included(q),
                  Bound::Included(q),
                  $descending,
                );
                assert_eq!(map.contains_by(q), !want_all.is_empty());
                assert_eq!(
                  map.get_by(q).map(|e| (e.key(), 0u64, e.value())),
                  want_all.first().copied()
                );

                for b in [Bound::Unbounded, Bound::Included(q), Bound::Excluded(q)] {
                  let want_lo = filter_prefix_range(&visible, b, Bound::Unbounded, $descending);
                  assert_eq!(
                    map.lower_bound_by(b).map(|e| (e.key(), 0u64, e.value())),
                    want_lo.first().copied()
                  );
                  let want_hi = filter_prefix_range(&visible, Bound::Unbounded, b, $descending);
                  assert_eq!(
                    map.upper_bound_by(b).map(|e| (e.key(), 0u64, e.value())),
                    want_hi.last().copied()
                  );
                }
              }

              let pairs: &[(&str, &str)] = if $descending {
                &[
                  ("ba", "ab"),
                  ("ab", "ab"),
                  ("ac", "ab"),
                  ("az", "ab"),
                  ("ab", "ac"),
                  ("az", "az"),
                ]
              } else {
                &[
                  ("aa", "ab"),
                  ("ab", "ab"),
                  ("ab", "ac"),
                  ("ab", "az"),
                  ("ac", "ab"),
                  ("az", "az"),
                ]
              };
              for &(p1, p2) in pairs {
                let starts = [
                  Bound::Unbounded,
                  Bound::Included(Prefix(p1)),
                  Bound::Excluded(Prefix(p1)),
                ];
                let ends = [
                  Bound::Unbounded,
                  Bound::Included(Prefix(p2)),
                  Bound::Excluded(Prefix(p2)),
                ];
                for s in starts {
                  for e in ends {
                    let want = filter_prefix_range(&visible, s, e, $descending);
                    let fwd: Vec<_> = map
                      .range_by((s, e))
                      .map(|ent| (ent.key(), 0u64, ent.value()))
                      .collect();
                    let bwd: Vec<_> = map
                      .range_by((s, e))
                      .rev()
                      .map(|ent| (ent.key(), 0u64, ent.value()))
                      .collect();
                    check_bounds(&fwd, bwd, &want);
                  }
                }
              }
            };

            // 0 keys (`az`), 1 key (`ac`), and 9 keys (`ab`).
            verify(&rows);
            assert!(map.get_by(Prefix("az")).is_none());
            assert_eq!(map.get_by(Prefix("ac")).unwrap().key(), "ac0a");
            let first_ab = if $descending { "ab8a" } else { "ab0a" };
            let second_ab = if $descending { "ab7a" } else { "ab1a" };
            assert_eq!(map.get_by(Prefix("ab")).unwrap().key(), first_ab);
            assert_eq!(map.range_by(Prefix("ab")..=Prefix("ab")).count(), 9);

            // Remove the first matching key of `ab` and the sole key of `ac`.
            assert!(map.remove(first_ab).is_some());
            assert!(map.remove("ac0a").is_some());
            for row in &mut rows {
              if row.0 == first_ab || row.0 == "ac0a" {
                row.2 = None;
              }
            }
            verify(&rows);
            assert_eq!(map.get_by(Prefix("ab")).unwrap().key(), second_ab);
            assert!(map.get_by(Prefix("ac")).is_none());
            map.check().unwrap();
          }};
        }

        check_order!(Map::<str, u64>::new(ARENA_SIZE).unwrap(), false, false);
        check_order!(
          Map::<str, u64, Descend>::with_comparator(ARENA_SIZE, Descend).unwrap(),
          true,
          false
        );
        check_order!(
          Map::<str, u64, With<Ascend, FirstThree>>::with_comparator(
            ARENA_SIZE,
            With(Ascend, FirstThree),
          )
          .unwrap(),
          false,
          true
        );
        check_order!(
          Map::<str, u64, By<Natural>>::with_comparator(ARENA_SIZE, By(Natural)).unwrap(),
          false,
          false
        );
      }
    }
  };
}

macro_rules! model_versioned {
  ($mod_name:ident, $map:path) => {
    mod $mod_name {
      use $map as Map;

      use super::*;

      #[test]
      fn versioned_ascend_descend_by_with_trailer_against_btreemap() {
        let mut rng = Random(0x9999_aaaa);
        let up = Map::<u64, u64, Ascend, Ttl>::new(ARENA_SIZE).unwrap();
        let by =
          Map::<LeU64, u64, By<Natural>, Ttl>::with_comparator(ARENA_SIZE, By(Natural)).unwrap();
        // Model: (key, Reverse(version)) -> (Option<value>, expiry)
        let mut model = BTreeMap::<(u64, core::cmp::Reverse<u64>), (Option<u64>, u64)>::new();

        for step in 0..OPS {
          let k = rng.below(15) as u64;
          let ver = (rng.below(6) + 1) as u64;
          let ttl = (rng.below(40) + 1) as u64;
          if rng.below(3) == 0 {
            up.remove_with_trailer(ver, k, Ttl(ttl)).unwrap();
            by.remove_with_trailer(ver, k, Ttl(ttl)).unwrap();
            model
              .entry((k, core::cmp::Reverse(ver)))
              .and_modify(|slot| {
                if slot.0.is_some() {
                  *slot = (None, ttl);
                }
              })
              .or_insert((None, ttl));
          } else {
            up.insert_with_trailer(ver, k, step as u64, Ttl(ttl))
              .unwrap();
            by.insert_with_trailer(ver, k, step as u64, Ttl(ttl))
              .unwrap();
            model.insert((k, core::cmp::Reverse(ver)), (Some(step as u64), ttl));
          }
        }

        for ver in [0u64, 1, 3, 6, 10] {
          for now in [0u64, 15, 30, 100] {
            let mut want = Vec::new();
            let mut last_k = None;
            for (&(k, core::cmp::Reverse(v)), &(val, t)) in &model {
              if v > ver {
                continue;
              }
              if last_k == Some(k) {
                continue;
              }
              last_k = Some(k);
              if let Some(val) = val {
                if now < t {
                  want.push((k, v, val, t));
                }
              }
            }

            let v_up = up.at(ver).valid_at(now);
            let fwd_u: Vec<_> = v_up
              .iter()
              .map(|e| (e.key(), e.version(), e.value(), e.trailer().0))
              .collect();
            let bwd_u: Vec<_> = v_up
              .iter()
              .rev()
              .map(|e| (e.key(), e.version(), e.value(), e.trailer().0))
              .collect();
            check_bounds(&fwd_u, bwd_u, &want);

            let v_by = by.valid_at(now).at(ver);
            let fwd_b: Vec<_> = v_by
              .iter()
              .map(|e| (e.key(), e.version(), e.value(), e.trailer().0))
              .collect();
            let bwd_b: Vec<_> = v_by
              .iter()
              .rev()
              .map(|e| (e.key(), e.version(), e.value(), e.trailer().0))
              .collect();
            check_bounds(&fwd_b, bwd_b, &want);

            for &(k, v, val, _) in &want {
              let e = v_up.get(k).unwrap();
              assert_eq!((e.version(), e.value()), (v, val));
              let e = v_by.get(k).unwrap();
              assert_eq!((e.version(), e.value()), (v, val));
            }
          }
        }
        up.check().unwrap();
        by.check().unwrap();

        // Also test `With(Ascend, FirstByte)` on versioned maps forwards and backwards.
        let with_map = Map::<[u8], u64, With<Ascend, FirstByte>>::with_comparator(
          ARENA_SIZE,
          With(Ascend, FirstByte),
        )
        .unwrap();
        with_map.insert(1, b"a1", 10).unwrap();
        with_map.insert(2, b"a2", 20).unwrap();
        with_map.insert(3, b"a1", 30).unwrap();
        with_map.insert(1, b"b1", 40).unwrap();
        with_map.remove(2, b"b1").unwrap();

        // At version 2: `a1`@1 comes before `a2`@2 in byte order, so `a1`@1 represents group `a`;
        // `b1`@2 is a tombstone hiding `b1`@1.
        let fwd: Vec<_> = with_map
          .at(2)
          .iter()
          .map(|e| (e.key().to_vec(), e.version(), e.value()))
          .collect();
        let mut bwd: Vec<_> = with_map
          .at(2)
          .iter()
          .rev()
          .map(|e| (e.key().to_vec(), e.version(), e.value()))
          .collect();
        bwd.reverse();
        assert_eq!(fwd, [(b"a1".to_vec(), 1, 10)]);
        assert_eq!(bwd, [(b"a1".to_vec(), 1, 10)]);

        // At version 3: `a1`@3 represents group `a`.
        let fwd3: Vec<_> = with_map
          .at(3)
          .iter()
          .map(|e| (e.key().to_vec(), e.version(), e.value()))
          .collect();
        let mut bwd3: Vec<_> = with_map
          .at(3)
          .iter()
          .rev()
          .map(|e| (e.key().to_vec(), e.version(), e.value()))
          .collect();
        bwd3.reverse();
        assert_eq!(fwd3, [(b"a1".to_vec(), 3, 30)]);
        assert_eq!(bwd3, [(b"a1".to_vec(), 3, 30)]);
        with_map.check().unwrap();
      }

      #[test]
      fn versioned_prefix_by_queries_against_model() {
        // Middle key `ab4a` has height 5 while first keys `ab0a` and `ab8a` have height 1, so
        // `Stand::At(5)` in `first` stops on `ab4a` and misses earlier matching keys.
        const BASE: &[(&str, usize, u64)] = &[
          ("aa0a", 2, 1),
          ("ab0a", 1, 10),
          ("ab1a", 1, 11),
          ("ab2a", 2, 12),
          ("ab3a", 1, 13),
          ("ab4a", 5, 14),
          ("ab5a", 1, 15),
          ("ab6a", 2, 16),
          ("ab7a", 1, 17),
          ("ab8a", 1, 18),
          ("ac0a", 2, 20),
          ("ba0a", 2, 30),
        ];
        const WITH_EXTRA: &[(&str, usize, u64)] = &[("ab0b", 1, 110), ("ab4b", 1, 114)];

        macro_rules! check_versioned_order {
          ($target:expr, $descending:expr, $coarser:expr) => {{
            let map = $target;
            let mut rows: Vec<(&'static str, u64, Option<u64>)> = Vec::new();
            for &(k, h, v) in BASE {
              map.insert_at_height(5, h, k, v, ()).unwrap();
              rows.push((k, 5, Some(v)));
            }
            if $coarser {
              for &(k, h, v) in WITH_EXTRA {
                map.insert_at_height(5, h, k, v, ()).unwrap();
                rows.push((k, 5, Some(v)));
              }
            }

            let first_ab = if $descending { "ab8a" } else { "ab0a" };
            let second_ab = if $descending { "ab7a" } else { "ab1a" };
            // First matching key of `ab`: removed at version 7, revived with a newer version at 10.
            map.remove(7, first_ab).unwrap();
            rows.push((first_ab, 7, None));
            map.insert_at_height(10, 1, first_ab, 999, ()).unwrap();
            rows.push((first_ab, 10, Some(999)));

            // Sole matching key of `ac`: removed at version 7.
            map.remove(7, "ac0a").unwrap();
            rows.push(("ac0a", 7, None));

            // Prefix `ad`: first key in map order only exists at version 10 (too new for reader at
            // 5), while the second key exists at version 5.
            let (first_ad, second_ad) = if $descending {
              ("ad1a", "ad0a")
            } else {
              ("ad0a", "ad1a")
            };
            map.insert_at_height(10, 1, first_ad, 400, ()).unwrap();
            rows.push((first_ad, 10, Some(400)));
            map.insert_at_height(5, 3, second_ad, 401, ()).unwrap();
            rows.push((second_ad, 5, Some(401)));

            let pairs: &[(&str, &str)] = if $descending {
              &[
                ("ba", "ab"),
                ("ad", "ab"),
                ("ab", "ab"),
                ("ac", "ab"),
                ("az", "ab"),
                ("ab", "ac"),
              ]
            } else {
              &[
                ("aa", "ab"),
                ("ab", "ab"),
                ("ab", "ad"),
                ("ab", "az"),
                ("ac", "ab"),
                ("az", "az"),
              ]
            };

            for ver in [1u64, 5, 7, 10] {
              let view = map.at(ver);
              let visible = visible_prefix_model(&rows, $descending, $coarser, ver);

              for p in ["aa", "ab", "ac", "ad", "az", "ba"] {
                let q = Prefix(p);
                let want_all = filter_prefix_range(
                  &visible,
                  Bound::Included(q),
                  Bound::Included(q),
                  $descending,
                );
                assert_eq!(view.contains_by(q), !want_all.is_empty());
                assert_eq!(
                  view.get_by(q).map(|e| (e.key(), e.version(), e.value())),
                  want_all.first().copied()
                );

                for b in [Bound::Unbounded, Bound::Included(q), Bound::Excluded(q)] {
                  let want_lo = filter_prefix_range(&visible, b, Bound::Unbounded, $descending);
                  assert_eq!(
                    view
                      .lower_bound_by(b)
                      .map(|e| (e.key(), e.version(), e.value())),
                    want_lo.first().copied()
                  );
                  let want_hi = filter_prefix_range(&visible, Bound::Unbounded, b, $descending);
                  assert_eq!(
                    view
                      .upper_bound_by(b)
                      .map(|e| (e.key(), e.version(), e.value())),
                    want_hi.last().copied()
                  );
                }
              }

              for &(p1, p2) in pairs {
                let starts = [
                  Bound::Unbounded,
                  Bound::Included(Prefix(p1)),
                  Bound::Excluded(Prefix(p1)),
                ];
                let ends = [
                  Bound::Unbounded,
                  Bound::Included(Prefix(p2)),
                  Bound::Excluded(Prefix(p2)),
                ];
                for s in starts {
                  for e in ends {
                    let want = filter_prefix_range(&visible, s, e, $descending);
                    let fwd: Vec<_> = view
                      .range_by((s, e))
                      .map(|ent| (ent.key(), ent.version(), ent.value()))
                      .collect();
                    let bwd: Vec<_> = view
                      .range_by((s, e))
                      .rev()
                      .map(|ent| (ent.key(), ent.version(), ent.value()))
                      .collect();
                    check_bounds(&fwd, bwd, &want);
                  }
                }
              }
            }

            // Spot-check key edge cases explicitly.
            assert_eq!(map.at(5).get_by(Prefix("ab")).unwrap().key(), first_ab);
            assert_eq!(map.at(5).get_by(Prefix("ab")).unwrap().version(), 5);
            assert_eq!(map.at(5).range_by(Prefix("ab")..=Prefix("ab")).count(), 9);
            assert_eq!(map.at(5).get_by(Prefix("ad")).unwrap().key(), second_ad);
            assert_eq!(map.at(7).get_by(Prefix("ab")).unwrap().key(), second_ab);
            assert!(map.at(7).get_by(Prefix("ac")).is_none());
            assert_eq!(map.at(10).get_by(Prefix("ab")).unwrap().version(), 10);
            assert_eq!(map.at(10).get_by(Prefix("ad")).unwrap().key(), first_ad);
            map.check().unwrap();
          }};
        }

        check_versioned_order!(Map::<str, u64>::new(ARENA_SIZE).unwrap(), false, false);
        check_versioned_order!(
          Map::<str, u64, Descend>::with_comparator(ARENA_SIZE, Descend).unwrap(),
          true,
          false
        );
        check_versioned_order!(
          Map::<str, u64, With<Ascend, FirstThree>>::with_comparator(
            ARENA_SIZE,
            With(Ascend, FirstThree),
          )
          .unwrap(),
          false,
          true
        );
        check_versioned_order!(
          Map::<str, u64, By<Natural>>::with_comparator(ARENA_SIZE, By(Natural)).unwrap(),
          false,
          false
        );
      }
    }
  };
}

model_unversioned!(sync_unversioned, crate::SkipMap);
model_unversioned!(unsync_unversioned, crate::unsync::SkipMap);
model_versioned!(sync_versioned, crate::versioned::SkipMap);
model_versioned!(unsync_versioned, crate::unsync::versioned::SkipMap);
