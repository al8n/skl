//! Differential model tests against `BTreeMap` for all four maps, `Ascend`, `Descend`, `By`,
//! `With`, trailers (`Ttl` and `Expires`), and `*_by` queries, forwards and backwards.

use core::ops::Bound;
use std::{collections::BTreeMap, vec, vec::Vec};

use keyway::{Ascend, Descend, Natural};

use crate::{By, With};

use super::{ByPersonId, FirstByte, LeU64, Person, PersonStore, Random, Ttl, ARENA_SIZE};

const OPS: usize = if cfg!(miri) { 60 } else { 300 };

fn check_bounds<T: PartialEq + core::fmt::Debug>(fwd: &[T], mut bwd: Vec<T>, model: &[T]) {
  bwd.reverse();
  assert_eq!(fwd, model);
  assert_eq!(bwd.as_slice(), model);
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
          let want: Vec<_> = model.range(a..=b).map(|(&k, &v)| (k, v)).collect();
          let fwd: Vec<_> = up.range(a..=b).map(|e| (e.key(), e.value())).collect();
          let bwd: Vec<_> = up
            .range(a..=b)
            .rev()
            .map(|e| (e.key(), e.value()))
            .collect();
          check_bounds(&fwd, bwd, &want);

          let want_rev: Vec<_> = model.range(a..=b).rev().map(|(&k, &v)| (k, v)).collect();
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
    }
  };
}

model_unversioned!(sync_unversioned, crate::SkipMap);
model_unversioned!(unsync_unversioned, crate::unsync::SkipMap);
model_versioned!(sync_versioned, crate::versioned::SkipMap);
model_versioned!(unsync_versioned, crate::unsync::versioned::SkipMap);
