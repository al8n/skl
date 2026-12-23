#![allow(dead_code, unused_imports)]

use core::{
  cmp::Ordering as CmpOrdering,
  convert::Infallible,
  marker::PhantomData,
  num::NonZeroU32,
  sync::atomic::{AtomicBool, AtomicUsize, Ordering},
};

use crate::{
  dynamic::{
    multiple_version::{
      sync::SkipMap as DynMvccSync, unsync::SkipMap as DynMvccUnsync, Map as DynMvccMap,
    },
    unique::{
      sync::SkipMap as DynUniqueSync, unsync::SkipMap as DynUniqueUnsync, Map as DynUniqueMap,
    },
    Builder as DynamicBuilder,
  },
  error::{ArenaError, Error},
  generic::{
    multiple_version::{
      sync::SkipMap as GenMvccSync, unsync::SkipMap as GenMvccUnsync, Map as GenMvccMap,
    },
    unique::{
      sync::SkipMap as GenUniqueSync, unsync::SkipMap as GenUniqueUnsync, Map as GenUniqueMap,
    },
    Ascend, Builder as GenericBuilder, Descend,
  },
  options::{CompressionPolicy, Freelist},
  traits::List as _,
  Arena as _, Height, KeyBuilder, KeySize, VacantBuffer, ValueBuilder,
};

#[cfg(any(not(miri), test_generic_sync_map, test_dynamic_sync_map))]
#[test]
fn writer_and_writer_owned_loop_local_shapes_and_empty_values() {
  use std::{format, string::String, vec::Vec};

  // 1. Generic Unique Sync: loop-local keys/values/builders, all 4 contiguous shapes,
  // Entry<'a> outliving writer drop, WriterOwned surviving map drop, and fail-fast batch.
  {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(64 * 1024)
      .with_freelist(Freelist::Optimistic)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();

    let mut w = map
      .writer_with_chunk_size(NonZeroU32::new(4096).unwrap())
      .unwrap();
    assert!(w.sub_bump_stats().is_some());
    assert!(!format!("{w:?}").is_empty());
    assert_eq!(w.map().len(), 0);

    // Shape 4: empty key + empty value via raw slices and 0-cap builders.
    assert!(w.insert(b"".as_slice(), b"".as_slice()).unwrap().is_none());
    assert_eq!(w.map().get(b"".as_slice()).unwrap().raw_value(), b"");

    // Shape 3: non-empty inline key + empty value.
    assert!(w
      .insert(b"empty_val".as_slice(), b"".as_slice())
      .unwrap()
      .is_none());
    assert_eq!(
      w.map().get(b"empty_val".as_slice()).unwrap().raw_value(),
      b""
    );

    // Shape 1: loop-local keys & values on a long-lived Writer<'a>.
    let mut kept_entries = Vec::new();
    for i in 0..8usize {
      let local_k = format!("k{i:03}");
      let local_v = format!("v{i:03}");
      assert!(w
        .insert(local_k.as_bytes(), local_v.as_bytes())
        .unwrap()
        .is_none());
      let local_v2 = format!("v{i:03}_updated");
      let prev = w
        .insert(local_k.as_bytes(), local_v2.as_bytes())
        .unwrap()
        .expect("upsert must return previous entry");
      kept_entries.push(prev);
    }

    // Shape 2: Key::Vacant via insert_with_builders (partial fill len < cap and len == 0).
    {
      let local_k = String::from("vacant_partial");
      let local_v = String::from("short");
      let kb = KeyBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(local_k.as_bytes()).unwrap();
        Ok::<_, Infallible>(local_k.len())
      });
      let vb = ValueBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(local_v.as_bytes()).unwrap();
        Ok::<_, Infallible>(local_v.len())
      });
      assert!(w.insert_with_builders(kb, vb).unwrap().is_none());
    }
    assert_eq!(
      map.get(b"vacant_partial".as_slice()).unwrap().raw_value(),
      b"short"
    );

    // Builder returning 0 bytes inside non-zero reservation.
    {
      let kb = KeyBuilder::new(16, |_buf: &mut VacantBuffer<'_>| Ok::<_, Infallible>(0));
      let vb = ValueBuilder::new(16, |_buf: &mut VacantBuffer<'_>| Ok::<_, Infallible>(0));
      let prev = w.insert_with_builders(kb, vb).unwrap();
      assert!(prev.is_some());
    }

    // Value builder on existing & new key + remove + get_or_remove + reset_finger.
    let vb = ValueBuilder::new(16, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"built").unwrap();
      Ok::<_, Infallible>(5)
    });
    assert!(w
      .insert_with_value_builder(b"vb_key".as_slice(), vb)
      .unwrap()
      .is_none());
    assert_eq!(map.get(b"vb_key".as_slice()).unwrap().raw_value(), b"built");

    assert!(w.remove(b"vb_key".as_slice()).unwrap().is_none());
    assert!(map.get(b"vb_key".as_slice()).is_none());
    assert!(map.contains_key_with_tombstone(b"vb_key".as_slice()));

    let kb_rm = KeyBuilder::new(12, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"rm_absent").unwrap();
      Ok::<_, Infallible>(9)
    });
    assert!(w
      .get_or_remove_with_builder::<Infallible>(kb_rm)
      .unwrap()
      .is_none());
    assert!(map.contains_key_with_tombstone(b"rm_absent".as_slice()));

    w.reset_finger();
    let batch = [
      (b"batch_1".as_slice(), b"bv1".as_slice()),
      (b"batch_2".as_slice(), b"bv2".as_slice()),
    ];
    assert_eq!(w.insert_batch(batch).unwrap(), 2);
    let _flushed = w.flush();
    // Drop `w` while `kept_entries` (`Entry<'a>`) remain live and readable.
    drop(w);
    for (i, ent) in kept_entries.iter().enumerate() {
      assert_eq!(ent.raw_value(), format!("v{i:03}").as_bytes());
    }
    drop(kept_entries);

    // WriterOwned survives dropping the original SkipMap handle.
    let mut owned = map
      .writer_owned_with_chunk_size(NonZeroU32::new(2048).unwrap())
      .unwrap();
    assert!(owned.sub_bump_stats().is_some());
    assert!(!format!("{owned:?}").is_empty());
    drop(map);
    {
      let k = String::from("owned_k");
      let v = String::from("owned_v");
      assert!(owned.insert(k.as_bytes(), v.as_bytes()).unwrap().is_none());
      let prev = owned
        .insert(k.as_bytes(), b"owned_v2".as_slice())
        .unwrap()
        .unwrap();
      assert_eq!(prev.raw_value(), b"owned_v");
    }
    assert_eq!(
      owned.map().get(b"owned_k".as_slice()).unwrap().raw_value(),
      b"owned_v2"
    );
    owned.flush();
    owned.map().as_ref().debug_assert_tower_invariants(true);
  }

  // 2. Generic Unique Unsync with custom comparator Descend (generalized `C`).
  {
    let map = GenericBuilder::with(Descend::new())
      .with_capacity(16 * 1024)
      .alloc::<GenUniqueUnsync<[u8], [u8], Descend>>()
      .unwrap();
    let mut w = map.writer().unwrap();
    assert!(w.sub_bump_stats().is_none());
    assert_eq!(w.flush(), 0);
    w.insert(b"a".as_slice(), b"1".as_slice()).unwrap();
    w.insert(b"c".as_slice(), b"3".as_slice()).unwrap();
    w.insert(b"b".as_slice(), b"2".as_slice()).unwrap();
    drop(w);

    let mut owned = map.writer_owned().unwrap();
    assert!(owned.sub_bump_stats().is_none());
    assert_eq!(owned.flush(), 0);
    owned.insert(b"d".as_slice(), b"4".as_slice()).unwrap();
    drop(map);

    let keys: Vec<Vec<u8>> = owned.map().iter().map(|e| e.raw_key().to_vec()).collect();
    assert_eq!(
      keys,
      [b"d".to_vec(), b"c".to_vec(), b"b".to_vec(), b"a".to_vec()]
    );
    owned.map().as_ref().debug_assert_tower_invariants(true);
  }

  // 3. Generic MVCC Sync & Unsync: compare_remove, insert_versioned_batch, Fast compression reuse.
  {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(32 * 1024)
      .with_compression_policy(CompressionPolicy::Fast)
      .alloc::<GenMvccSync<[u8], [u8]>>()
      .unwrap();
    let mut w = map.writer().unwrap();
    assert_eq!(
      w.insert_versioned_batch([
        (1, b"mv".as_slice(), b"v1".as_slice()),
        (2, b"mv".as_slice(), b"v2".as_slice()),
        (3, b"mv".as_slice(), b"v3".as_slice()),
      ])
      .unwrap(),
      3
    );
    assert!(w
      .compare_remove(2, b"mv".as_slice(), Ordering::AcqRel, Ordering::Relaxed)
      .unwrap()
      .is_none());
    assert!(map.get(2, b"mv".as_slice()).is_none());
    assert_eq!(map.get(3, b"mv".as_slice()).unwrap().raw_value(), b"v3");
    assert_eq!(map.get(1, b"mv".as_slice()).unwrap().raw_value(), b"v1");
    w.flush();
    map.as_ref().debug_assert_tower_invariants(false);

    let umap = GenericBuilder::<Ascend>::new()
      .with_capacity(16 * 1024)
      .alloc::<GenMvccUnsync<[u8], [u8]>>()
      .unwrap();
    let mut uw = umap.writer_owned().unwrap();
    assert_eq!(
      uw.insert_batch(10, [(b"x".as_slice(), b"1".as_slice())])
        .unwrap(),
      1
    );
    assert_eq!(uw.map().get(10, b"x".as_slice()).unwrap().raw_value(), b"1");
  }

  // 4. Dynamic Unique & MVCC Sync/Unsync + non-transactional fail-fast batch rollback.
  {
    let map = DynamicBuilder::new()
      .with_capacity(1024)
      .with_freelist(Freelist::Optimistic)
      .alloc::<DynUniqueSync>()
      .unwrap();
    let initial = map.offset_stats().allocated();
    let mut w = map
      .writer_with_chunk_size(NonZeroU32::new(256).unwrap())
      .unwrap();
    let big_val = [b'x'; 200];
    let entries = [
      (b"k0".as_slice(), big_val.as_slice()),
      (b"k1".as_slice(), big_val.as_slice()),
      (b"k2".as_slice(), big_val.as_slice()),
      (b"k3".as_slice(), big_val.as_slice()),
      (b"k4".as_slice(), big_val.as_slice()),
      (b"k5".as_slice(), big_val.as_slice()),
    ];
    let err = w.insert_batch(entries).unwrap_err();
    assert!(matches!(
      err,
      Error::Arena(ArenaError::InsufficientSpace { .. })
    ));
    w.flush();
    // Prefix published before OOM remains visible; failing allocation leaked 0 bytes.
    assert!(map.len() >= 1);
    assert!(map.get(b"k0").is_some());
    let stats = map.offset_stats();
    let live = map.as_ref().debug_live_bytes();
    assert_eq!(
      stats.allocated() - initial,
      live + stats.freelist_bytes() + stats.discarded()
    );
    map.as_ref().debug_assert_tower_invariants(true);

    // Dynamic Unsync + MVCC Sync/Unsync smoke coverage.
    let du = DynamicBuilder::new()
      .with_capacity(16 * 1024)
      .alloc::<DynUniqueUnsync>()
      .unwrap();
    let mut duw = du.writer_owned().unwrap();
    assert_eq!(duw.insert_batch([(b"a", b"1"), (b"b", b"2")]).unwrap(), 2);
    assert_eq!(duw.map().get(b"b").unwrap().value(), b"2");

    let dms = DynamicBuilder::new()
      .with_capacity(16 * 1024)
      .alloc::<DynMvccSync>()
      .unwrap();
    let mut dmsw = dms.writer().unwrap();
    assert_eq!(
      dmsw
        .insert_versioned_batch([(1, b"k", b"v1"), (2, b"k", b"v2")])
        .unwrap(),
      2
    );
    assert!(dmsw
      .compare_remove(2, b"k", Ordering::AcqRel, Ordering::Relaxed)
      .unwrap()
      .is_none());
    dmsw.flush();
    assert_eq!(dms.get(1, b"k").unwrap().value(), b"v1");
    assert!(dms.get(2, b"k").is_none());

    let dmu = DynamicBuilder::new()
      .with_capacity(16 * 1024)
      .alloc::<DynMvccUnsync>()
      .unwrap();
    let mut dmuw = dmu.writer_owned().unwrap();
    assert_eq!(dmuw.insert_batch(5, [(b"z", b"9")]).unwrap(), 1);
    assert_eq!(dmuw.map().get(5, b"z").unwrap().value(), b"9");
  }
}

#[cfg(any(not(miri), test_generic_sync_map, test_dynamic_sync_map))]
#[test]
fn exact_byte_conservation_single_thread_and_builders() {
  use std::vec;

  for freelist in [Freelist::None, Freelist::Optimistic, Freelist::Pessimistic] {
    for pad in [0usize, 3, 7] {
      // Generic map conservation across pad offsets, builders, errors, and in-place updates.
      {
        let map = GenericBuilder::<Ascend>::new()
          .with_capacity(32 * 1024)
          .with_freelist(freelist)
          .alloc::<GenUniqueSync<[u8], [u8]>>()
          .unwrap();
        let initial = map.offset_stats().allocated();

        let assert_conserved = |m: &GenUniqueSync<[u8], [u8]>| {
          let stats = m.offset_stats();
          let live = m.as_ref().debug_live_bytes();
          assert_eq!(
            stats.allocated() - initial,
            live + stats.freelist_bytes() + stats.discarded(),
            "byte conservation drift (generic, freelist={freelist:?}, pad={pad})"
          );
        };

        // Prime alignment offset so the following allocation exercises `pad` bytes of front padding.
        let prime_len = (8 - pad) % 8;
        let prime_k = vec![b'p'; if prime_len == 0 { 8 } else { prime_len }];
        map
          .insert_at_height(Height::MIN, prime_k.as_slice(), b"".as_slice())
          .unwrap();
        assert_conserved(&map);

        // KeyBuilder error rollback (fetch_vacant_key).
        let err_kb = KeyBuilder::new(32, |_buf: &mut VacantBuffer<'_>| Err::<usize, u8>(1));
        let ok_vb = ValueBuilder::new(16, |buf: &mut VacantBuffer<'_>| {
          buf.put_slice(b"val").unwrap();
          Ok::<usize, u8>(3)
        });
        assert!(map.insert_with_builders(err_kb, ok_vb).is_err());
        assert_conserved(&map);

        // ValueBuilder error rollback with inline key and with vacant key.
        let err_vb = ValueBuilder::new(32, |_buf: &mut VacantBuffer<'_>| Err::<usize, u8>(2));
        assert!(map
          .insert_with_value_builder(b"inline_fail".as_slice(), err_vb)
          .is_err());
        assert_conserved(&map);

        let ok_kb = KeyBuilder::new(29, |buf: &mut VacantBuffer<'_>| {
          buf.put_slice(b"vacant_fail").unwrap();
          Ok::<usize, u8>(11)
        });
        let err_vb2 = ValueBuilder::new(32, |_buf: &mut VacantBuffer<'_>| Err::<usize, u8>(3));
        assert!(map.insert_with_builders(ok_kb, err_vb2).is_err());
        assert_conserved(&map);

        // In-place allocate_and_update_value: non-empty -> partial builder -> 0-len -> empty slice -> remove.
        let mut w = map
          .writer_with_chunk_size(NonZeroU32::new(512).unwrap())
          .unwrap();
        w.insert_at_height(Height::MIN, b"upd".as_slice(), b"initial_val".as_slice())
          .unwrap();
        w.flush();
        assert_conserved(&map);

        let vb_9 = ValueBuilder::new(29, |buf: &mut VacantBuffer<'_>| {
          buf.put_slice(b"ninebytes").unwrap();
          Ok::<usize, Infallible>(9)
        });
        w.insert_with_value_builder(b"upd".as_slice(), vb_9)
          .unwrap();
        w.flush();
        assert_conserved(&map);

        let vb_0 = ValueBuilder::new(24, |_buf: &mut VacantBuffer<'_>| Ok::<usize, Infallible>(0));
        w.insert_with_value_builder(b"upd".as_slice(), vb_0)
          .unwrap();
        w.flush();
        assert_conserved(&map);

        w.insert(b"upd".as_slice(), b"123456789".as_slice())
          .unwrap();
        w.insert(b"upd".as_slice(), b"".as_slice()).unwrap();
        w.remove(b"upd".as_slice()).unwrap();
        // Removing an already-removed tombstone must not double-count discarded bytes.
        w.remove(b"upd".as_slice()).unwrap();
        w.flush();
        assert_conserved(&map);
      }

      // Dynamic map conservation mirroring the same paths.
      {
        let map = DynamicBuilder::new()
          .with_capacity(32 * 1024)
          .with_freelist(freelist)
          .alloc::<DynUniqueSync>()
          .unwrap();
        let initial = map.offset_stats().allocated();

        let prime_len = (8 - pad) % 8;
        let prime_k = vec![b'd'; if prime_len == 0 { 8 } else { prime_len }];
        map.insert_at_height(Height::MIN, &prime_k, b"").unwrap();

        let mut w = map
          .writer_with_chunk_size(NonZeroU32::new(512).unwrap())
          .unwrap();
        w.insert(b"dyn_k", b"first").unwrap();
        let vb_partial = ValueBuilder::new(27, |buf: &mut VacantBuffer<'_>| {
          buf.put_slice(b"ninebytes").unwrap();
          Ok::<usize, Infallible>(9)
        });
        w.insert_with_value_builder(b"dyn_k", vb_partial).unwrap();
        w.insert(b"dyn_k", b"").unwrap();
        w.remove(b"dyn_k").unwrap();
        w.flush();

        let stats = map.offset_stats();
        let live = map.as_ref().debug_live_bytes();
        assert_eq!(
          stats.allocated() - initial,
          live + stats.freelist_bytes() + stats.discarded(),
          "byte conservation drift (dynamic, freelist={freelist:?}, pad={pad})"
        );
      }
    }
  }
}

#[cfg(all(
  feature = "std",
  any(
    not(miri),
    test_generic_sync_map_concurrent_with_optimistic_freelist,
    test_dynamic_sync_map_concurrent_with_optimistic_freelist,
  )
))]
#[test]
fn exact_byte_conservation_concurrent_cas_retry_paths() {
  use std::{sync::Barrier, thread, vec, vec::Vec};

  #[cfg(miri)]
  const ROUNDS: usize = 6;
  #[cfg(not(miri))]
  const ROUNDS: usize = 48;

  for freelist in [Freelist::None, Freelist::Optimistic, Freelist::Pessimistic] {
    // (a) & (b): Concurrent CAS-retry conflicts on unique keys forcing both `fr.found && !upsert`
    // and `fr.found && upsert` with `actual_val_len in {0, 7, 64}`.
    {
      let mut map = GenericBuilder::<Ascend>::new()
        .with_capacity(256 * 1024)
        .with_freelist(freelist)
        .alloc::<GenUniqueSync<[u8], [u8]>>()
        .unwrap();
      map.as_mut().set_yield_now(true);
      let initial = map.offset_stats().allocated();

      for r in 0..ROUNDS {
        let key_bytes = std::format!("race_{r:04}").into_bytes();
        let val_len = match r % 3 {
          0 => 0usize,
          1 => 7,
          _ => 64,
        };
        let upsert = (r % 2) == 0;
        let barrier = Barrier::new(2);

        thread::scope(|s| {
          for t in 0..2u8 {
            let m = map.clone();
            let b = &barrier;
            let kb = &key_bytes;
            let val = vec![b'a' + t; val_len];
            s.spawn(move || {
              let mut w = m
                .writer_with_chunk_size(NonZeroU32::new(512).unwrap())
                .unwrap();
              b.wait();
              if upsert {
                let _ = w.insert_at_height(Height::MIN, kb.as_slice(), val.as_slice());
              } else {
                let _ = w.get_or_insert_at_height(Height::MIN, kb.as_slice(), val.as_slice());
              }
              w.flush();
            });
          }
        });
      }

      let stats = map.offset_stats();
      let live = map.as_ref().debug_live_bytes();
      assert_eq!(
        stats.allocated() - initial,
        live + stats.freelist_bytes() + stats.discarded(),
        "concurrent unique CAS retry conservation drift (freelist={freelist:?})"
      );
      map.as_ref().debug_assert_tower_invariants(true);
    }

    // (c): Concurrent MVCC CompressionPolicy::Fast level-0 retry key discovery across
    // Shape 1 (`val_cap == 0` & `> 0`), Shape 2 (`Key::Vacant`), and Shape 3 (`TombstoneWithKey`).
    {
      let mut map = GenericBuilder::<Ascend>::new()
        .with_capacity(256 * 1024)
        .with_freelist(freelist)
        .with_compression_policy(CompressionPolicy::Fast)
        .alloc::<GenMvccSync<[u8], [u8]>>()
        .unwrap();
      map.as_mut().set_yield_now(true);
      let initial = map.offset_stats().allocated();

      for r in 0..ROUNDS {
        let key_bytes = std::format!("mvcc_fast_reuse_key_{r:04}").into_bytes();
        let barrier = Barrier::new(4);

        thread::scope(|s| {
          // Thread 0: Shape 1 non-empty value (v = 10)
          {
            let m = map.clone();
            let b = &barrier;
            let kb = &key_bytes;
            s.spawn(move || {
              b.wait();
              m.insert_at_height(10, Height::MIN, kb.as_slice(), b"payload_v10".as_slice())
                .unwrap();
            });
          }
          // Thread 1: Shape 1/3 empty value (v = 9)
          {
            let m = map.clone();
            let b = &barrier;
            let kb = &key_bytes;
            s.spawn(move || {
              b.wait();
              m.insert_at_height(9, Height::MIN, kb.as_slice(), b"".as_slice())
                .unwrap();
            });
          }
          // Thread 2: Shape 2 vacant key builder (v = 8)
          {
            let m = map.clone();
            let b = &barrier;
            let kb = &key_bytes;
            s.spawn(move || {
              b.wait();
              let key_b = KeyBuilder::new(kb.len() + 8, |buf: &mut VacantBuffer<'_>| {
                buf.put_slice(kb).unwrap();
                Ok::<_, Infallible>(kb.len())
              });
              let val_b = ValueBuilder::new(16, |buf: &mut VacantBuffer<'_>| {
                buf.put_slice(b"vacant_v8").unwrap();
                Ok::<_, Infallible>(9)
              });
              m.insert_at_height_with_builders(8, Height::MIN, key_b, val_b)
                .unwrap();
            });
          }
          // Thread 3: Shape 3 tombstone with inline key (v = 7)
          {
            let m = map.clone();
            let b = &barrier;
            let kb = &key_bytes;
            s.spawn(move || {
              b.wait();
              m.get_or_remove_at_height(7, Height::MIN, kb.as_slice())
                .unwrap();
            });
          }
        });

        assert_eq!(
          map.get(10, key_bytes.as_slice()).unwrap().raw_value(),
          b"payload_v10"
        );
        assert_eq!(map.get(9, key_bytes.as_slice()).unwrap().raw_value(), b"");
        assert_eq!(
          map.get(8, key_bytes.as_slice()).unwrap().raw_value(),
          b"vacant_v8"
        );
        assert!(map.get(7, key_bytes.as_slice()).is_none());
        assert!(map.contains_key_with_tombstone(7, key_bytes.as_slice()));
      }

      let stats = map.offset_stats();
      let live = map.as_ref().debug_live_bytes();
      assert_eq!(
        stats.allocated() - initial,
        live + stats.freelist_bytes() + stats.discarded(),
        "concurrent MVCC Fast retry conservation drift (freelist={freelist:?})"
      );
      map.as_ref().debug_assert_tower_invariants(false);
    }
  }

  // Reused `Key::Pointer` stability across many retries on the same key.
  {
    #[cfg(miri)]
    const RETRIES: u64 = 16;
    #[cfg(not(miri))]
    const RETRIES: u64 = 2_000;

    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(512 * 1024)
      .with_freelist(Freelist::Optimistic)
      .with_compression_policy(CompressionPolicy::Fast)
      .alloc::<GenMvccSync<[u8], [u8]>>()
      .unwrap();
    let shared_key = b"shared_mvcc_pointer_stability_key_0123456789";
    map
      .insert_at_height(1, Height::MIN, shared_key.as_slice(), b"seed".as_slice())
      .unwrap();
    let seed_off = map.as_ref().debug_key_offset(1, shared_key).unwrap();
    let mut versions: Vec<u64> = Vec::new();
    for v in 2..=RETRIES + 1 {
      map
        .insert_at_height(v, Height::MIN, shared_key.as_slice(), b"v".as_slice())
        .unwrap();
      versions.push(v);
    }
    for v in versions {
      assert_eq!(map.as_ref().debug_key_offset(v, shared_key), Some(seed_off));
      assert_eq!(
        map.get(v, shared_key.as_slice()).unwrap().raw_key(),
        shared_key.as_slice()
      );
    }
  }
}

#[cfg(any(
  not(miri),
  test_generic_sync_map_concurrent_with_optimistic_freelist,
  test_dynamic_sync_map_concurrent_with_optimistic_freelist,
))]
#[test]
fn freelist_224_bin_bounded_churn_without_oom() {
  use rarena_allocator::offset::FormatVersion;

  #[cfg(miri)]
  const CYCLES: usize = 64;
  #[cfg(not(miri))]
  const CYCLES: usize = 50_000;

  for freelist in [Freelist::Optimistic, Freelist::Pessimistic] {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(16 * 1024)
      .with_freelist(freelist)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();
    assert_eq!(map.offset_stats().format_version(), FormatVersion::V1);

    let key32 = [b'f'; 32];
    map
      .insert_at_height(Height::MIN, key32.as_slice(), b"seed_val".as_slice())
      .unwrap();

    let mut w = map
      .writer_with_chunk_size(NonZeroU32::new(256).unwrap())
      .unwrap();
    for i in 0..CYCLES {
      // 32-byte vacant key exceeds the v1 minimum freelist segment size and recycles in O(1).
      let kb = KeyBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(&key32).unwrap();
        Ok::<_, Infallible>(32)
      });
      let vb = ValueBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
        buf.put_slice(b"unused").unwrap();
        Ok::<_, Infallible>(6)
      });
      let existing = map
        .get_or_insert_with_builders(kb, vb)
        .expect("freelist recycling must avoid InsufficientSpace");
      assert!(existing.is_some());

      if i % 64 == 0 {
        // Trigger Writer chunk allocation & flush into the v1 freelist.
        let _ = w.flush();
      }
    }
    w.flush();
    assert_eq!(map.offset_stats().format_version(), FormatVersion::V1);
    assert_eq!(map.get(key32.as_slice()).unwrap().raw_value(), b"seed_val");
  }
}

#[cfg(any(not(miri), test_generic_sync_map, test_dynamic_sync_map))]
#[test]
fn rejects_remove_sentinel_and_u32_overflow_sizes() {
  // Generic: vlen == u32::MAX (REMOVE sentinel) and Node::size + klen + vlen > u32::MAX.
  {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(4096)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();

    let vb_remove = ValueBuilder::new(
      u32::MAX as usize,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("validation must reject REMOVE sentinel size before calling builder")
      },
    );
    let err = map
      .insert_with_value_builder::<Infallible>(b"k".as_slice(), vb_remove)
      .unwrap_err()
      .unwrap_right();
    assert!(matches!(
      err,
      Error::ValueTooLarge { .. } | Error::EntryTooLarge { .. }
    ));

    let vb_overflow = ValueBuilder::new(
      (u32::MAX - 8) as usize,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("validation must reject u32 entry overflow")
      },
    );
    let err2 = map
      .insert_at_height_with_value_builder::<Infallible>(
        Height::MIN,
        b"0123456789abcdef".as_slice(),
        vb_overflow,
      )
      .unwrap_err()
      .unwrap_right();
    assert!(matches!(
      err2,
      Error::ValueTooLarge { .. } | Error::EntryTooLarge { .. }
    ));

    let kb_max = KeyBuilder::new(
      usize::from(KeySize::MAX),
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("validation must reject combined u32 overflow")
      },
    );
    let vb_large = ValueBuilder::new(
      (u32::MAX as usize) - usize::from(KeySize::MAX) + 1,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("validation must reject combined u32 overflow")
      },
    );
    let err3 = map
      .insert_with_builders::<Infallible, Infallible>(kb_max, vb_large)
      .unwrap_err()
      .unwrap_right();
    assert!(matches!(
      err3,
      Error::ValueTooLarge { .. } | Error::EntryTooLarge { .. }
    ));
  }

  // Dynamic: identical rejection without rewriting vlen == REMOVE to 0.
  {
    let map = DynamicBuilder::new()
      .with_capacity(4096)
      .alloc::<DynUniqueSync>()
      .unwrap();

    let vb_remove = ValueBuilder::new(
      u32::MAX as usize,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("dynamic validation must reject REMOVE sentinel size")
      },
    );
    let err = map
      .insert_with_value_builder::<Infallible>(b"k", vb_remove)
      .unwrap_err()
      .unwrap_right();
    assert!(matches!(
      err,
      Error::ValueTooLarge { .. } | Error::EntryTooLarge { .. }
    ));

    let map_capped = DynamicBuilder::new()
      .with_capacity(4096)
      .with_max_value_size(128)
      .alloc::<DynUniqueSync>()
      .unwrap();
    let vb_remove_capped = ValueBuilder::new(
      u32::MAX as usize,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        unreachable!("capped dynamic validation must reject REMOVE sentinel size")
      },
    );
    let err_cap = map_capped
      .insert_with_value_builder::<Infallible>(b"k", vb_remove_capped)
      .unwrap_err()
      .unwrap_right();
    assert!(matches!(err_cap, Error::ValueTooLarge { .. }));
  }
}

#[cfg(any(not(miri), test_generic_sync_map))]
#[test]
fn validates_as_encoded_length_instead_of_encoded_len() {
  use among::Among;
  use dbutils::{
    equivalentor::{Comparator, Equivalentor, TypeRefComparator, TypeRefEquivalentor},
    types::Type,
  };
  use either::Either;
  use std::{vec, vec::Vec};

  /// A safe `Type` whose `encoded_len` under-reports the bytes exposed by `as_encoded`.
  #[derive(Debug)]
  struct ShortLen(Vec<u8>);

  impl Type for ShortLen {
    type Ref<'a> = &'a [u8];
    type Error = Infallible;

    fn encoded_len(&self) -> usize {
      1
    }

    fn encode_to_buffer(&self, buf: &mut VacantBuffer<'_>) -> Result<usize, Self::Error> {
      let n = self.0.len().min(1);
      buf
        .put_slice(&self.0[..n])
        .expect("buffer holds encoded_len bytes");
      Ok(n)
    }

    fn as_encoded(&self) -> Option<&[u8]> {
      Some(&self.0)
    }
  }

  #[derive(Debug, Clone, Copy, Default)]
  struct ShortLenCmp;

  impl Equivalentor<ShortLen> for ShortLenCmp {
    fn equivalent(&self, a: &ShortLen, b: &ShortLen) -> bool {
      a.0 == b.0
    }
  }

  impl Comparator<ShortLen> for ShortLenCmp {
    fn compare(&self, a: &ShortLen, b: &ShortLen) -> CmpOrdering {
      a.0.cmp(&b.0)
    }
  }

  impl<'a> TypeRefEquivalentor<'a, ShortLen> for ShortLenCmp {
    fn equivalent_ref(&self, a: &ShortLen, b: &<ShortLen as Type>::Ref<'a>) -> bool {
      a.0.as_slice() == *b
    }

    fn equivalent_refs(
      &self,
      a: &<ShortLen as Type>::Ref<'a>,
      b: &<ShortLen as Type>::Ref<'a>,
    ) -> bool {
      a == b
    }
  }

  impl<'a> TypeRefComparator<'a, ShortLen> for ShortLenCmp {
    fn compare_ref(&self, a: &ShortLen, b: &<ShortLen as Type>::Ref<'a>) -> CmpOrdering {
      a.0.as_slice().cmp(*b)
    }

    fn compare_refs(
      &self,
      a: &<ShortLen as Type>::Ref<'a>,
      b: &<ShortLen as Type>::Ref<'a>,
    ) -> CmpOrdering {
      a.cmp(b)
    }
  }

  let long = ShortLen(vec![b'k'; 64]);

  // Key side: the 64 stored bytes must be checked against `max_key_size`, not the reported 1.
  {
    let map = GenericBuilder::with(ShortLenCmp)
      .with_capacity(16 * 1024)
      .with_max_key_size(KeySize::from(8u8))
      .alloc::<GenUniqueSync<ShortLen, [u8], ShortLenCmp>>()
      .unwrap();

    assert!(matches!(
      map.insert(&long, b"v".as_slice()),
      Err(Among::Right(Error::KeyTooLarge { .. }))
    ));
    assert!(matches!(
      map.get_or_insert_with_value_builder::<Infallible>(
        &long,
        ValueBuilder::new(1, |buf: &mut VacantBuffer<'_>| {
          buf.put_slice(b"v").unwrap();
          Ok(1)
        }),
      ),
      Err(Among::Right(Error::KeyTooLarge { .. }))
    ));
    assert!(matches!(
      map.remove(&long),
      Err(Either::Right(Error::KeyTooLarge { .. }))
    ));
    assert!(matches!(
      map.get_or_remove(&long),
      Err(Either::Right(Error::KeyTooLarge { .. }))
    ));

    let mut w = map.writer().unwrap();
    assert!(matches!(
      w.insert(&long, b"v".as_slice()),
      Err(Among::Right(Error::KeyTooLarge { .. }))
    ));
    assert!(matches!(
      w.remove(&long),
      Err(Either::Right(Error::KeyTooLarge { .. }))
    ));
    drop(w);
    assert_eq!(map.len(), 0);
  }

  // Value side: the 64 stored bytes must be checked against `max_value_size`.
  {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(16 * 1024)
      .with_max_value_size(8)
      .alloc::<GenUniqueSync<[u8], ShortLen>>()
      .unwrap();

    assert!(matches!(
      map.insert(b"k".as_slice(), &long),
      Err(Among::Right(Error::ValueTooLarge { .. }))
    ));
    assert!(matches!(
      map.get_or_insert(b"k".as_slice(), &long),
      Err(Among::Right(Error::ValueTooLarge { .. }))
    ));

    let mut w = map.writer().unwrap();
    assert!(matches!(
      w.insert(b"k".as_slice(), &long),
      Err(Among::Right(Error::ValueTooLarge { .. }))
    ));
    drop(w);
    assert_eq!(map.len(), 0);
  }
}

#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
#[cfg_attr(miri, ignore)]
#[test]
fn rejects_legacy_v0_bare_v1_and_corrupt_mmaps() {
  use std::{
    fs::OpenOptions,
    io::{ErrorKind, Seek, SeekFrom, Write},
  };

  use rarena_allocator::offset::{
    sync::Arena as OffsetSyncArena, Allocator as _, FormatVersion, Freelist as OffsetFreelist,
    Options as OffsetOptions,
  };

  use crate::options::RecoveryMode;

  let dir = ::tempfile::tempdir().unwrap();

  // (a) FormatVersion::V0, magic=0 and (b) FormatVersion::V0, magic=1 and (c) FormatVersion::V1, magic=0.
  for (label, fv, magic) in [
    ("v0_m0", FormatVersion::V0, 0u16),
    ("v0_m1", FormatVersion::V0, 1u16),
    ("v1_m0", FormatVersion::V1, 0u16),
  ] {
    let path = dir.path().join(std::format!("reject_{label}.skl"));
    {
      let arena = unsafe {
        OffsetOptions::new()
          .with_format_version(fv)
          .with_capacity(4096)
          .with_unify(true)
          .with_freelist(OffsetFreelist::None)
          .with_magic_version(magic)
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<OffsetSyncArena, _>(&path)
          .unwrap()
      };
      arena.flush().unwrap();
    }
    unsafe {
      let err_ro = GenericBuilder::<Ascend>::new()
        .map::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("must reject invalid format/magic on map");
      assert_eq!(err_ro.kind(), ErrorKind::InvalidData, "case {label}");

      let err_rw = GenericBuilder::<Ascend>::new()
        .with_read(true)
        .with_write(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("must reject invalid format/magic on map_mut");
      assert_eq!(err_rw.kind(), ErrorKind::InvalidData, "case {label}");
    }
  }

  // (d) An arena without a map, or a file of zeros: a loss of power can leave either behind while a
  // map is created. Only `with_create` may put a map there.
  for bare in [true, false] {
    let path = dir.path().join(std::format!("cut_off_{bare}.skl"));
    let cut_off = || {
      if bare {
        let arena = unsafe {
          OffsetOptions::new()
            .with_format_version(FormatVersion::V1)
            .with_capacity(4096)
            .with_unify(true)
            .with_freelist(OffsetFreelist::None)
            .with_magic_version(1)
            .with_create(true)
            .with_truncate(true)
            .with_read(true)
            .with_write(true)
            .map_mut::<OffsetSyncArena, _>(&path)
            .unwrap()
        };
        assert_eq!(arena.allocated(), arena.data_offset());
        arena.flush().unwrap();
      } else {
        std::fs::write(&path, [0u8; 4096]).unwrap();
      }
    };

    cut_off();
    unsafe {
      let err_ro = GenericBuilder::<Ascend>::new()
        .map::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("a file without a map must fail closed on map");
      assert_eq!(err_ro.kind(), ErrorKind::InvalidData);

      let err_rw = GenericBuilder::<Ascend>::new()
        .with_read(true)
        .with_write(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("a file without a map must fail closed on map_mut");
      assert_eq!(err_rw.kind(), ErrorKind::InvalidData);

      let map = GenericBuilder::<Ascend>::new()
        .with_capacity(4096)
        .with_read(true)
        .with_write(true)
        .with_create(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .expect("with_create must finish the creation");
      map.insert(b"k".as_slice(), b"v".as_slice()).unwrap();
      drop(map);

      // The second time, the map is there.
      let map = GenericBuilder::<Ascend>::new()
        .with_capacity(4096)
        .with_read(true)
        .with_write(true)
        .with_create(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .unwrap();
      assert_eq!(map.get(b"k".as_slice()).unwrap().raw_value(), b"v");
      drop(map);

      cut_off();
      let map = DynamicBuilder::new()
        .with_capacity(4096)
        .with_read(true)
        .with_write(true)
        .with_create(true)
        .map_mut::<DynUniqueSync, _>(&path)
        .expect("with_create must finish the creation");
      map.insert(b"k".as_slice(), b"v".as_slice()).unwrap();
      assert_eq!(map.len(), 1);
    }
  }

  // (e) Corrupt meta.height() in {0, 31, 0xFF} (zero panics) and mismatched max_height.
  {
    let path = dir.path().join("corrupt_height.skl");
    let meta_offset = {
      let map = unsafe {
        GenericBuilder::<Ascend>::new()
          .with_capacity(8192)
          .with_max_height(Height::from_u8_unchecked(16))
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
          .unwrap()
      };
      map.insert(b"k".as_slice(), b"v".as_slice()).unwrap();
      map.flush_allocated().unwrap();
      map.header().unwrap().meta_offset() as u64
    };

    // Mismatched max_height fails closed via head/tail sentinel validation.
    unsafe {
      let err = GenericBuilder::<Ascend>::new()
        .with_max_height(Height::from_u8_unchecked(8))
        .map::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("mismatched max_height must fail closed");
      assert_eq!(err.kind(), ErrorKind::InvalidData);
    }

    // Overwrite `MetaRead::height` at `meta_offset + 2` with 0, 31 (> 16), and 0xFF (> 31).
    for bad_h in [0u8, 31u8, 0xFFu8] {
      let mut f = OpenOptions::new().write(true).open(&path).unwrap();
      f.seek(SeekFrom::Start(meta_offset + 2)).unwrap();
      f.write_all(&[bad_h]).unwrap();
      f.sync_all().unwrap();
      drop(f);

      unsafe {
        let err = GenericBuilder::<Ascend>::new()
          .with_max_height(Height::from_u8_unchecked(16))
          .map::<GenUniqueSync<[u8], [u8]>, _>(&path)
          .err()
          .expect("corrupt meta.height() must fail closed without panicking");
        assert_eq!(err.kind(), ErrorKind::InvalidData, "bad_h={bad_h}");
      }
    }
  }

  // (f) Dirty DIRTY_FREELIST_FLAG under RecoveryMode::Strict vs DiscardCorruptFreelist.
  {
    let path = dir.path().join("dirty_freelist.skl");
    {
      let map = unsafe {
        GenericBuilder::<Ascend>::new()
          .with_capacity(16 * 1024)
          .with_freelist(Freelist::Optimistic)
          .with_create_new(true)
          .with_read(true)
          .with_write(true)
          .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
          .unwrap()
      };
      let mut w = map.writer().unwrap();
      w.insert(b"persisted".as_slice(), b"ok".as_slice()).unwrap();
      w.flush();
      map.flush_allocated().unwrap();
    }

    // Flip `DIRTY_FREELIST_FLAG` (bit 0) inside `HeaderV1::state_flags` at offset `8 + 24 = 32`.
    {
      let mut f = OpenOptions::new().write(true).open(&path).unwrap();
      f.seek(SeekFrom::Start(32)).unwrap();
      f.write_all(&1u32.to_ne_bytes()).unwrap();
      f.sync_all().unwrap();
    }

    unsafe {
      let err_strict = GenericBuilder::<Ascend>::new()
        .with_freelist(Freelist::Optimistic)
        .with_recovery_mode(RecoveryMode::Strict)
        .with_read(true)
        .with_write(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .err()
        .expect("dirty freelist must fail closed under RecoveryMode::Strict");
      assert_eq!(err_strict.kind(), ErrorKind::InvalidData);

      let recovered = GenericBuilder::<Ascend>::new()
        .with_freelist(Freelist::Optimistic)
        .with_recovery_mode(RecoveryMode::DiscardCorruptFreelist)
        .with_read(true)
        .with_write(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .expect("DiscardCorruptFreelist must recover committed entries");
      assert_eq!(
        recovered.get(b"persisted".as_slice()).unwrap().raw_value(),
        b"ok"
      );
    }
  }
}

#[cfg(all(feature = "memmap", not(target_family = "wasm")))]
#[cfg_attr(miri, ignore)]
#[test]
fn mmap_non_page_aligned_offset_read_only_view_and_truncate() {
  use std::collections::hash_map::RandomState;

  let dir = ::tempfile::tempdir().unwrap();
  let path = dir.path().join("offset_ro_truncate.skl");

  // Create with non-page-aligned offset 24, populate (including empty value), and flush_allocated.
  {
    let map = unsafe {
      GenericBuilder::<Ascend>::new()
        .with_capacity(16 * 1024)
        .with_offset(24)
        .with_create_new(true)
        .with_read(true)
        .with_write(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .unwrap()
    };
    assert!(matches!(
      map.as_read_only(),
      Err(Error::Arena(ArenaError::NotReadOnly))
    ));

    let mut w = map.writer().unwrap();
    w.insert(b"alpha".as_slice(), b"one".as_slice()).unwrap();
    w.insert(b"empty".as_slice(), b"".as_slice()).unwrap();
    w.insert(b"omega".as_slice(), b"last".as_slice()).unwrap();
    w.flush();
    map.flush_allocated().unwrap();
  }

  // Reopen read-only via Builder::map, verify round-trip and ReadOnlyView accessors.
  {
    let ro_map = unsafe {
      GenericBuilder::<Ascend>::new()
        .with_offset(24)
        .map::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .unwrap()
    };
    assert_eq!(ro_map.len(), 3);
    assert_eq!(ro_map.get(b"alpha".as_slice()).unwrap().raw_value(), b"one");
    assert_eq!(ro_map.get(b"empty".as_slice()).unwrap().raw_value(), b"");
    assert_eq!(
      ro_map.get(b"omega".as_slice()).unwrap().raw_value(),
      b"last"
    );
    assert!(matches!(
      ro_map.writer(),
      Err(Error::Arena(ArenaError::ReadOnly))
    ));

    let view = ro_map
      .as_read_only()
      .expect("read-only map must expose ReadOnlyView");
    let hasher = RandomState::new();
    let _cks = view.checksum(&hasher);
    assert_eq!(view.get_bytes(0, 0).unwrap(), b"");
    let alloc_len = ro_map.offset_stats().allocated() as usize;
    assert_eq!(view.get_bytes(alloc_len, 0).unwrap(), b"");
    assert!(view.get_bytes(0, 8).unwrap().len() == 8);
  }

  // Reopen with with_truncate(true): yields valid empty SkipMap (len == 0, height == 1).
  {
    let fresh = unsafe {
      GenericBuilder::<Ascend>::new()
        .with_capacity(16 * 1024)
        .with_offset(24)
        .with_read(true)
        .with_write(true)
        .with_truncate(true)
        .map_mut::<GenUniqueSync<[u8], [u8]>, _>(&path)
        .unwrap()
    };
    assert_eq!(fresh.len(), 0);
    assert_eq!(fresh.height(), 1);
    fresh
      .insert(b"after_trunc".as_slice(), b"yes".as_slice())
      .unwrap();
    assert_eq!(
      fresh.get(b"after_trunc".as_slice()).unwrap().raw_value(),
      b"yes"
    );
  }
}

#[cfg(all(
  feature = "std",
  any(not(miri), test_generic_sync_map, test_dynamic_sync_map)
))]
#[test]
fn unwind_safety_builders_and_comparator_panics() {
  use std::{
    panic::{catch_unwind, AssertUnwindSafe},
    sync::{Arc, Barrier},
    thread,
  };

  #[derive(Debug, Clone)]
  struct PanicBytesCmp {
    panic_on_zero: Arc<AtomicUsize>,
    armed: Arc<AtomicBool>,
  }

  impl PanicBytesCmp {
    fn new() -> Self {
      Self {
        panic_on_zero: Arc::new(AtomicUsize::new(usize::MAX)),
        armed: Arc::new(AtomicBool::new(false)),
      }
    }

    fn arm_after(&self, comparisons: usize) {
      self.panic_on_zero.store(comparisons, Ordering::SeqCst);
      self.armed.store(true, Ordering::SeqCst);
    }

    fn disarm(&self) {
      self.armed.store(false, Ordering::SeqCst);
    }

    fn check_panic(&self) {
      if self.armed.load(Ordering::SeqCst) {
        let prev = self.panic_on_zero.fetch_sub(1, Ordering::SeqCst);
        if prev == 0 {
          self.armed.store(false, Ordering::SeqCst);
          panic!("injected comparator unwind");
        }
      }
    }
  }

  impl dbutils::equivalentor::BytesEquivalentor for PanicBytesCmp {
    fn equivalent(&self, a: &[u8], b: &[u8]) -> bool {
      self.check_panic();
      a == b
    }
  }

  impl dbutils::equivalentor::BytesComparator for PanicBytesCmp {
    fn compare(&self, a: &[u8], b: &[u8]) -> CmpOrdering {
      self.check_panic();
      a.cmp(b)
    }
  }

  let cmp = PanicBytesCmp::new();
  let map = DynamicBuilder::with(cmp.clone())
    .with_capacity(64 * 1024)
    .with_freelist(Freelist::Optimistic)
    .alloc::<DynUniqueSync<PanicBytesCmp>>()
    .unwrap();
  let initial = map.offset_stats().allocated();

  let assert_conserved = |m: &DynUniqueSync<PanicBytesCmp>| {
    let stats = m.offset_stats();
    let live = m.as_ref().debug_live_bytes();
    assert_eq!(
      stats.allocated() - initial,
      live + stats.freelist_bytes() + stats.discarded(),
      "byte leak after unwind"
    );
  };

  let mut w = map
    .writer_with_chunk_size(NonZeroU32::new(512).unwrap())
    .unwrap();
  w.insert_at_height(Height::from_u8_unchecked(3), b"b", b"vb")
    .unwrap();
  w.insert_at_height(Height::from_u8_unchecked(3), b"g", b"vg")
    .unwrap();
  w.flush();
  assert_conserved(&map);
  let len_before = map.len();

  // (a) Panic inside KeyBuilder (`fetch_vacant_key`).
  let res = catch_unwind(AssertUnwindSafe(|| {
    let kb = KeyBuilder::new(
      32,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        panic!("injected key builder panic");
      },
    );
    let vb = ValueBuilder::new(16, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"v").unwrap();
      Ok::<_, Infallible>(1)
    });
    let _ = w.insert_with_builders(kb, vb);
  }));
  assert!(res.is_err());
  assert_eq!(map.len(), len_before);
  w.flush();
  assert_conserved(&map);

  // (b) Panic inside ValueBuilder (inline key & vacant key).
  let res = catch_unwind(AssertUnwindSafe(|| {
    let vb = ValueBuilder::new(
      32,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        panic!("injected value builder panic");
      },
    );
    let _ = w.insert_with_value_builder(b"d", vb);
  }));
  assert!(res.is_err());
  assert_eq!(map.len(), len_before);
  w.flush();
  assert_conserved(&map);

  let res = catch_unwind(AssertUnwindSafe(|| {
    let kb = KeyBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"vacant_key").unwrap();
      Ok::<_, Infallible>(10)
    });
    let vb = ValueBuilder::new(
      32,
      |_buf: &mut VacantBuffer<'_>| -> Result<usize, Infallible> {
        panic!("injected value builder panic with vacant key");
      },
    );
    let _ = w.insert_with_builders(kb, vb);
  }));
  assert!(res.is_err());
  assert_eq!(map.len(), len_before);
  w.flush();
  assert_conserved(&map);

  // (c) Panic inside Comparator during `find_splice` (with vacant key guard armed).
  cmp.arm_after(0);
  let res = catch_unwind(AssertUnwindSafe(|| {
    let kb = KeyBuilder::new(32, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"e_cmp_panic").unwrap();
      Ok::<_, Infallible>(11)
    });
    let vb = ValueBuilder::new(16, |buf: &mut VacantBuffer<'_>| {
      buf.put_slice(b"v").unwrap();
      Ok::<_, Infallible>(1)
    });
    let _ = w.insert_with_builders(kb, vb);
  }));
  cmp.disarm();
  assert!(res.is_err());
  assert_eq!(map.len(), len_before);
  w.flush();
  assert_conserved(&map);

  // Subsequent writer operations work cleanly after comparator unwind.
  w.insert_at_height(Height::from_u8_unchecked(3), b"e", b"ve")
    .unwrap();
  w.flush();
  assert_conserved(&map);
  map.as_ref().debug_assert_tower_invariants(true);

  // (d) Concurrent level-1 CAS retry comparator panic AFTER level-0 publication:
  // the level-0-published node must NOT be deallocated and readers must see valid bytes.
  {
    let cmp2 = PanicBytesCmp::new();
    let mut map2 = DynamicBuilder::with(cmp2.clone())
      .with_capacity(64 * 1024)
      .with_freelist(Freelist::Optimistic)
      .alloc::<DynUniqueSync<PanicBytesCmp>>()
      .unwrap();
    map2.as_mut().set_yield_now(true);
    map2
      .insert_at_height(Height::from_u8_unchecked(4), b"a", b"va")
      .unwrap();
    map2
      .insert_at_height(Height::from_u8_unchecked(4), b"z", b"vz")
      .unwrap();

    // Race two height-4 inserts ("m1" and "m2") between "a" and "z" while arming a
    // delayed comparator panic; whichever thread hits a level >= 1 CAS retry after
    // publishing at level 0 must unwind without freeing its published node.
    for trigger in 2..=6usize {
      let k1 = std::format!("m{trigger:02}_1").into_bytes();
      let k2 = std::format!("m{trigger:02}_2").into_bytes();
      let barrier = Barrier::new(2);
      thread::scope(|s| {
        let m1 = map2.clone();
        let m2 = map2.clone();
        let c1 = cmp2.clone();
        let b = &barrier;
        let k1_ref = &k1;
        let k2_ref = &k2;
        s.spawn(move || {
          let mut w1 = m1.writer().unwrap();
          b.wait();
          c1.arm_after(trigger);
          let _ = catch_unwind(AssertUnwindSafe(|| {
            let _ = w1.insert_at_height(Height::from_u8_unchecked(4), k1_ref, b"val_1");
          }));
          c1.disarm();
          let follow_k = std::format!("m{trigger:02}_follow").into_bytes();
          let _ = w1.insert_at_height(Height::from_u8_unchecked(2), &follow_k, b"ok");
          w1.flush();
        });
        s.spawn(move || {
          let mut w2 = m2.writer().unwrap();
          b.wait();
          let _ = catch_unwind(AssertUnwindSafe(|| {
            let _ = w2.insert_at_height(Height::from_u8_unchecked(4), k2_ref, b"val_2");
          }));
          w2.flush();
        });
      });
      cmp2.disarm();
    }

    // Continue writing and reading after unwinds; every reachable node must remain valid.
    let mut w_after = map2.writer().unwrap();
    w_after
      .insert_at_height(Height::from_u8_unchecked(4), b"n_after", b"ok")
      .unwrap();
    w_after.flush();
    assert_eq!(map2.get(b"n_after").unwrap().value(), b"ok");
    for entry in map2.iter() {
      assert!(!entry.key().is_empty());
      assert!(!entry.value().is_empty());
    }
    map2.as_ref().debug_assert_tower_invariants(true);
  }
}

#[test]
fn auto_traits_send_not_sync_unwind_safe() {
  use core::panic::{RefUnwindSafe, UnwindSafe};

  use crate::{
    dynamic::{
      multiple_version::{
        sync::{Writer as DynMvccSyncWriter, WriterOwned as DynMvccSyncWriterOwned},
        unsync::{Writer as DynMvccUnsyncWriter, WriterOwned as DynMvccUnsyncWriterOwned},
      },
      unique::{
        sync::{Writer as DynUniqueSyncWriter, WriterOwned as DynUniqueSyncWriterOwned},
        unsync::{Writer as DynUniqueUnsyncWriter, WriterOwned as DynUniqueUnsyncWriterOwned},
      },
    },
    generic::{
      multiple_version::{
        sync::{Writer as GenMvccSyncWriter, WriterOwned as GenMvccSyncWriterOwned},
        unsync::{Writer as GenMvccUnsyncWriter, WriterOwned as GenMvccUnsyncWriterOwned},
      },
      unique::{
        sync::{Writer as GenUniqueSyncWriter, WriterOwned as GenUniqueSyncWriterOwned},
        unsync::{Writer as GenUniqueUnsyncWriter, WriterOwned as GenUniqueUnsyncWriterOwned},
      },
    },
  };

  fn assert_send_unwind<T: Send + UnwindSafe>() {}
  fn assert_sync_ref_unwind<T: Sync + RefUnwindSafe>() {}

  // Inherent-vs-trait disambiguation checks `!Sync` and `!Send` at compile time.
  struct CheckSync<T: ?Sized>(PhantomData<T>);
  trait NotSync {
    const IS_SYNC: bool = false;
  }
  impl<T: ?Sized> NotSync for CheckSync<T> {}
  impl<T: Sync + ?Sized> CheckSync<T> {
    const IS_SYNC: bool = true;
  }

  struct CheckSend<T: ?Sized>(PhantomData<T>);
  trait NotSend {
    const IS_SEND: bool = false;
  }
  impl<T: ?Sized> NotSend for CheckSend<T> {}
  impl<T: Send + ?Sized> CheckSend<T> {
    const IS_SEND: bool = true;
  }

  // Positive: sync SkipMaps are Send + Sync + UnwindSafe + RefUnwindSafe.
  assert_send_unwind::<GenUniqueSync<[u8], [u8]>>();
  assert_sync_ref_unwind::<GenUniqueSync<[u8], [u8]>>();
  assert_send_unwind::<GenMvccSync<[u8], [u8]>>();
  assert_sync_ref_unwind::<GenMvccSync<[u8], [u8]>>();
  assert_send_unwind::<DynUniqueSync>();
  assert_sync_ref_unwind::<DynUniqueSync>();
  assert_send_unwind::<DynMvccSync>();
  assert_sync_ref_unwind::<DynMvccSync>();

  // Positive: sync Writer & WriterOwned are Send + UnwindSafe.
  assert_send_unwind::<GenUniqueSyncWriter<'static, [u8], [u8]>>();
  assert_send_unwind::<GenUniqueSyncWriterOwned<[u8], [u8]>>();
  assert_send_unwind::<GenMvccSyncWriter<'static, [u8], [u8]>>();
  assert_send_unwind::<GenMvccSyncWriterOwned<[u8], [u8]>>();
  assert_send_unwind::<DynUniqueSyncWriter<'static>>();
  assert_send_unwind::<DynUniqueSyncWriterOwned>();
  assert_send_unwind::<DynMvccSyncWriter<'static>>();
  assert_send_unwind::<DynMvccSyncWriterOwned>();

  // Sanity: CheckSync / CheckSend return true for sync SkipMap.
  const {
    assert!(CheckSync::<GenUniqueSync<[u8], [u8]>>::IS_SYNC);
    assert!(CheckSend::<GenUniqueSync<[u8], [u8]>>::IS_SEND);

    // Negative: sync Writer & WriterOwned are !Sync.
    assert!(!CheckSync::<GenUniqueSyncWriter<'static, [u8], [u8]>>::IS_SYNC);
    assert!(!CheckSync::<GenUniqueSyncWriterOwned<[u8], [u8]>>::IS_SYNC);
    assert!(!CheckSync::<GenMvccSyncWriter<'static, [u8], [u8]>>::IS_SYNC);
    assert!(!CheckSync::<GenMvccSyncWriterOwned<[u8], [u8]>>::IS_SYNC);
    assert!(!CheckSync::<DynUniqueSyncWriter<'static>>::IS_SYNC);
    assert!(!CheckSync::<DynUniqueSyncWriterOwned>::IS_SYNC);
    assert!(!CheckSync::<DynMvccSyncWriter<'static>>::IS_SYNC);
    assert!(!CheckSync::<DynMvccSyncWriterOwned>::IS_SYNC);

    // Negative: unsync Writer & WriterOwned are !Send and !Sync.
    assert!(!CheckSend::<GenUniqueUnsyncWriter<'static, [u8], [u8]>>::IS_SEND);
    assert!(!CheckSync::<GenUniqueUnsyncWriter<'static, [u8], [u8]>>::IS_SYNC);
    assert!(!CheckSend::<GenUniqueUnsyncWriterOwned<[u8], [u8]>>::IS_SEND);
    assert!(!CheckSync::<GenUniqueUnsyncWriterOwned<[u8], [u8]>>::IS_SYNC);
    assert!(!CheckSend::<GenMvccUnsyncWriter<'static, [u8], [u8]>>::IS_SEND);
    assert!(!CheckSync::<GenMvccUnsyncWriter<'static, [u8], [u8]>>::IS_SYNC);
    assert!(!CheckSend::<GenMvccUnsyncWriterOwned<[u8], [u8]>>::IS_SEND);
    assert!(!CheckSync::<GenMvccUnsyncWriterOwned<[u8], [u8]>>::IS_SYNC);
    assert!(!CheckSend::<DynUniqueUnsyncWriter<'static>>::IS_SEND);
    assert!(!CheckSync::<DynUniqueUnsyncWriter<'static>>::IS_SYNC);
    assert!(!CheckSend::<DynUniqueUnsyncWriterOwned>::IS_SEND);
    assert!(!CheckSync::<DynUniqueUnsyncWriterOwned>::IS_SYNC);
    assert!(!CheckSend::<DynMvccUnsyncWriter<'static>>::IS_SEND);
    assert!(!CheckSync::<DynMvccUnsyncWriter<'static>>::IS_SYNC);
    assert!(!CheckSend::<DynMvccUnsyncWriterOwned>::IS_SEND);
    assert!(!CheckSync::<DynMvccUnsyncWriterOwned>::IS_SYNC);
  }
}

#[cfg(any(not(miri), test_generic_sync_map, test_dynamic_sync_map))]
#[test]
fn writer_finger_validation_and_multi_level_tower_invariants() {
  use std::{collections::BTreeMap, vec::Vec};

  let h2 = Height::from_u8_unchecked(2);
  let h4 = Height::from_u8_unchecked(4);

  // Generic Unique deterministic cases (a), (b), (d).
  {
    let map = GenericBuilder::<Ascend>::new()
      .with_capacity(64 * 1024)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();
    let mut w = map.writer().unwrap();

    // (a) Out-of-order: "g" -> "b" -> "m".
    assert!(w
      .insert(b"g".as_slice(), b"vg".as_slice())
      .unwrap()
      .is_none());
    assert!(w
      .insert(b"b".as_slice(), b"vb".as_slice())
      .unwrap()
      .is_none());
    assert!(w
      .insert(b"m".as_slice(), b"vm".as_slice())
      .unwrap()
      .is_none());
    map.as_ref().debug_assert_tower_invariants(true);

    // (b) Duplicate upsert & get_or_insert on cached boundary "g" after "b".
    assert!(w
      .insert(b"b".as_slice(), b"vb2".as_slice())
      .unwrap()
      .is_some());
    let old_g = w
      .insert(b"g".as_slice(), b"vg2".as_slice())
      .unwrap()
      .expect("duplicate upsert must hit existing key g");
    assert_eq!(old_g.raw_value(), b"vg");
    let got_g = w
      .get_or_insert(b"g".as_slice(), b"vg3".as_slice())
      .unwrap()
      .expect("get_or_insert must return existing key g");
    assert_eq!(got_g.raw_value(), b"vg2");
    assert_eq!(map.len(), 3);
    map.as_ref().debug_assert_tower_invariants(true);
    drop(w);

    // (d) Multi-level height transitions + early-return upsert + subsequent insert.
    let map_d = GenericBuilder::<Ascend>::new()
      .with_capacity(64 * 1024)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();
    let mut wd = map_d.writer().unwrap();
    wd.insert_at_height(h2, b"b".as_slice(), b"1".as_slice())
      .unwrap();
    wd.insert_at_height(h4, b"g".as_slice(), b"2".as_slice())
      .unwrap();
    wd.insert_at_height(h4, b"m".as_slice(), b"3".as_slice())
      .unwrap();
    let old_b = wd
      .insert_at_height(h4, b"b".as_slice(), b"1b".as_slice())
      .unwrap()
      .unwrap();
    assert_eq!(old_b.raw_value(), b"1");
    wd.insert_at_height(h4, b"n".as_slice(), b"4".as_slice())
      .unwrap();
    wd.flush();
    assert_eq!(map_d.len(), 4);
    map_d.as_ref().debug_assert_tower_invariants(true);
  }

  // Generic & Dynamic MVCC case (c): Fast compression exact-key reuse for both newer & older versions.
  {
    let gmap = GenericBuilder::<Ascend>::new()
      .with_capacity(64 * 1024)
      .with_compression_policy(CompressionPolicy::Fast)
      .alloc::<GenMvccSync<[u8], [u8]>>()
      .unwrap();
    let mut gw = gmap.writer().unwrap();
    gw.insert(1, b"g".as_slice(), b"g1".as_slice()).unwrap();
    gw.insert(1, b"b".as_slice(), b"b1".as_slice()).unwrap();
    gw.insert(2, b"g".as_slice(), b"g2".as_slice()).unwrap();
    gw.insert(0, b"g".as_slice(), b"g0".as_slice()).unwrap();
    gw.flush();
    let off1 = gmap.as_ref().debug_key_offset(1, b"g").unwrap();
    let off2 = gmap.as_ref().debug_key_offset(2, b"g").unwrap();
    let off0 = gmap.as_ref().debug_key_offset(0, b"g").unwrap();
    assert_eq!(off1, off2, "newer MVCC version must reuse key_offset");
    assert_eq!(off1, off0, "older MVCC version must reuse key_offset");
    gmap.as_ref().debug_assert_tower_invariants(false);

    let dmap = DynamicBuilder::new()
      .with_capacity(64 * 1024)
      .with_compression_policy(CompressionPolicy::Fast)
      .alloc::<DynMvccSync>()
      .unwrap();
    let mut dw = dmap.writer().unwrap();
    dw.insert(1, b"g", b"g1").unwrap();
    dw.insert(1, b"b", b"b1").unwrap();
    dw.insert(2, b"g", b"g2").unwrap();
    dw.insert(0, b"g", b"g0").unwrap();
    dw.flush();
    let doff1 = dmap.as_ref().debug_key_offset(1, b"g").unwrap();
    let doff2 = dmap.as_ref().debug_key_offset(2, b"g").unwrap();
    let doff0 = dmap.as_ref().debug_key_offset(0, b"g").unwrap();
    assert_eq!(doff1, doff2);
    assert_eq!(doff1, doff0);
    dmap.as_ref().debug_assert_tower_invariants(false);
  }

  // Dynamic Unique deterministic cases (a), (b), (d).
  {
    let map = DynamicBuilder::new()
      .with_capacity(64 * 1024)
      .alloc::<DynUniqueSync>()
      .unwrap();
    let mut w = map.writer().unwrap();
    w.insert_at_height(h2, b"b", b"1").unwrap();
    w.insert_at_height(h4, b"g", b"2").unwrap();
    w.insert_at_height(h4, b"m", b"3").unwrap();
    assert_eq!(
      w.insert_at_height(h4, b"b", b"1b")
        .unwrap()
        .unwrap()
        .value(),
      b"1"
    );
    w.insert_at_height(h4, b"n", b"4").unwrap();
    w.flush();
    assert_eq!(map.len(), 4);
    map.as_ref().debug_assert_tower_invariants(true);
  }

  // Randomized mixed-order stress comparing Writer against a BTreeMap oracle.
  {
    #[cfg(miri)]
    const OPS: usize = 48;
    #[cfg(not(miri))]
    const OPS: usize = 1_000;

    let gmap = GenericBuilder::<Ascend>::new()
      .with_capacity(512 * 1024)
      .with_freelist(Freelist::Optimistic)
      .alloc::<GenUniqueSync<[u8], [u8]>>()
      .unwrap();
    let dmap = DynamicBuilder::new()
      .with_capacity(512 * 1024)
      .with_freelist(Freelist::Optimistic)
      .alloc::<DynUniqueSync>()
      .unwrap();
    let mut gw = gmap.writer().unwrap();
    let mut dw = dmap.writer().unwrap();
    let mut oracle: BTreeMap<Vec<u8>, Option<Vec<u8>>> = BTreeMap::new();

    let mut state = 0x1234_5678_9abc_def0u64;
    for step in 0..OPS {
      state = crate::splitmix64(state.wrapping_add(0x9e37_79b9_7f4a_7c15));
      let key_id = (state % 64) as u8;
      let op = (state >> 8) % 4;
      let h = Height::from_u8_unchecked(((state >> 16) % 6 + 1) as u8);
      let key = [b'k', b'0' + (key_id / 10), b'0' + (key_id % 10)];
      let val = std::format!("v{step:04}").into_bytes();

      match op {
        0 => {
          gw.insert_at_height(h, key.as_slice(), val.as_slice())
            .unwrap();
          dw.insert_at_height(h, &key, &val).unwrap();
          oracle.insert(key.to_vec(), Some(val));
        }
        1 => {
          gw.get_or_insert_at_height(h, key.as_slice(), val.as_slice())
            .unwrap();
          dw.get_or_insert_at_height(h, &key, &val).unwrap();
          // It gives a removed entry its value, too.
          oracle.entry(key.to_vec()).or_default().get_or_insert(val);
        }
        2 => {
          gw.remove_at_height(h, key.as_slice()).unwrap();
          dw.remove_at_height(h, &key).unwrap();
          oracle.insert(key.to_vec(), None);
        }
        _ => {
          gw.reset_finger();
          dw.reset_finger();
          gw.insert_at_height(h, key.as_slice(), val.as_slice())
            .unwrap();
          dw.insert_at_height(h, &key, &val).unwrap();
          oracle.insert(key.to_vec(), Some(val));
        }
      }

      if step % 64 == 0 {
        gmap.as_ref().debug_assert_tower_invariants(true);
        dmap.as_ref().debug_assert_tower_invariants(true);
      }
    }

    gw.flush();
    dw.flush();
    gmap.as_ref().debug_assert_tower_invariants(true);
    dmap.as_ref().debug_assert_tower_invariants(true);

    for (k, expected) in &oracle {
      match expected {
        Some(v) => {
          assert_eq!(gmap.get(k.as_slice()).unwrap().raw_value(), v.as_slice());
          assert_eq!(dmap.get(k.as_slice()).unwrap().value(), v.as_slice());
        }
        None => {
          assert!(gmap.get(k.as_slice()).is_none());
          assert!(dmap.get(k.as_slice()).is_none());
        }
      }
    }
  }
}
