# CHANGELOG

## 0.22

- Improve the flexibility of generic version `SkipMap`

## 0.21

- Use state pattern for `EntryRef`

## 0.20

- Add dynamic `SkipMap`s
- Support create multiple `SkipMap`s on the same `Allocator`
- Improve docs on some constructor methods

## 0.19

- Cleanup structures and remove `Trailer`, `TrailedMap` and `FullMap`
- Add `version` guard for query APIs
- Add `Height::with` and `KeySize::with`
- Fix wrong result returned from `Key::is_remove`
- Add `data_offset` and `data_offset_unify` method for `Options`
- Renaming types

## 0.17

- Refactor to support generic key-value types
- Fix `DoubleEndIterator` implementation
- Lazy init the `V::Ref<'a>` and `K::Ref<'a>` in `EntryRef`

## 0.15

- Extract different kinds of `SkipMap` to traits to improve flexibility
- Implementing a builder pattern to construct `SkipMap`s
- Make the crate compatible with [Tree Borrows](https://www.ralfj.de/blog/2023/06/02/tree-borrows.html)

## 0.14

- Supports unsync version `SkipMap`s
- Fix: dealloc potential in-unsed memory chunk
- Add `CompressionPolicy` as a configuration
- Increase the discarded tracker when find new version of a key

## 0.13

- Remove `Comparator` generic on `Entry*`

## 0.12

- Bump `rarena-allocator`'s version
- Change value callback from `impl FnOnce + Copy` to `impl Fn`

## 0.11

- Refactor and extract lock-free ARENA allocator implementation to [`rarena-allocator`](https://github.com/al8n/rarena) crate.
  - Add an ordered linked list to track segments.
- Increase maximum key size to `u27::MAX`
- Support key prefix compression
- Support version compatibility check
- Add `Options` as a parameter when constructing the `SkipMap` and `SkipSet`
  - Support specify max key size and max value size
  - Support set the max height

## 0.10

- Remove `SkipSet`
- Add `insert`, `insert_with`, `insert_with_value`, `get_or_insert`, `get_or_insert` and `get_or_insert_with_value` methods
- Add `compare_remove`, `get_or_remove` and `get_or_remove_with` methods
- Add `Entry` and `VersionedEntry`
- Add discard states tracker and `discarded` method to let users know how many bytes in ARENA are discarded.
- Rename `OccupiedValue` to `VacantBuffer` and do not panic when users do not fully fill `VacantBuffer`
- Add `tracing`
- Add `SkipMap::refs` API to allow users get how many references.

## 0.9

- Make file backed mmap `SkipMap` and `SkipSet` still can be reopened even last time the program was aborted.
- Remove checksum validation, users should take care of data integrity by themselves.
- Support `Clone` directly, no need to use `Arc` wrapper anymore.
- Add `OpenOptions` and `MmapOptions` to support better controls on file mmap backed `SkipMap` and `SkipSet`.

## 0.8.6

- Add `SkipMap::minimum_version` and `SkipSet::minimum_version` to access the min version of the `SkipMap` or `SkipSet`.
- Fix `maximum_version` is not be updated when using `SkipMap::insert_with`.

## 0.8.5

- Add accessor to `Comparator`.

## 0.8.4

- Relax `MapIterator` and `SetIterator` trait bound
- Add `SkipMap::maximum_version` and `SkipSet::maximum_version` to access the max version of the `SkipMap` or `SkipSet`.
- Add checksum and max version in overhead for memmory mapped backend `SkipMap` or `SkipSet`.
- Use CAS instead of `fetch_update` in `Arena::alloc`.

## 0.8.3

- Make the result of `MapIterator::entry` and `SetIterator::entry` reference to `'a`

## 0.8.2

- Make the result of `MapIterator::seek_upper_bound` and `MapIterator::seek_lower_bound` reference to `'a`
- Make the result of `SetIterator::seek_upper_bound` and `SetIterator::seek_lower_bound` reference to `'a`

## 0.8.1

- Add `entry` method for `MapIterator` and `SetIterator` to support access the last yield entry of the iterator.

## 0.8

- Make `SkipMap::insert` and `SkipSet::insert` return the current value if the key and trailer already exist.
- Add the `SkipMap::insert_with` method to support inserting an vacant key first, then write the value in the closure semantic.

## 0.7

- Implement `Iterator` for `MapIterator` and `SetIterator`.
- Optimize `Arena::alloc` logic.

## 0.6

- Change mmap related API
- Support open exist `SkipMap` and `SkipSet` file in read only mode.

## 0.5.1

- Add `flush` API

## UNRELEASED

- **Breaking**: Remove `CompressionPolicy::High`, the `experimental` feature, and the `memchr` dependency; `CompressionPolicy::Fast` now performs zero-scan exact-equal MVCC key reuse only instead of hot-path prefix/substring scanning.
- **Breaking**: Cache-line-pad `Meta` and `VersionedMeta` (128-byte alignment, isolating read-mostly `height`/`minimum_version` from write-hot `len`/`maximum_version`) to eliminate false sharing under concurrent reads and writes; bump the on-disk mmap format version (`0 -> 1`) and validate it before header construction so files created with earlier versions are cleanly rejected.
- Replace `rand::rng()` ChaCha12 CSPRNG in `random_height` with a fast `no_std`-compatible PRNG (`xorshift64*` thread-local under `std`, lock-free `AtomicU64` + `SplitMix64` under `no_std`) and drop `rand`/`getrandom` dependencies.
- Relax audited `Ordering::SeqCst` atomics in node tower linking, height updates, and MVCC version-bound updates to `Ordering::Release`/`Ordering::Relaxed` paired with `Ordering::Acquire` readers.
- Guard retry-path key-pointer reuse to level 0 and preserve the node's allocated height.
- Add portable deterministic cross-arch ABBA and Valgrind Callgrind (`Ir`/`D1mr`/`DLmr`) benchmark suite and CI workflow.
- **Breaking**: Move to `rarena-allocator` 0.8. An entry is one allocation (node, tower, key and value in a row), a file carries the allocator's format v1, and files of older versions are refused.
- `Options::with_recovery_mode` says what happens to the free list that a file keeps. `Freelist::None` stays the default; if a map profits from a list, take `Freelist::Pessimistic`.
- Fix: `insert` no longer walks the bottom level from its first entry.
- Add `writer` and `writer_owned` to every `SkipMap`: a handle for many inserts that has its own piece of the arena and remembers its last position.
- Fix: a range ends at its last bound, in both directions. It went on to the end of the map and compared every key. A seek that begins outside of the range does not walk there either.
- Fix: an iterator that has ended stays so, and `last`, `max` and `min` of one that was used already leave out what it yielded. All iterators are `FusedIterator`.
- A search compares no node twice, and `get` does not compare the key that it has found again.
- Fix: with a comparator that calls keys equivalent although it puts them in an order, `get` finds the first visible version, and an iterator yields the same backward as forward. `get` gave up if the first version was too new.
- Fix: where both ends of `iter_all` or `range_all` meet within one key, no version is lost. The dynamic iterators order both ends with the comparator of the map, not by bytes.
- Fix: `EntryRef::next` and `EntryRef::prev` of a map with versions lead to another key, not to an older version of the same one. They lead to the next version only from an entry of `iter_all` or `range_all`.
- Fix: iterating no longer panics if an entry is removed at the same time, a failed `remove` no longer races with the insert that it lost to, and concurrent inserts of one key no longer report the same old value twice.
- Fix: `get_or_insert` gives a removed entry the new value. It answered `None`, which says that the value was inserted, and stored nothing.
- Fix: `minimum_version` is the oldest version of a map. It was always 0. A map without entries says `Version::MAX`.
- Fix: an `unsync` map can be written to while a `Writer` of it exists.
- Fix: `map_mut` with `with_create(true)` finishes a file whose creation was cut off. It was refused.
