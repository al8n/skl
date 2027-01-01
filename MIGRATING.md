# Migrating from 0.22 to 0.23

`skl 0.23.0` replaces the separate `generic` and `dynamic` skip-list implementations with one unified, arena-backed skip list core (`skl::SkipMap` and `skl::versioned::SkipMap`, plus single-threaded counterparts under `skl::unsync`).

Minimum supported Rust version is **Rust 1.100**.

---

## 1. Unified map types and module layout

The `generic`, `dynamic`, `unique`, and `multiple_version` module trees — along with the `Map` and `Arena` traits — have been replaced by four concrete types:

| 0.22 type | 0.23 replacement |
|---|---|
| `dynamic::unique::sync::SkipMap` | `skl::SkipMap` (defaults to `K = [u8], V = [u8]`) |
| `dynamic::unique::unsync::SkipMap` | `skl::unsync::SkipMap` |
| `dynamic::multiple_version::sync::SkipMap` | `skl::versioned::SkipMap` |
| `dynamic::multiple_version::unsync::SkipMap` | `skl::unsync::versioned::SkipMap` |
| `generic::unique::sync::SkipMap<K, V>` | `skl::SkipMap<K, V>` |
| `generic::multiple_version::sync::SkipMap<K, V>` | `skl::versioned::SkipMap<K, V>` |

All four types are `Clone` (cheap handle clone) and share the same `Entry`, `View`, `Iter`, `Range`, and `RangeBy` shapes.

A seek that finds nothing now ends the walk: `next` and `next_back` return `None` until the next seek. In 0.22 both started over from their ends of the map.

---

## 2. Explicit byte capacity, `Options`, and `Builder`

Maps no longer have a default capacity (`Default` is removed) and never grow automatically. Pass the arena size in bytes explicitly:

```rust
use skl::{Builder, Freelist, Options, SkipMap};

// Direct constructor:
let map = SkipMap::<str, u64>::new(1 << 20)?;

// Or with explicit arena options:
let opts = Options::new(1 << 20)
    .with_freelist(Freelist::Pessimistic)
    .with_zeroed(false)
    .with_seed(42);
let map: SkipMap<str, u64> = Builder::from(opts).alloc()?;
```

- When the arena runs out of room, write operations return `Err(Error::Full { needs, left })` and leave the map unchanged.
- `Error` is `#[non_exhaustive]`, so a `match` on it needs a wildcard arm.
- `SkipMap::most(key_len, value_len)` gives the worst-case byte budget for a single entry.
- Node heights are derived deterministically from a per-list seed and each node's arena offset (set `Options::with_seed` for reproducible layouts across runs).

---

## 3. Keys, values, and comparators (`keyway::Stored`, `Ascend`, `By`, `With`)

Keys and values implement `keyway::Stored` (covering `[u8]`, `str`, integer primitives, and custom zero-copy types).

- **Byte-ordered comparators (`Ascend`, `Descend`):** compare encoded bytes directly using 32-bit inline link codes. Built-in numeric types in `keyway` use order-preserving big-endian encodings (`Stored::ORDERED == true`) and work directly with `Ascend` and `Descend`.
- **Unordered custom encodings (`Stored::ORDERED == false`):** rejected at compile time by `Ascend` / `Descend`. Pass `By(Natural)` or `By(your_comparator)` to `with_comparator` or `Builder::with_comparator`.
- **Coarser reader equivalence:** wrap a byte order with `With(Ascend, YourEquivalentor)` to keep fast byte-coded links while deduplicating equivalent keys on reads.
- **Queries of another type:** use `get_by`, `contains_by`, `lower_bound_by`, `upper_bound_by`, and `range_by` with any query type implementing `Comparable` / `Equivalent`.
- **In-place value writes:** `insert_with` and `get_or_insert_with` write directly into arena bytes via `keyway::Out<'_>` and validate the written bytes with `V::decode` before commit (returning `Err(Error::Invalid(_))` without mutating the map on failure).

---

## 4. Versioned reads and expiration (`View`, `Trailer`, `Expires`)

Versioned maps no longer take a `version` argument on every lookup or range call. Instead, construct a lightweight `View` and query it:

```rust
use skl::{versioned::SkipMap, Ascend, Expires};

let map = SkipMap::<str, u64, Ascend, Expires>::new(1 << 20)?;
map.insert_with_trailer(1, "k", 10, Expires::at(100))?;
map.insert_with_trailer(2, "k", 20, Expires::at(200))?;

// Latest visible entry at version <= 1, evaluated at time 50:
let v1 = map.at(1).valid_at(50);
assert_eq!(v1.get("k").map(|e| e.value()), Some(10));

// Expired at time 100:
assert!(map.at(1).valid_at(100).get("k").is_none());

// Inspect every entry (including tombstones and expired entries):
let all = map.at(2).all().valid_at(150);
assert_eq!(all.iter().count(), 2);
```

- Attach any fixed-size `Trailer` (or `Expires` under `std`) in front of each value and removal; validity is evaluated once per lookup or walk step rather than at every skip-list link.

---

## 5. Removal semantics

- **Unversioned `SkipMap::remove`:** retries on concurrent replacement, returns `Option<Entry>` (infallible), and does **not** allocate a tombstone when the key is absent.
- **Versioned `versioned::SkipMap::remove`:** returns `Result<Option<Entry>, Error>`. When no entry exists at `(key, version)`, it allocates a tombstone node so readers at `>= version` do not see older versions; this can return `Err(Error::Full { needs, left })`.

---

## 6. Temporarily removed APIs and dependency changes

- **File-backed mmap constructors (`map`, `map_mut`, `flush`)** are temporarily removed in `0.23.0` while the unified list stabilizes; in-memory heap arenas via `SkipMap::new`, `with_comparator`, and `Builder::alloc` remain available.
- **Dropped dependencies:** `among`, `arbitrary-int`, `bitflags`, `dbutils`, `either`, `paste`, `viewit`, `rand`, and `getrandom`.
- **Backing allocator:** upgraded to `rarena-allocator 0.7` (`segment` surface).
- See the four updated runnable examples in [`examples/`](examples/) (`heap`, `generic`, `multiple-version`, `options`).
