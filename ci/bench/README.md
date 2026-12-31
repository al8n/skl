# Benchmark CI Scaffold (`ci/bench/`)

A reusable, zero-external-Python-dependency (Python 3.9+ stdlib only) anti-regression benchmark
pipeline for Rust repositories.

## Architecture

`.github/workflows/benchmark.yml` separates deterministic gating from shared-runner timing:

| Job | Platforms | Triggers | Purpose |
| --- | --- | --- | --- |
| `bench-check` | Linux x86_64, Linux aarch64, macOS aarch64, Windows x86_64 | `push`, `pull_request`, `workflow_dispatch` | Fail-fast script syntax & Python `--selftest` before compiling, then compiles all benches with `-Dwarnings`, runs `skl_bench --verify` contender parity, Criterion `--bench --test` smoke, and verifies `icount --list`, `--check`, and `--alloc --check`. |
| `icount` | Linux x86_64, Linux aarch64 | `push` (`--self`), `pull_request` (vs merge-base, `--self` fallback if base predates unified `icount`), `workflow_dispatch` | **Primary regression gate.** Single-CGU (`CARGO_PROFILE_BENCH_CODEGEN_UNITS=1`), 64-byte aligned, shared-`Cargo.lock` build of both sides. Captures Valgrind Callgrind (`Ir`, `Dr`, `Dw`, `D1mr`, `DLmr`, `Bc`, `Bcm`) via two-point `k1`/`k2` differencing plus zero-noise allocation counts (`alloc_count`, `alloc_bytes`, `peak_bytes`). |
| `ab` | Linux x86_64, Linux aarch64 | `pull_request`, `workflow_dispatch` | Same-runner alternating ABBA Criterion comparison across `skl_bench` and `memtable` (head-only fallback when base lacks common bench targets). Supports `control=true` (`base -> head1 -> head2` A/A noise band) and `disasm=true` (SHA-256 verification + `llvm-nm` + `llvm-objdump`). |
| `matrix-dispatch` + `matrix-summary` | Linux x86_64, Linux aarch64, macOS aarch64, Windows x86_64, Windows aarch64 | `workflow_dispatch` (`matrix=true`) | Full 5-platform Criterion A/B (with optional `control` and `disasm`) aggregated into one cross-platform summary table, CSV, and JSON. |

## Scripts

- `ci/bench/resolve_base_rev.sh`: resolves `--self`, an explicit git ref/SHA, or the merge-base
  with `origin/<base-ref>`.
- `ci/bench/cargo_artifacts.sh`: queries `cargo --message-format=json-render-diagnostics` and
  `cargo metadata` (`jq` with Python 3.9+ fallback), hashes binaries, copies timed executables
  with `.pdb`/`.map`, verifies post-run SHA-256 (`verified.txt`), and captures `llvm-nm` /
  `llvm-objdump`.
- `ci/bench/ab_bench.sh`: builds both sides once with one shared `Cargo.lock` and target-scoped
  `CARGO_TARGET_<TRIPLE>_RUSTFLAGS`, then runs alternating ABBA rounds or controlled
  `base -> head1 -> head2` triples directly against the compiled binaries.
- `ci/bench/ab_compare.py`: validates Criterion `estimates.json` and `benchmark.json` (`full_id`
  pairing), computes ABBA medians or A/A noise-band verdicts (`moved`, `leans`, `not moved`), and
  writes Markdown, CSV, and JSON.
- `ci/bench/icount_run.py`: orchestrates dual-build Valgrind Callgrind (`k1`/`k2` differencing)
  and zero-noise allocation counting (`--alloc`, run twice to prove determinism), enforces
  regression thresholds or exact `--self` zero-drift, and writes Markdown, CSV, and JSON.
- `ci/bench/memtable_table.py`: compares every `benches/memtable.rs` `skl*` row against the
  fastest non-`skl` map in that row (`skl / best_other`), printing Markdown and writing CSV and
  JSON for single-runner (`ab`) and multi-platform (`matrix-summary`) runs.
- `ci/bench/summarize_matrix.py`: aggregates all platform artifacts from `matrix-dispatch` into a
  single cross-platform Markdown overview, per-platform tables, CSV, and JSON.

## Configuration (`.github/workflows/benchmark.yml`)

- `BENCH_PACKAGE`: `skl` (targets root crate cleanly within the Cargo workspace)
- `ICOUNT_K1` / `ICOUNT_K2`: Callgrind iteration pair (`16` / `32` in `skl`)
- `ICOUNT_MAX_IR_REGRESSION_PCT`: max allowed `Ir` regression % (`2.0`)
- `ICOUNT_MAX_ALLOC_COUNT_DELTA`: max allowed allocation count increase (`0`)
- `ICOUNT_ENFORCE_GATE`: `true` to fail on violations, `false` for advisory warnings (`true`)
- `AB_BENCHES` / `AB_EXCLUDE_BENCHES`: override auto-discovered Criterion bench targets (`skl_bench`
  and `memtable`)
- `SKL_BENCH_ENTRIES`: the map sizes that `benches/memtable.rs` measures (default: `2048 65536`)
- `SKL_BENCH_MAPS`: optional space-separated list of map names for `benches/memtable.rs` (default: all)
- `AB_CRITERION_ARGS`: override Criterion flags (default: `--quick --noplot`)

`benches/icount.rs` implements the unified CLI contract (`--list`, `--check`, `--alloc --check`,
`--alloc`, `<case> <iters>`) for all deterministic `skl` workloads.

## Manual Workflow Dispatch Examples

```sh
# Deterministic --self floor on icount + Criterion noise floor on ab:
gh workflow run benchmark.yml --ref <branch>

# Controlled 5-round A/B with A/A noise band and disassembly against main:
gh workflow run benchmark.yml --ref <branch> -f base=main -f rounds=5 -f control=true -f disasm=true

# A map of a million entries, which pull requests do not measure:
gh workflow run benchmark.yml --ref <branch> -f base=main -f entries=1048576 -f filter='random16|shared24'

# Full 5-platform matrix comparison with optional benchmark filter:
gh workflow run benchmark.yml --ref <branch> -f base=main -f filter='skl' -f matrix=true
```

## Local Script Self-Tests

```sh
bash -n ci/bench/resolve_base_rev.sh ci/bench/cargo_artifacts.sh ci/bench/ab_bench.sh
bash ci/bench/cargo_artifacts.sh --selftest
PYTHONPYCACHEPREFIX=/tmp/pycache PYTHONDONTWRITEBYTECODE=1 python3 -B -m py_compile ci/bench/ab_compare.py ci/bench/icount_run.py ci/bench/memtable_table.py ci/bench/summarize_matrix.py
PYTHONDONTWRITEBYTECODE=1 python3 -B ci/bench/ab_compare.py --selftest
PYTHONDONTWRITEBYTECODE=1 python3 -B ci/bench/icount_run.py --selftest
PYTHONDONTWRITEBYTECODE=1 python3 -B ci/bench/memtable_table.py --selftest
PYTHONDONTWRITEBYTECODE=1 python3 -B ci/bench/summarize_matrix.py --selftest
```
