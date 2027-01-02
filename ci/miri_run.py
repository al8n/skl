#!/usr/bin/env python3
"""Run `cargo miri test` targets in parallel across all available CPU cores.

Usage:
  python3 ci/miri_run.py --package skl --target <triple> [--features memmap] [--part 1 --parts 2]
  python3 ci/miri_run.py --selftest

Pre-compiles `--lib --tests` once with `--no-run`, lists every test in `--lib`
and every `--test` target via `-- --list --format terse`, selects the requested
round-robin shard (`part`/`parts`), executes balanced batches in parallel across
`os.cpu_count()` workers, and verifies every listed test in the shard ran with
zero failures.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import math
import os
import re
import subprocess
import sys
import time

ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
RUNNING_RE = re.compile(r"^running (\d+) tests?$", re.MULTILINE)
RESULT_RE = re.compile(
    r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;",
    re.MULTILINE,
)

# Heaviest test binaries first (Longest Processing Time scheduling).
DEFAULT_HEAVY_ORDER = ("lib",)

# Slowest test patterns in `lib`, scheduled first so heavy tests start at t=0
# across all cores and never sit in a serial straggler tail.
PRIORITY_SUBSTRINGS = (
    "test_remove2",
    "test_remove_map_anon",
    "test_iter_all",
    "concurrent_",
    "falsifiers::",
    "threads::",
)


def parse_terse_list(stdout: str) -> list[str]:
    clean = ANSI_RE.sub("", stdout)
    tests: list[str] = []
    for line in clean.splitlines():
        if line.endswith(": test"):
            tests.append(line[: -len(": test")])
    tests.sort()
    if len(tests) != len(set(tests)):
        raise ValueError("duplicate test names in --list output")
    return tests


def parse_batch_output(stdout: str, expected_count: int) -> tuple[int, int]:
    """Return (passed, ignored) or raise ValueError on any count/status mismatch."""
    clean = ANSI_RE.sub("", stdout)
    running_matches = RUNNING_RE.findall(clean)
    if len(running_matches) != 1:
        raise ValueError(
            f"expected 1 'running N test(s)' line, found {len(running_matches)}"
        )
    running = int(running_matches[0])
    if running != expected_count:
        raise ValueError(f"expected running {expected_count} test(s), got {running}")

    result_matches = RESULT_RE.findall(clean)
    if len(result_matches) != 1:
        raise ValueError(
            f"expected 1 'test result:' line, found {len(result_matches)}"
        )
    status, passed_s, failed_s, ignored_s = result_matches[0]
    passed, failed, ignored = int(passed_s), int(failed_s), int(ignored_s)
    if status != "ok" or failed != 0:
        raise ValueError(f"test result reported status={status} failed={failed}")
    if passed + ignored != expected_count:
        raise ValueError(
            f"expected passed+ignored == {expected_count}, got {passed}+{ignored}"
        )
    return passed, ignored


def select_part(tests: list[str], part: int, parts: int) -> list[str]:
    """Select one round-robin shard (`1 <= part <= parts`) from a sorted list.

    Variants of the same test sit adjacent in sorted order and take similar
    time, so dealing them out round-robin balances work across shards while
    forming an exact disjoint partition across `part = 1..=parts`.
    """
    if parts < 1 or part < 1 or part > parts:
        raise ValueError(f"invalid shard specification: part={part} parts={parts}")
    return tests[part - 1 :: parts]


def priority_rank(name: str) -> int | None:
    for idx, needle in enumerate(PRIORITY_SUBSTRINGS):
        if needle in name:
            return idx
    return None


def chunk_lib_tests(tests: list[str], workers: int) -> list[list[str]]:
    """Split `lib` tests with LPT priority and balanced batches."""
    if not tests:
        return []

    buckets: list[list[str]] = [[] for _ in PRIORITY_SUBSTRINGS]
    remaining_fast: list[str] = []
    for name in tests:
        rank = priority_rank(name)
        if rank is not None:
            buckets[rank].append(name)
        else:
            remaining_fast.append(name)

    priority_tests = [name for bucket in buckets for name in bucket]
    batches: list[list[str]] = []

    if priority_tests:
        prio_size = 1 if len(priority_tests) <= 40 else 2
        for i in range(0, len(priority_tests), prio_size):
            batches.append(priority_tests[i : i + prio_size])

    if remaining_fast:
        fast_size = max(1, min(8, math.ceil(len(remaining_fast) / (workers * 8))))
        for i in range(0, len(remaining_fast), fast_size):
            batches.append(remaining_fast[i : i + fast_size])

    return batches


def chunk_tests(name: str, tests: list[str], workers: int) -> list[list[str]]:
    """Split one binary's tests into balanced batches for the worker pool."""
    n = len(tests)
    if n == 0:
        return []
    if name == "lib":
        return chunk_lib_tests(tests, workers)
    if n <= 4:
        size = 1
    else:
        size = max(2, min(4, math.ceil(n / (workers * 2))))
    return [tests[i : i + size] for i in range(0, n, size)]


def order_binaries(
    binaries: list[tuple[str, list[str]]], heavy_order: tuple[str, ...]
) -> list[tuple[str, list[str]]]:
    rank = {name: idx for idx, name in enumerate(heavy_order)}
    return sorted(
        binaries,
        key=lambda item: (0, rank[item[0]]) if item[0] in rank else (1, item[0]),
    )


def discover_all_binaries(package: str) -> list[tuple[str, list[str]]]:
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"cargo metadata failed:\n{proc.stdout}{proc.stderr}")
    meta = json.loads(proc.stdout)
    pkgs = [p for p in meta["packages"] if p["name"] == package]
    if len(pkgs) != 1:
        raise RuntimeError(
            f"expected 1 package named '{package}', found {len(pkgs)}"
        )
    pkg = pkgs[0]
    binaries: list[tuple[str, list[str]]] = []
    for target in pkg["targets"]:
        kinds = set(target.get("kind", []))
        if "lib" in kinds and target.get("test", True):
            binaries.append(("lib", ["--lib"]))
        elif "test" in kinds:
            binaries.append((target["name"], ["--test", target["name"]]))
    if not binaries:
        raise RuntimeError(f"package '{package}' has no lib or test targets")
    return binaries


def base_cmd(
    package: str, target: str, features: str | None, extra: list[str]
) -> list[str]:
    cmd = ["cargo", "miri", "test", "-p", package, "--target", target]
    if features:
        cmd.extend(["--features", features])
    cmd.extend(extra)
    return cmd


def list_binary_tests(
    package: str,
    target: str,
    features: str | None,
    name: str,
    bin_flags: list[str],
) -> tuple[str, list[str]]:
    cmd = base_cmd(
        package, target, features, [*bin_flags, "--", "--list", "--format", "terse"]
    )
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"listing tests for {name} failed (exit {proc.returncode}):\n"
            f"{proc.stdout}{proc.stderr}"
        )
    return name, parse_terse_list(proc.stdout)


def run_batch(
    package: str,
    target: str,
    features: str | None,
    name: str,
    bin_flags: list[str],
    batch: list[str],
) -> tuple[str, list[str], int, int, float, str | None]:
    t0 = time.monotonic()
    cmd = base_cmd(
        package, target, features, [*bin_flags, "--", "--exact", *batch]
    )
    proc = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        return (
            name,
            batch,
            0,
            0,
            elapsed,
            f"exit {proc.returncode}\n{proc.stdout}{proc.stderr}",
        )
    try:
        passed, ignored = parse_batch_output(proc.stdout, len(batch))
    except ValueError as err:
        return (
            name,
            batch,
            0,
            0,
            elapsed,
            f"verification error: {err}\n{proc.stdout}{proc.stderr}",
        )
    return name, batch, passed, ignored, elapsed, None


def run_suite(args: argparse.Namespace) -> int:
    if args.parts < 1 or args.part < 1 or args.part > args.parts:
        print(
            f"::error::invalid shard: --part {args.part} --parts {args.parts}",
            file=sys.stderr,
        )
        return 2

    workers = args.workers if args.workers is not None else (os.cpu_count() or 1)
    workers = max(1, workers)

    binaries = order_binaries(discover_all_binaries(args.package), DEFAULT_HEAVY_ORDER)

    t_start = time.monotonic()
    print(
        f"miri_run: package={args.package} target={args.target} "
        f"features={args.features or '<default>'} part={args.part}/{args.parts} "
        f"binaries={len(binaries)} workers={workers}",
        flush=True,
    )

    # Pre-compile `--lib --tests` once before spawning parallel Miri workers.
    compile_cmd = base_cmd(
        args.package, args.target, args.features, ["--lib", "--tests", "--no-run"]
    )
    proc = subprocess.run(compile_cmd)
    if proc.returncode != 0:
        print(
            f"::error::pre-compile failed (exit {proc.returncode}): {' '.join(compile_cmd)}",
            file=sys.stderr,
        )
        return 1

    # List tests in every binary in parallel.
    listed: dict[str, list[str]] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                list_binary_tests,
                args.package,
                args.target,
                args.features,
                name,
                flags,
            )
            for name, flags in binaries
        ]
        for fut in as_completed(futs):
            name, tests = fut.result()
            listed[name] = tests

    total_listed = sum(len(t) for t in listed.values())
    if total_listed == 0:
        print("::error::miri_run discovered 0 tests", file=sys.stderr)
        return 1

    sharded: dict[str, list[str]] = {
        name: select_part(listed[name], args.part, args.parts)
        for name, _ in binaries
    }
    total_shard = sum(len(t) for t in sharded.values())
    print(
        f"miri_run: discovered {total_listed} test(s) across {len(binaries)} target(s); "
        f"part {args.part}/{args.parts} owns {total_shard} test(s)",
        flush=True,
    )
    if total_shard == 0 and args.part <= total_listed:
        print(
            f"::error::miri_run part {args.part}/{args.parts} received 0 tests",
            file=sys.stderr,
        )
        return 1

    work_items: list[tuple[str, list[str], list[str]]] = []
    for name, flags in binaries:
        tests = sharded[name]
        batches = chunk_tests(name, tests, workers)
        scheduled = [t for batch in batches for t in batch]
        if len(scheduled) != len(tests) or set(scheduled) != set(tests):
            print(
                f"::error::miri_run internal scheduling mismatch for {name}",
                file=sys.stderr,
            )
            return 1
        for batch in batches:
            work_items.append((name, flags, batch))

    print(
        f"miri_run: scheduled {len(work_items)} batch(es) across {workers} worker(s)",
        flush=True,
    )

    passed_by_bin: dict[str, int] = {name: 0 for name, _ in binaries}
    ignored_by_bin: dict[str, int] = {name: 0 for name, _ in binaries}
    failures: list[tuple[str, list[str], str]] = []

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                run_batch,
                args.package,
                args.target,
                args.features,
                name,
                flags,
                batch,
            )
            for name, flags, batch in work_items
        ]
        for fut in as_completed(futs):
            name, batch, passed, ignored, elapsed, err = fut.result()
            if err is not None:
                failures.append((name, batch, err))
                print(
                    f"[FAIL] {name} ({len(batch)} test(s), {elapsed:.1f}s): {', '.join(batch)}",
                    flush=True,
                )
            else:
                passed_by_bin[name] += passed
                ignored_by_bin[name] += ignored
                if len(batch) == 1:
                    print(
                        f"[ok]   {name}::{batch[0]} ({passed} passed, {ignored} ignored, {elapsed:.1f}s)",
                        flush=True,
                    )
                elif elapsed >= 30.0:
                    print(
                        f"[ok]   {name} ({passed} passed, {ignored} ignored, {elapsed:.1f}s): {', '.join(batch)}",
                        flush=True,
                    )
                else:
                    print(
                        f"[ok]   {name} ({passed} passed, {ignored} ignored, {elapsed:.1f}s)",
                        flush=True,
                    )

    total_elapsed = time.monotonic() - t_start
    print(
        f"\n=== miri_run summary ({args.target}, part {args.part}/{args.parts}, {total_elapsed:.1f}s) ==="
    )
    verification_errors: list[str] = []
    total_passed = 0
    total_ignored = 0
    for name, _ in binaries:
        p = passed_by_bin[name]
        i = ignored_by_bin[name]
        exp = len(sharded[name])
        total_passed += p
        total_ignored += i
        print(
            f"  {name}: {p} passed, {i} ignored (expected {exp} of {len(listed[name])} total)"
        )
        if not failures and p + i != exp:
            verification_errors.append(
                f"{name}: ran {p + i} tests, expected {exp}"
            )

    if not failures and total_shard > 0 and total_passed < 1:
        verification_errors.append("total passed tests is 0")

    if failures:
        print(f"\n=== {len(failures)} failing batch(es) ===", file=sys.stderr)
        for name, batch, err in failures:
            print(f"\n--- FAIL {name}: {', '.join(batch)} ---\n{err}", file=sys.stderr)
        return 1

    if verification_errors:
        for msg in verification_errors:
            print(f"::error::miri_run verification failed: {msg}", file=sys.stderr)
        return 1

    print(
        f"miri_run: ok ({total_passed} passed, {total_ignored} ignored, "
        f"{total_shard}/{total_listed} in part {args.part}/{args.parts}, {total_elapsed:.1f}s)"
    )
    return 0


def selftest() -> int:
    # 1. Terse list parsing ignores benchmarks and sorts cleanly.
    parsed = parse_terse_list("b::two: test\na::one: test\nc::bench: benchmark\n")
    assert parsed == ["a::one", "b::two"], parsed
    try:
        parse_terse_list("x: test\nx: test\n")
        raise AssertionError("expected ValueError on duplicate test name")
    except ValueError:
        pass

    # 2. Batch output verification catches status and count mismatches.
    assert parse_batch_output(
        "running 2 tests\ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 5 filtered out;\n",
        2,
    ) == (2, 0)
    assert parse_batch_output(
        "running 1 test\ntest result: ok. 0 passed; 0 failed; 1 ignored; 0 measured; 5 filtered out;\n",
        1,
    ) == (0, 1)
    for bad in (
        "running 2 tests\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n",
        "running 2 tests\ntest result: FAILED. 1 passed; 1 failed; 0 ignored;\n",
        "running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored;\n",
    ):
        try:
            parse_batch_output(bad, 2)
            raise AssertionError(f"expected ValueError for: {bad!r}")
        except ValueError:
            pass

    # 3. Round-robin sharding partitions every list with zero drops and zero overlap.
    for n in (0, 1, 2, 3, 7, 15, 64, 125):
        items = [f"t{i:04d}" for i in range(n)]
        for parts in (1, 2, 3, 4):
            shards = [select_part(items, p, parts) for p in range(1, parts + 1)]
            combined = [x for shard in shards for x in shard]
            assert len(combined) == len(items), (n, parts)
            assert sorted(combined) == items, (n, parts)
            sizes = [len(shard) for shard in shards]
            assert max(sizes) - min(sizes) <= 1, (n, parts, sizes)

    for bad_part, bad_parts in ((0, 2), (3, 2), (1, 0)):
        try:
            select_part(["a", "b"], bad_part, bad_parts)
            raise AssertionError(f"expected ValueError for {bad_part}/{bad_parts}")
        except ValueError:
            pass

    # 4. `lib` chunking places priority tests first and preserves every test once.
    sample_lib = sorted(
        [
            "dynamic::sync::tests::test_basic",
            "dynamic::sync::tests::test_empty",
            "dynamic::sync::tests::test_remove2_map_anon",
            "dynamic::sync::tests::test_remove_map_anon",
            "generic::sync::tests::test_iter_all_next",
            "generic::sync::concurrent_tests::concurrent_basic",
            "tests::falsifiers::stale_ref",
            "tests::random_height",
        ]
    )
    lib_batches = chunk_tests("lib", sample_lib, workers=4)
    assert lib_batches[0] == ["dynamic::sync::tests::test_remove2_map_anon"]
    assert lib_batches[1] == ["dynamic::sync::tests::test_remove_map_anon"]
    assert lib_batches[2] == ["generic::sync::tests::test_iter_all_next"]
    flat_lib = [x for batch in lib_batches for x in batch]
    assert sorted(flat_lib) == sample_lib and len(flat_lib) == len(sample_lib)

    # Large priority set switches to size=2 without losing or duplicating any test.
    many_lib = sorted(
        [f"m::test_remove2_{i:03d}" for i in range(60)]
        + [f"m::fast_{i:03d}" for i in range(120)]
    )
    many_batches = chunk_tests("lib", many_lib, workers=4)
    assert all(len(b) == 2 for b in many_batches[:30])
    flat_many = [x for batch in many_batches for x in batch]
    assert sorted(flat_many) == many_lib and len(flat_many) == len(many_lib)

    # 5. Integration binary chunking preserves every element exactly once.
    for n in (0, 1, 3, 4, 14, 27, 40):
        items = [f"t{i}" for i in range(n)]
        chunks = chunk_tests("integration", items, workers=4)
        assert [x for c in chunks for x in c] == items

    # 6. Binary ordering places `lib` first.
    ordered = order_binaries([("extra", []), ("lib", [])], DEFAULT_HEAVY_ORDER)
    assert [name for name, _ in ordered] == ["lib", "extra"]

    print("miri_run selftest: all checks passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--package", default="skl")
    parser.add_argument("--target")
    parser.add_argument("--features")
    parser.add_argument("--part", type=int, default=1)
    parser.add_argument("--parts", type=int, default=1)
    parser.add_argument("--workers", type=int)
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not args.target:
        parser.error("--target is required")
    return run_suite(args)


if __name__ == "__main__":
    sys.exit(main())
