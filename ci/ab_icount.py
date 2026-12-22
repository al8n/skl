#!/usr/bin/env python3
"""Count instructions, cache misses, and branches across `skl` workloads under Valgrind Callgrind.

Runs `valgrind --tool=callgrind --cache-sim=yes --I1=32768,8,64 --D1=32768,8,64
--LL=262144,8,64 --branch-sim=yes` at `n`, `2n`, and `3n` iterations (default
`n = 10`), verifies monotonicity and `Ir` linearity, and prints a per-iteration
Markdown comparison table of `Ir`, `D1mr`, `DLmr`, `Bc`, and `Bcm`.

When `base` predates the `icount` bench target, stages identical ephemeral
harness crates against `base` and `head` using `head`'s `benches/icount.rs` and
`benches/common/` sources so head-to-head Callgrind deltas are measured on the
introducing PR as well.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile

REQUIRED_EVENTS = ("Ir", "Dr", "Dw", "D1mr", "D1mw", "DLmr", "DLmw", "Bc", "Bcm")
DISPLAY_METRICS = ("Ir", "D1mr", "DLmr", "Bc", "Bcm")
MONOTONIC_METRICS = ("Ir", "Dr", "Dw", "Bc")
LINEARITY_TOLERANCE = 0.10
# Cache-miss counters on L2-resident workloads can differ by a few startup misses
# across independent processes when per-iteration misses are 0.
MISS_NOISE_SLACK = 8
CACHE_SIM_ARGS = (
    "--cache-sim=yes",
    "--I1=32768,8,64",
    "--D1=32768,8,64",
    "--LL=262144,8,64",
    "--branch-sim=yes",
)
HOST_OPTIONS = (
    ["--sim-hints=fallback-llsc"]
    if platform.machine() in ("aarch64", "arm64")
    else []
)


def die(message: str) -> None:
    print(f"ab_icount error: {message}", file=sys.stderr)
    sys.exit(1)


def parse_callgrind_totals(path: str) -> dict[str, int]:
    """Read `events:` and `totals:` lines of one Callgrind output file."""
    events: list[str] | None = None
    totals_lines: list[list[int]] = []

    with open(path, encoding="utf-8", errors="replace") as handle:
        for line in handle:
            if line.startswith("events:"):
                if events is not None:
                    raise ValueError(f"`{path}` has more than one `events:` line")
                events = line.split(":", 1)[1].split()
                if len(set(events)) != len(events):
                    raise ValueError(
                        f"`{path}` `events:` contains duplicate event names: {' '.join(events)}"
                    )
            elif line.startswith("totals:"):
                try:
                    values = [int(tok) for tok in line.split(":", 1)[1].split()]
                except ValueError as err:
                    raise ValueError(
                        f"non-integer token in `totals:` of `{path}`: {err}"
                    ) from err
                if any(v < 0 for v in values):
                    raise ValueError(
                        f"negative count in `totals:` of `{path}`: {line.rstrip()}"
                    )
                totals_lines.append(values)

    if events is None:
        raise ValueError(f"`{path}` has no `events:` line")
    missing_events = [ev for ev in REQUIRED_EVENTS if ev not in events]
    if missing_events:
        raise ValueError(
            f"`{path}` `events:` is missing required event(s): "
            f"{', '.join(missing_events)} (got: {' '.join(events)})"
        )
    if len(totals_lines) != 1:
        raise ValueError(
            f"`{path}` has {len(totals_lines)} `totals:` lines, expected 1"
        )
    vals = totals_lines[0]
    if len(vals) > len(events):
        raise ValueError(
            f"`{path}` `totals:` has {len(vals)} numbers for {len(events)} events"
        )
    padded = vals + [0] * (len(events) - len(vals))
    return dict(zip(events, padded))


def compute_per_iter(
    side: str,
    row: str,
    base_n: int,
    totals_by_n: dict[int, dict[str, int]],
) -> dict[str, float]:
    """Verify monotonicity and `Ir` linearity within tolerance and return per-iter counts."""
    t1 = totals_by_n[base_n]
    t2 = totals_by_n[2 * base_n]
    t3 = totals_by_n[3 * base_n]

    for metric in MONOTONIC_METRICS:
        if t2[metric] < t1[metric] or t3[metric] < t2[metric]:
            raise ValueError(
                f"non-monotonic {metric} totals for `{side}` `{row}`: "
                f"{metric}({base_n})={t1[metric]}, "
                f"{metric}({2 * base_n})={t2[metric]}, "
                f"{metric}({3 * base_n})={t3[metric]}"
            )

    for metric in REQUIRED_EVENTS:
        slack = 0 if metric in MONOTONIC_METRICS else MISS_NOISE_SLACK
        if t3[metric] + slack < t1[metric]:
            raise ValueError(
                f"negative slope on {metric} for `{side}` `{row}`: "
                f"{metric}({base_n})={t1[metric]}, {metric}({3 * base_n})={t3[metric]}"
            )

    d1 = t2["Ir"] - t1["Ir"]
    d2 = t3["Ir"] - t2["Ir"]
    if d1 <= 0 or d2 <= 0:
        raise ValueError(
            f"non-positive Ir growth for `{side}` `{row}`: "
            f"Ir({2 * base_n})-Ir({base_n})={d1}, "
            f"Ir({3 * base_n})-Ir({2 * base_n})={d2}"
        )
    mean_d = 0.5 * (d1 + d2)
    rel_diff = abs(d2 - d1) / mean_d
    if rel_diff > LINEARITY_TOLERANCE:
        raise ValueError(
            f"non-linear Ir for `{side}` `{row}`: "
            f"Ir({2 * base_n})-Ir({base_n})={d1}, "
            f"Ir({3 * base_n})-Ir({2 * base_n})={d2} "
            f"({rel_diff:.4%} > {LINEARITY_TOLERANCE:.2%})"
        )

    span = float(2 * base_n)
    return {ev: max(0.0, (t3[ev] - t1[ev]) / span) for ev in REQUIRED_EVENTS}


def detect_host_triple() -> str:
    proc = subprocess.run(["rustc", "-vV"], capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`rustc -vV` failed ({proc.returncode}): {proc.stderr.strip()}")
    for line in proc.stdout.splitlines():
        if line.startswith("host:"):
            triple = line.split(":", 1)[1].strip()
            if triple:
                return triple
    die("could not parse host triple from `rustc -vV`")
    raise AssertionError("unreachable")


def has_icount_bench(tree: str) -> bool:
    manifest = os.path.join(tree, "Cargo.toml")
    if not os.path.isfile(manifest):
        die(f"expected Cargo manifest at `{manifest}`, but it does not exist")
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--manifest-path", manifest],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        die(f"`cargo metadata` failed in `{tree}`: {proc.stderr.strip()}")
    meta = json.loads(proc.stdout)
    for package in meta.get("packages", []):
        if package.get("name") != "skl":
            continue
        for target in package.get("targets", []):
            if target.get("name") == "icount" and "bench" in (target.get("kind") or []):
                return True
    return False


def stage_icount_harness(head_tree: str, harness_dir: str, skl_tree: str) -> None:
    if os.path.exists(harness_dir):
        shutil.rmtree(harness_dir)
    os.makedirs(harness_dir, exist_ok=True)
    shutil.copy2(
        os.path.join(head_tree, "benches", "icount.rs"),
        os.path.join(harness_dir, "icount.rs"),
    )
    shutil.copytree(
        os.path.join(head_tree, "benches", "common"),
        os.path.join(harness_dir, "common"),
    )
    manifest = f"""[workspace]

[package]
name = "skl-icount-harness"
version = "0.0.0"
edition = "2021"
publish = false

[[bin]]
name = "icount"
path = "icount.rs"

[dependencies]
skl = {{ path = {json.dumps(skl_tree)} }}

[profile.release]
opt-level = 3
debug = false
codegen-units = 1
lto = "thin"
incremental = false
debug-assertions = false
overflow-checks = false
rpath = false
"""
    with open(os.path.join(harness_dir, "Cargo.toml"), "w", encoding="utf-8") as handle:
        handle.write(manifest)


def build_icount_target(
    tree: str,
    target_dir: str,
    host_triple: str,
    rustflags: str | None,
    *,
    is_harness: bool,
) -> str:
    """Build `icount` and return its executable path."""
    if is_harness:
        cmd = [
            "cargo",
            "build",
            "--release",
            "--target",
            host_triple,
            "--bin",
            "icount",
            "--message-format=json",
        ]
    else:
        cmd = [
            "cargo",
            "bench",
            "-p",
            "skl",
            "--target",
            host_triple,
            "--bench",
            "icount",
            "--no-run",
            "--message-format=json",
        ]

    extra = (rustflags or "").strip()
    full_flags = f"{extra} -C symbol-mangling-version=v0".strip()
    target_var = "CARGO_TARGET_" + host_triple.upper().replace("-", "_") + "_RUSTFLAGS"

    env = dict(os.environ)
    env.pop("RUSTFLAGS", None)
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env["CARGO_TARGET_DIR"] = target_dir
    env[target_var] = full_flags

    proc = subprocess.run(cmd, cwd=tree, env=env, stdout=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        for line in proc.stdout.splitlines():
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if msg.get("reason") == "compiler-message":
                rendered = (msg.get("message") or {}).get("rendered")
                if rendered:
                    sys.stderr.write(rendered)
        die(f"`{' '.join(cmd)}` failed in `{tree}` with exit code {proc.returncode}")

    exe = None
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact":
            continue
        target = msg.get("target") or {}
        kinds = target.get("kind") or []
        if target.get("name") == "icount" and ("bench" in kinds or "bin" in kinds):
            if msg.get("executable"):
                exe = msg["executable"]
    if not exe or not os.path.isfile(exe):
        die(f"failed to locate compiled `icount` executable in `{tree}`")
    return exe


def verify_binary(binary: str, side: str) -> None:
    proc = subprocess.run([binary, "--verify"], capture_output=True, text=True)
    if proc.returncode != 0:
        die(
            f"`{side}` `--verify` failed ({proc.returncode}):\n"
            f"{proc.stdout}\n{proc.stderr}"
        )


def list_rows(binary: str, side: str) -> list[str]:
    proc = subprocess.run([binary, "--list"], capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`{side}` `--list` failed ({proc.returncode}): {proc.stderr.strip()}")
    rows = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if not rows:
        die(f"`{side}` `--list` returned no rows")
    return rows


def filter_row_sets(
    common: list[str], only_head: list[str], pattern: str | None
) -> tuple[list[str], list[str]]:
    if not pattern:
        return common, only_head
    try:
        rx = re.compile(pattern)
    except re.error as err:
        raise ValueError(f"invalid `--filter` regex `{pattern}`: {err}") from err
    common_matched = [r for r in common if rx.search(r)]
    only_head_matched = [r for r in only_head if rx.search(r)]
    if not common_matched and not only_head_matched:
        available = ", ".join(common + only_head)
        raise ValueError(
            f"`--filter {pattern}` matched zero icount rows (available: {available})"
        )
    return common_matched, only_head_matched


def run_callgrind_row(
    side: str,
    binary: str,
    row: str,
    row_idx: int,
    base_n: int,
    cg_dir: str,
) -> dict[str, float]:
    width = max(4, len(str(3 * base_n)))
    totals_by_n: dict[int, dict[str, int]] = {}
    for mult in (1, 2, 3):
        n = mult * base_n
        n_str = f"{n:0{width}d}"
        # Keep side tag, row index, and iteration digits fixed-width so argv
        # and output-path lengths match across runs.
        out_path = os.path.join(cg_dir, f"cg_{side}_{row_idx:02d}_{n_str}.out")
        cmd = [
            "valgrind",
            "--tool=callgrind",
            *CACHE_SIM_ARGS,
            f"--callgrind-out-file={out_path}",
            *HOST_OPTIONS,
            binary,
            "--only",
            row,
            "--iterations",
            n_str,
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            die(
                f"valgrind callgrind failed for `{side}` `{row}` n={n} "
                f"(exit {proc.returncode}):\n{proc.stderr.strip()}"
            )
        try:
            totals_by_n[n] = parse_callgrind_totals(out_path)
        except ValueError as err:
            die(str(err))

    try:
        return compute_per_iter(side, row, base_n, totals_by_n)
    except ValueError as err:
        die(str(err))
    raise AssertionError("unreachable")


def pct_str(base_val: float, head_val: float) -> str:
    if base_val > 0.0:
        return f"{(head_val - base_val) / base_val:+.2%}"
    if head_val == 0.0:
        return "+0.00%"
    return "n/a"


def geomean_ratio(
    rows: list[str], results: dict[str, dict[str, dict[str, float]]], metric: str
) -> float | None:
    ratios = []
    for row in rows:
        bv = results["base"][row][metric]
        hv = results["head"][row][metric]
        if bv > 0.0 and hv > 0.0:
            ratios.append(hv / bv)
    if not ratios:
        return None
    return math.exp(sum(math.log(r) for r in ratios) / len(ratios))


def format_ab_table(
    rows: list[str],
    results: dict[str, dict[str, dict[str, float]]],
    base_n: int,
    base_rev: str,
    head_rev: str,
    only_base: list[str] | None = None,
    only_head: list[str] | None = None,
) -> str:
    lines = [
        "## Callgrind per-iteration instructions & cache misses (base vs head)",
        "",
        f"- base `{base_rev}`, head `{head_rev}`",
        f"- iterations: `{base_n}`, `{2 * base_n}`, `{3 * base_n}` "
        f"(linear tolerance: `{LINEARITY_TOLERANCE:.1%}` on `Ir`)",
        "- cache model: `I1=32768,8,64`, `D1=32768,8,64`, `LL=262144,8,64` "
        "(`valgrind --tool=callgrind --cache-sim=yes --branch-sim=yes`)",
    ]
    gm_parts = []
    for ev in ("Ir", "D1mr", "DLmr"):
        gm = geomean_ratio(rows, results, ev)
        if gm is not None:
            gm_parts.append(f"`{ev}` {gm:.3f} ({gm - 1:+.1%})")
    if gm_parts:
        lines.append("- geometric mean head/base: " + ", ".join(gm_parts))
    if only_base:
        lines.append("- only base declared: " + ", ".join(f"`{r}`" for r in only_base))
    if only_head:
        lines.append("- only head declared: " + ", ".join(f"`{r}`" for r in only_head))

    lines.extend(
        [
            "",
            "| row | base Ir | head Ir | Ir % | base D1mr | head D1mr | D1mr % | "
            "base DLmr | head DLmr | DLmr % | base Bc | head Bc | Bc % | "
            "base Bcm | head Bcm | Bcm % |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
    )
    for row in rows:
        b = results["base"][row]
        h = results["head"][row]
        cells = [f"`{row}`"]
        for ev in DISPLAY_METRICS:
            bv = b[ev]
            hv = h[ev]
            cells.extend([f"{bv:,.1f}", f"{hv:,.1f}", pct_str(bv, hv)])
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines) + "\n"


def format_head_only_table(
    rows: list[str],
    head_results: dict[str, dict[str, float]],
    base_n: int,
    base_rev: str,
    head_rev: str,
) -> str:
    lines = [
        "## Callgrind per-iteration instructions & cache misses (head-only baseline)",
        "",
        f"- base `{base_rev}`, head `{head_rev}`",
        f"- iterations: `{base_n}`, `{2 * base_n}`, `{3 * base_n}`",
        "- cache model: `I1=32768,8,64`, `D1=32768,8,64`, `LL=262144,8,64`",
        "",
        "| row | Ir | D1mr | DLmr | Bc | Bcm |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for row in rows:
        h = head_results[row]
        cells = [f"`{row}`"] + [f"{h[ev]:,.1f}" for ev in DISPLAY_METRICS]
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines) + "\n"


def git_rev_parse(tree: str, rev: str = "HEAD") -> str:
    proc = subprocess.run(
        ["git", "-C", tree, "rev-parse", "--short=12", rev],
        capture_output=True,
        text=True,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        return proc.stdout.strip()
    return rev


def run_ab_icount(
    head_tree: str,
    work_dir: str,
    rustflags: str | None,
    base_n: int,
    base_tree: str | None = None,
    base_rev: str | None = None,
    row_filter: str | None = None,
) -> str:
    if not shutil.which("valgrind"):
        die("`valgrind` is not on PATH; install it before running `ci/ab_icount.py`")

    head_tree = os.path.abspath(head_tree)
    work_dir = os.path.abspath(work_dir)
    if not os.path.isfile(os.path.join(head_tree, "Cargo.toml")):
        die(f"head tree `{head_tree}` does not contain a `Cargo.toml` manifest")

    os.makedirs(work_dir, exist_ok=True)
    cg_dir = os.path.join(work_dir, "callgrind")
    os.makedirs(cg_dir, exist_ok=True)

    created_worktree = False
    if base_tree is not None:
        base_tree = os.path.abspath(base_tree)
        if not os.path.isfile(os.path.join(base_tree, "Cargo.toml")):
            die(f"base tree `{base_tree}` does not exist or lacks `Cargo.toml`")
    else:
        if not base_rev:
            die("either `--base-tree` or `--base-rev` must be provided")
        base_tree = os.path.join(work_dir, "base")
        if os.path.exists(base_tree):
            die(
                f"base worktree path `{base_tree}` already exists; "
                "pass a fresh `--work-dir` to avoid clobbering existing files"
            )
        proc = subprocess.run(
            ["git", "-C", head_tree, "worktree", "add", "--detach", base_tree, base_rev],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            die(f"failed to checkout base `{base_rev}`: {proc.stderr.strip()}")
        created_worktree = True

    try:
        head_rev_short = git_rev_parse(head_tree)
        base_rev_short = git_rev_parse(base_tree) if not base_rev else base_rev[:12]
        host_triple = detect_host_triple()

        if not has_icount_bench(head_tree):
            die(f"head tree `{head_tree}` does not declare bench target `icount` in package `skl`")

        # Keep target-base/target-head and harness-base/harness-head equal length.
        if has_icount_bench(base_tree):
            base_bin = build_icount_target(
                base_tree,
                os.path.join(work_dir, "target-base"),
                host_triple,
                rustflags,
                is_harness=False,
            )
            head_bin = build_icount_target(
                head_tree,
                os.path.join(work_dir, "target-head"),
                host_triple,
                rustflags,
                is_harness=False,
            )
        else:
            print(
                f"ab_icount: base `{base_rev_short}` predates `icount`; "
                "staging identical harness crates for base and head",
                file=sys.stderr,
            )
            harness_base = os.path.join(work_dir, "harness-base")
            harness_head = os.path.join(work_dir, "harness-head")
            stage_icount_harness(head_tree, harness_base, base_tree)
            stage_icount_harness(head_tree, harness_head, head_tree)
            base_bin = build_icount_target(
                harness_base,
                os.path.join(work_dir, "target-base"),
                host_triple,
                rustflags,
                is_harness=True,
            )
            head_bin = build_icount_target(
                harness_head,
                os.path.join(work_dir, "target-head"),
                host_triple,
                rustflags,
                is_harness=True,
            )

        verify_binary(base_bin, "base")
        verify_binary(head_bin, "head")

        base_rows = list_rows(base_bin, "base")
        head_rows = list_rows(head_bin, "head")
        base_set = set(base_rows)
        head_set = set(head_rows)
        common = [r for r in head_rows if r in base_set]
        only_base = [r for r in base_rows if r not in head_set]
        only_head = [r for r in head_rows if r not in base_set]
        if not common and not only_head:
            die(f"base and head listed no runnable rows: {base_rows} vs {head_rows}")

        try:
            common_filtered, only_head_filtered = filter_row_sets(
                common, only_head, row_filter
            )
        except ValueError as err:
            die(str(err))

        sections: list[str] = []
        if common_filtered:
            results: dict[str, dict[str, dict[str, float]]] = {"base": {}, "head": {}}
            for idx, row in enumerate(common_filtered):
                for side, binary in (("base", base_bin), ("head", head_bin)):
                    results[side][row] = run_callgrind_row(
                        side, binary, row, idx, base_n, cg_dir
                    )
            sections.append(
                format_ab_table(
                    common_filtered,
                    results,
                    base_n,
                    base_rev_short,
                    head_rev_short,
                    only_base=only_base,
                    only_head=only_head,
                )
            )

        if only_head_filtered:
            head_only_results: dict[str, dict[str, float]] = {}
            offset = len(common_filtered)
            for idx, row in enumerate(only_head_filtered):
                head_only_results[row] = run_callgrind_row(
                    "head", head_bin, row, offset + idx, base_n, cg_dir
                )
            sections.append(
                format_head_only_table(
                    only_head_filtered,
                    head_only_results,
                    base_n,
                    base_rev_short,
                    head_rev_short,
                )
            )

        return "\n".join(sections)
    finally:
        if created_worktree and base_tree and os.path.exists(base_tree):
            subprocess.run(
                ["git", "-C", head_tree, "worktree", "remove", "--force", base_tree],
                capture_output=True,
                text=True,
            )


def selftest() -> int:
    """Test synthetic Callgrind files for valid parsing, tables, and required refusals."""
    failures: list[str] = []

    def expect(label: str, ok: bool, detail: str = "") -> None:
        print(f"  {'ok' if ok else 'FAILED'}: {label}")
        if not ok:
            failures.append(label)
            if detail:
                print(f"    {detail}")

    def write_cg(path: str, events: str, totals: tuple[int, ...] | None) -> None:
        parts = ["# callgrind format", f"events: {events}"]
        if totals is not None:
            parts.append("totals: " + " ".join(str(x) for x in totals))
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("\n".join(parts) + "\n")

    root = tempfile.mkdtemp(prefix="ab-icount-selftest-")
    try:
        ev = "Ir Dr Dw I1mr D1mr D1mw ILmr DLmr DLmw Bc Bcm Bi Bim"
        row = "rand_insert"
        base_n = 10
        results: dict[str, dict[str, dict[str, float]]] = {"base": {}, "head": {}}
        for side, per_iter in (
            ("base", (10000, 3000, 1500, 5, 400, 100, 1, 80, 20, 2000, 100, 10, 2)),
            ("head", (7500, 2200, 1200, 4, 300, 80, 1, 60, 15, 1600, 75, 8, 1)),
        ):
            totals_by_n: dict[int, dict[str, int]] = {}
            for mult in (1, 2, 3):
                n = mult * base_n
                p = os.path.join(root, f"ok_{side}_{n}.out")
                vals = tuple(500 + n * x for x in per_iter)
                write_cg(p, ev, vals)
                totals_by_n[n] = parse_callgrind_totals(p)
            results[side][row] = compute_per_iter(side, row, base_n, totals_by_n)

        ab_table = format_ab_table([row], results, base_n, "aaaaaaa", "bbbbbbb")
        expect(
            "valid paired totals render A/B table with Ir/D1mr/DLmr deltas",
            "| `rand_insert` | 10,000.0 | 7,500.0 | -25.00% | 400.0 | 300.0 | -25.00% | 80.0 | 60.0 | -25.00% |"
            in ab_table
            and "`Ir` 0.750 (-25.0%)" in ab_table,
            ab_table,
        )

        head_table = format_head_only_table([row], results["head"], base_n, "aaaaaaa", "bbbbbbb")
        expect(
            "head-only baseline table renders all display metrics",
            "head-only baseline" in head_table
            and "| `rand_insert` | 7,500.0 | 300.0 | 60.0 | 1,600.0 | 75.0 |" in head_table,
            head_table,
        )

        # Joint filtering across `common` and `only_head`.
        c_only, h_only = filter_row_sets(
            ["seq_insert", "rand_insert"],
            ["writer_seq_insert", "freelist_overwrite_churn"],
            "writer_",
        )
        expect(
            "filter matching only head-only rows succeeds without failing on empty common",
            c_only == [] and h_only == ["writer_seq_insert"],
            f"got common={c_only}, only_head={h_only}",
        )
        c_both, h_both = filter_row_sets(
            ["seq_insert", "rand_insert"],
            ["writer_seq_insert", "freelist_overwrite_churn"],
            "seq_insert",
        )
        expect(
            "filter matching both common and head-only rows preserves both sets",
            c_both == ["seq_insert"] and h_both == ["writer_seq_insert"],
            f"got common={c_both}, only_head={h_both}",
        )
        try:
            filter_row_sets(["seq_insert"], ["writer_seq_insert"], "does_not_exist")
            expect("filter matching zero rows fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("filter matching zero rows fails", "matched zero icount rows" in str(err), str(err))

        # Missing `totals:` line must fail.
        missing_totals = os.path.join(root, "missing_totals.out")
        write_cg(missing_totals, ev, None)
        try:
            parse_callgrind_totals(missing_totals)
            expect("missing totals: line fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("missing totals: line fails", "totals:" in str(err), str(err))

        # Missing cache-miss event (`DLmr`) must fail.
        missing_dlmr = os.path.join(root, "missing_dlmr.out")
        write_cg(missing_dlmr, "Ir Dr Dw D1mr D1mw DLmw Bc Bcm", (1000, 100, 50, 10, 5, 2, 100, 10))
        try:
            parse_callgrind_totals(missing_dlmr)
            expect("missing DLmr event fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("missing DLmr event fails", "DLmr" in str(err), str(err))

        # Duplicate event names must fail.
        dup_events = os.path.join(root, "dup_events.out")
        write_cg(dup_events, ev + " Ir", (1,) * 14)
        try:
            parse_callgrind_totals(dup_events)
            expect("duplicate event names fail", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("duplicate event names fail", "duplicate event" in str(err), str(err))

        # Negative totals must fail.
        neg_totals = os.path.join(root, "neg_totals.out")
        write_cg(neg_totals, ev, (1000, 100, 50, 1, -10, 5, 0, 2, 1, 100, 10, 1, 0))
        try:
            parse_callgrind_totals(neg_totals)
            expect("negative totals fail", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("negative totals fail", "negative count" in str(err), str(err))

        # Non-linear Ir totals (> 10% tolerance) must fail.
        nonlin_ir = {
            10: {k: 100 for k in REQUIRED_EVENTS} | {"Ir": 10000},
            20: {k: 200 for k in REQUIRED_EVENTS} | {"Ir": 20000},
            30: {k: 300 for k in REQUIRED_EVENTS} | {"Ir": 32000},
        }
        try:
            compute_per_iter("head", row, 10, nonlin_ir)
            expect("non-linear Ir fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("non-linear Ir fails", "non-linear Ir" in str(err), str(err))

        # Non-monotonic Ir totals must fail.
        nonmono_ir = {
            10: {k: 100 for k in REQUIRED_EVENTS} | {"Ir": 20000},
            20: {k: 200 for k in REQUIRED_EVENTS} | {"Ir": 15000},
            30: {k: 300 for k in REQUIRED_EVENTS} | {"Ir": 30000},
        }
        try:
            compute_per_iter("head", row, 10, nonmono_ir)
            expect("non-monotonic Ir fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("non-monotonic Ir fails", "non-monotonic Ir" in str(err), str(err))

        # Tiny startup DLmr jitter (within MISS_NOISE_SLACK) clamps to 0.0.
        dlmr_jitter = {
            10: {k: 100 for k in REQUIRED_EVENTS} | {"Ir": 10000, "DLmr": 1702},
            20: {k: 200 for k in REQUIRED_EVENTS} | {"Ir": 20000, "DLmr": 1702},
            30: {k: 300 for k in REQUIRED_EVENTS} | {"Ir": 30000, "DLmr": 1701},
        }
        jitter_res = compute_per_iter("base", row, 10, dlmr_jitter)
        expect("tiny DLmr startup jitter clamps to 0.0", jitter_res["DLmr"] == 0.0, str(jitter_res))

        # Large negative DLmr slope (> MISS_NOISE_SLACK) must still fail.
        dlmr_neg = {
            10: {k: 100 for k in REQUIRED_EVENTS} | {"Ir": 10000, "DLmr": 1700},
            20: {k: 200 for k in REQUIRED_EVENTS} | {"Ir": 20000, "DLmr": 1650},
            30: {k: 300 for k in REQUIRED_EVENTS} | {"Ir": 30000, "DLmr": 1600},
        }
        try:
            compute_per_iter("base", row, 10, dlmr_neg)
            expect("large negative DLmr slope fails", False, "unexpectedly succeeded")
        except ValueError as err:
            expect("large negative DLmr slope fails", "negative slope on DLmr" in str(err), str(err))
    finally:
        shutil.rmtree(root, ignore_errors=True)

    print("selftest:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--base-tree")
    parser.add_argument("--base-rev")
    parser.add_argument("--head-tree")
    parser.add_argument("--work-dir")
    parser.add_argument("--rustflags")
    parser.add_argument("--base-n", type=int, default=10)
    parser.add_argument("--filter", default="")
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not args.head_tree or not (args.base_tree or args.base_rev):
        parser.error("--head-tree and either --base-tree or --base-rev are required")
    if args.base_n <= 0:
        parser.error("--base-n must be positive")

    if args.work_dir:
        out = run_ab_icount(
            args.head_tree,
            args.work_dir,
            args.rustflags,
            args.base_n,
            base_tree=args.base_tree,
            base_rev=args.base_rev,
            row_filter=args.filter or None,
        )
    else:
        tmp = tempfile.mkdtemp(prefix="ab-icount-")
        try:
            out = run_ab_icount(
                args.head_tree,
                tmp,
                args.rustflags,
                args.base_n,
                base_tree=args.base_tree,
                base_rev=args.base_rev,
                row_filter=args.filter or None,
            )
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
