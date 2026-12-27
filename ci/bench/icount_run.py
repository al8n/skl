#!/usr/bin/env python3
"""Deterministic Valgrind Callgrind + zero-noise allocation regression runner.

Builds the `icount` bench target for `base` and `head` on one machine with one
shared `Cargo.lock`, single codegen unit (`CARGO_PROFILE_BENCH_CODEGEN_UNITS=1`),
and target-scoped 64-byte function alignment (`-C llvm-args=-align-all-functions=6`).

Captures BOTH:
  1. Valgrind Callgrind (`Ir`, `Dr`, `Dw`, `D1mr`, `DLmr`, `Bc`, `Bcm`) via
     two-point iteration differencing (`k1`, `k2`), cancelling fixed startup cost.
  2. Exact, zero-noise allocation metrics (`alloc_count`, `alloc_bytes`,
     `peak_bytes`) via the counting global allocator in `benches/icount.rs`,
     run twice per side to prove byte-exact reproducibility.

On `--self` (or automatic `--self` fallback when `base` predates `icount`),
builds two independent copies of `HEAD` and verifies exact `+0.000% Ir` and
`0` allocation delta on every case.

Python 3.9+ standard library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

CALLGRIND_METRICS = ("Ir", "Dr", "Dw", "D1mr", "DLmr", "Bc", "Bcm")
# Exact execution counters must be strictly monotonic as k grows from k1 to k2.
MONOTONIC_METRICS = ("Ir", "Dr", "Dw", "Bc")
# Simulated cache/branch miss counters can show small teardown-state aliasing
# between k1 and k2 when a case has ~0 misses/iter; allow bounded slack and
# reject larger drops as corrupted dumps.
SIMULATED_MISS_METRICS = ("D1mr", "DLmr", "Bcm")
MISS_MONOTONIC_SLACK = 256
ALLOC_METRICS = ("alloc_count", "alloc_bytes", "peak_bytes")

# Fixed cache geometry ensures reproducible D1mr/DLmr on both x86_64 and aarch64
# (ARM64 Linux runners often omit CPUID cache geometry auto-detection).
CALLGRIND_ARGS = (
    "--tool=callgrind",
    "--cache-sim=yes",
    "--I1=32768,8,64",
    "--D1=32768,8,64",
    "--LL=262144,8,64",
    "--branch-sim=yes",
    "--collect-systime=no",
)

# Emulate LL/SC on aarch64 so host exclusive-monitor interference never adds
# spurious retry instructions to Callgrind counts.
HOST_OPTIONS = (
    ["--sim-hints=fallback-llsc"]
    if platform.machine() in ("aarch64", "arm64")
    else []
)

# Maximum allowed discrepancy between Callgrind's `summary:` and `totals:` lines
# on any event before treating the dump as damaged or truncated.
TOTALS_SLACK = 64

DEFAULT_K1 = 100
DEFAULT_K2 = 200
DEFAULT_MAX_IR_REGRESSION_PCT = 2.0
DEFAULT_MAX_ALLOC_COUNT_DELTA = 0


class IcountError(ValueError):
    """Raised on malformed Callgrind/alloc outputs or invalid inputs."""


def die(message: str) -> None:
    print(f"::error::icount_run: {message}", file=sys.stderr)
    sys.exit(1)


def parse_bool_env(raw: str | None, default: bool) -> bool:
    if raw is None or raw == "":
        return default
    lowered = raw.strip().lower()
    if lowered in ("1", "true", "yes", "on"):
        return True
    if lowered in ("0", "false", "no", "off"):
        return False
    raise IcountError(f"invalid boolean value: `{raw}`")


def parse_callgrind(path: str) -> dict[str, int]:
    """Parse `events:`, `summary:`, and `totals:` from one Callgrind output file."""
    events: list[str] | None = None
    summary_lines: list[list[int]] = []
    totals_lines: list[list[int]] = []

    with open(path, encoding="utf-8", errors="replace") as handle:
        for line in handle:
            if line.startswith("events:"):
                if events is not None:
                    raise IcountError(f"`{path}` has more than one `events:` line")
                events = line.split(":", 1)[1].split()
            elif line.startswith("summary:"):
                try:
                    vals = [int(tok) for tok in line.split(":", 1)[1].split()]
                except ValueError as err:
                    raise IcountError(f"non-integer token in `summary:` of `{path}`: {err}") from err
                summary_lines.append(vals)
            elif line.startswith("totals:"):
                try:
                    vals = [int(tok) for tok in line.split(":", 1)[1].split()]
                except ValueError as err:
                    raise IcountError(f"non-integer token in `totals:` of `{path}`: {err}") from err
                totals_lines.append(vals)

    if events is None:
        raise IcountError(f"`{path}` has no `events:` line")
    if len(set(events)) != len(events):
        raise IcountError(f"`{path}` `events:` contains duplicates: {' '.join(events)}")
    missing = [ev for ev in CALLGRIND_METRICS if ev not in events]
    if missing:
        raise IcountError(
            f"`{path}` `events:` missing required metric(s): {', '.join(missing)} "
            f"(got: {' '.join(events)})"
        )
    if len(totals_lines) != 1:
        raise IcountError(
            f"`{path}` has {len(totals_lines)} `totals:` lines, expected 1 "
            "(missing `totals:` indicates a truncated dump)"
        )
    if len(summary_lines) > 1:
        raise IcountError(f"`{path}` has {len(summary_lines)} `summary:` lines, expected at most 1")

    def decode(label: str, vals: list[int]) -> dict[str, int]:
        if not vals:
            raise IcountError(f"`{path}` has an empty `{label}:` line")
        if any(v < 0 for v in vals):
            raise IcountError(f"`{path}` `{label}:` contains a negative count: {vals}")
        if len(vals) > len(events):
            raise IcountError(
                f"`{path}` `{label}:` has {len(vals)} values for {len(events)} events"
            )
        padded = vals + [0] * (len(events) - len(vals))
        return dict(zip(events, padded))

    totals = decode("totals", totals_lines[0])
    chosen = totals
    if summary_lines:
        summary = decode("summary", summary_lines[0])
        apart = {
            ev: totals[ev] - summary[ev]
            for ev in events
            if abs(totals[ev] - summary[ev]) > TOTALS_SLACK
        }
        if apart:
            raise IcountError(
                f"`{path}` `totals:` diverges from `summary:` past slack {TOTALS_SLACK}: {apart}"
            )
        chosen = summary

    if chosen["Bcm"] > chosen["Bc"]:
        raise IcountError(f"`{path}` has Bcm ({chosen['Bcm']}) > Bc ({chosen['Bc']})")
    return chosen


def diff_two_point(
    side: str,
    case: str,
    k1: int,
    k2: int,
    totals_k1: dict[str, int],
    totals_k2: dict[str, int],
) -> dict[str, float]:
    """Compute per-iteration counts via `(totals(k2) - totals(k1)) / (k2 - k1)`."""
    if k1 <= 0 or k2 <= k1:
        raise IcountError(f"invalid k1/k2 pair ({k1}, {k2}): require 0 < k1 < k2")
    ir_diff = totals_k2["Ir"] - totals_k1["Ir"]
    if ir_diff <= 0:
        raise IcountError(
            f"non-positive Ir growth for `{side}` `{case}`: "
            f"Ir({k1})={totals_k1['Ir']}, Ir({k2})={totals_k2['Ir']}"
        )
    for ev in MONOTONIC_METRICS:
        if totals_k2[ev] < totals_k1[ev]:
            raise IcountError(
                f"non-monotonic {ev} for `{side}` `{case}`: "
                f"{ev}({k1})={totals_k1[ev]}, {ev}({k2})={totals_k2[ev]}"
            )
    for ev in SIMULATED_MISS_METRICS:
        if totals_k2[ev] + MISS_MONOTONIC_SLACK < totals_k1[ev]:
            raise IcountError(
                f"non-monotonic {ev} beyond teardown slack ({MISS_MONOTONIC_SLACK}) "
                f"for `{side}` `{case}`: {ev}({k1})={totals_k1[ev]}, {ev}({k2})={totals_k2[ev]}"
            )
    span = float(k2 - k1)
    out: dict[str, float] = {}
    for ev in CALLGRIND_METRICS:
        delta = totals_k2[ev] - totals_k1[ev]
        if ev in SIMULATED_MISS_METRICS and delta < 0:
            delta = 0
        out[ev] = delta / span
    return out


def parse_alloc_json(text: str, context: str) -> dict[str, dict[str, int]]:
    """Parse JSON emitted by `icount --alloc`."""
    try:
        doc = json.loads(text)
    except ValueError as err:
        raise IcountError(f"invalid JSON from {context}: {err}") from err
    if not isinstance(doc, dict) or not isinstance(doc.get("cases"), dict) or not doc["cases"]:
        raise IcountError(f"{context} must contain a non-empty `cases` object")
    out: dict[str, dict[str, int]] = {}
    for case_name, entry in doc["cases"].items():
        if not isinstance(case_name, str) or not case_name.strip():
            raise IcountError(f"{context} contains invalid case name `{case_name!r}`")
        if not isinstance(entry, dict):
            raise IcountError(f"{context} case `{case_name}` must be an object")
        parsed: dict[str, int] = {}
        for key in ALLOC_METRICS:
            val = entry.get(key)
            if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                raise IcountError(
                    f"{context} case `{case_name}` invalid `{key}`: {val!r}"
                )
            parsed[key] = val
        if parsed["peak_bytes"] > parsed["alloc_bytes"]:
            raise IcountError(
                f"{context} case `{case_name}` has peak_bytes ({parsed['peak_bytes']}) "
                f"> alloc_bytes ({parsed['alloc_bytes']})"
            )
        out[case_name] = parsed
    return out


def evaluate_results(
    cases: list[str],
    cg_base: dict[str, dict[str, float]],
    cg_head: dict[str, dict[str, float]],
    alloc_base: dict[str, dict[str, int]],
    alloc_head: dict[str, dict[str, int]],
    *,
    self_mode: bool,
    max_ir_regression_pct: float,
    max_alloc_count_delta: int,
    enforce_gate: bool,
    exact_ir: bool = False,
) -> dict[str, Any]:
    """Compare base vs head metrics and apply regression or `--self` zero-drift gates."""
    rows: list[dict[str, Any]] = []
    ir_ratios: list[float] = []
    failures: list[str] = []

    for case in cases:
        b_cg = cg_base[case]
        h_cg = cg_head[case]
        b_al = alloc_base[case]
        h_al = alloc_head[case]

        b_ir = b_cg["Ir"]
        h_ir = h_cg["Ir"]
        ir_delta = h_ir - b_ir
        ir_delta_pct = (ir_delta / b_ir) * 100.0 if b_ir > 0.0 else 0.0
        ir_ratio = h_ir / b_ir if b_ir > 0.0 else 1.0
        ir_ratios.append(ir_ratio)

        d_alloc_count = h_al["alloc_count"] - b_al["alloc_count"]
        d_alloc_bytes = h_al["alloc_bytes"] - b_al["alloc_bytes"]
        d_peak_bytes = h_al["peak_bytes"] - b_al["peak_bytes"]

        reasons: list[str] = []
        if self_mode:
            if h_ir != b_ir:
                reasons.append(f"self Ir drift {ir_delta:+.3f} ({ir_delta_pct:+.3f}%) != 0.000%")
            if d_alloc_count != 0 or d_alloc_bytes != 0 or d_peak_bytes != 0:
                reasons.append(
                    f"self alloc drift ({d_alloc_count:+d} allocs, "
                    f"{d_alloc_bytes:+d} B, {d_peak_bytes:+d} peak B)"
                )
        else:
            if exact_ir and ir_delta != 0:
                reasons.append(f"Ir delta {ir_delta:+.3f} != 0")
            elif not exact_ir and ir_delta_pct > max_ir_regression_pct:
                reasons.append(
                    f"Ir {ir_delta_pct:+.3f}% > +{max_ir_regression_pct:.2f}% limit"
                )
            if d_alloc_count > max_alloc_count_delta:
                reasons.append(
                    f"alloc_count {d_alloc_count:+d} > +{max_alloc_count_delta:d} limit"
                )

        if reasons:
            status = "FAIL" if enforce_gate else "WARN"
            failures.append(f"{case}: {'; '.join(reasons)}")
        else:
            status = "PASS"

        rows.append(
            {
                "case": case,
                "callgrind": {
                    "base": b_cg,
                    "head": h_cg,
                    "delta": {ev: h_cg[ev] - b_cg[ev] for ev in CALLGRIND_METRICS},
                    "ir_ratio": ir_ratio,
                    "ir_delta_pct": ir_delta_pct,
                },
                "alloc": {
                    "base": b_al,
                    "head": h_al,
                    "delta": {
                        "alloc_count": d_alloc_count,
                        "alloc_bytes": d_alloc_bytes,
                        "peak_bytes": d_peak_bytes,
                    },
                },
                "status": status,
                "reasons": reasons,
            }
        )

    geomean_ir = math.exp(sum(math.log(r) for r in ir_ratios) / len(ir_ratios)) if ir_ratios else 1.0
    overall = "PASS" if not failures else ("FAIL" if enforce_gate else "WARN")

    return {
        "overall": overall,
        "passed": len(failures) == 0 or not enforce_gate,
        "failures": failures,
        "summary": {
            "cases": len(rows),
            "geomean_ir_ratio": geomean_ir,
            "failed_cases": len(failures),
        },
        "rows": rows,
    }


def md_escape(text: str) -> str:
    """Escape GFM table cell delimiters and normalize newlines."""
    return text.replace("\r", " ").replace("\n", " ").replace("|", "\\|")


def render_markdown(doc: dict[str, Any]) -> str:
    meta = doc["meta"]
    eval_res = doc["evaluation"]
    rows = eval_res["rows"]
    mode = meta["mode"]
    label = meta.get("label") or meta["host"]["arch"]

    if mode == "self":
        title = f"## Deterministic icount & allocation floor (`--self`, {label})"
    elif mode == "self-fallback":
        title = f"## Deterministic icount & allocation floor (`--self` fallback, {label})"
    else:
        title = f"## Deterministic icount & allocation gate (base vs head, {label})"

    lines = [title, ""]
    if meta.get("fallback_reason"):
        lines.append(f"- fallback: {meta['fallback_reason']}")
    lines.append(f"- base `{meta['base_rev'][:12]}`, head `{meta['head_rev'][:12]}`")
    host = meta["host"]
    lines.append(
        f"- host: `{host['cpu']}` (`{host['arch']}`, `{host['os']}`), `{host['valgrind']}`"
    )
    lines.append(
        f"- two-point Callgrind differencing: `k1 = {meta['k1']}`, `k2 = {meta['k2']}` "
        f"(span `{meta['k2'] - meta['k1']}` iterations)"
    )
    gate = meta["gate"]
    if meta["self_mode"]:
        lines.append(
            f"- gate (`--self`): require exact `+0.000% Ir` and `0` alloc delta "
            f"(enforced=`{str(gate['enforce_gate']).lower()}`) -> **{eval_res['overall']}**"
        )
    elif gate.get("exact_ir", False):
        lines.append(
            f"- gate: exact `Ir` equality, `dAllocs <= +{gate['max_alloc_count_delta']}` "
            f"-> **{eval_res['overall']}**"
        )
    else:
        lines.append(
            f"- gate: `Ir <= +{gate['max_ir_regression_pct']:.2f}%`, "
            f"`dAllocs <= +{gate['max_alloc_count_delta']}` "
            f"(enforced=`{str(gate['enforce_gate']).lower()}`) -> **{eval_res['overall']}**"
        )
    lines.append(
        f"- {eval_res['summary']['cases']} case(s); geometric mean `head Ir / base Ir`: "
        f"`{eval_res['summary']['geomean_ir_ratio']:.4f}`"
    )
    if meta.get("only_base"):
        lines.append("- only base declared: " + ", ".join(f"`{c}`" for c in meta["only_base"]))

    lines += [
        "",
        "### Valgrind Callgrind (per iteration, `k2 - k1`)",
        "",
        "| case | base Ir | head Ir | dIr | Ir % | dDr | dDw | dD1mr | dDLmr | dBc | dBcm | status |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|",
    ]
    for row in rows:
        cg = row["callgrind"]
        b, h, d = cg["base"], cg["head"], cg["delta"]
        case_md = md_escape(row["case"])
        lines.append(
            f"| `{case_md}` | {b['Ir']:,.1f} | {h['Ir']:,.1f} | {d['Ir']:+,.1f} | "
            f"{cg['ir_delta_pct']:+.3f}% | {d['Dr']:+,.1f} | {d['Dw']:+,.1f} | "
            f"{d['D1mr']:+,.1f} | {d['DLmr']:+,.1f} | {d['Bc']:+,.1f} | {d['Bcm']:+,.1f} | "
            f"**{row['status']}** |"
        )

    lines += [
        "",
        "<details>",
        "<summary>Full Callgrind base/head breakdown (Ir, Dr, Dw, D1mr, DLmr, Bc, Bcm)</summary>",
        "",
        "| case | base Dr | head Dr | base Dw | head Dw | base D1mr | head D1mr | "
        "base DLmr | head DLmr | base Bc | head Bc | base Bcm | head Bcm |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for row in rows:
        b = row["callgrind"]["base"]
        h = row["callgrind"]["head"]
        case_md = md_escape(row["case"])
        lines.append(
            f"| `{case_md}` | {b['Dr']:,.1f} | {h['Dr']:,.1f} | "
            f"{b['Dw']:,.1f} | {h['Dw']:,.1f} | {b['D1mr']:,.1f} | {h['D1mr']:,.1f} | "
            f"{b['DLmr']:,.1f} | {h['DLmr']:,.1f} | {b['Bc']:,.1f} | {h['Bc']:,.1f} | "
            f"{b['Bcm']:,.1f} | {h['Bcm']:,.1f} |"
        )
    lines += ["", "</details>", ""]

    head_only = doc.get("head_only", [])
    if head_only:
        lines += [
            "### Cases that only head has (no gate)",
            "",
            "| case | Ir | Dr | Dw | D1mr | DLmr | Bc | Bcm | allocs | bytes | peak |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for row in head_only:
            h, a = row["callgrind"], row["alloc"]
            lines.append(
                f"| `{md_escape(row['case'])}` | {h['Ir']:,.1f} | {h['Dr']:,.1f} | {h['Dw']:,.1f} | "
                f"{h['D1mr']:,.1f} | {h['DLmr']:,.1f} | {h['Bc']:,.1f} | {h['Bcm']:,.1f} | "
                f"{a['alloc_count']:,} | {a['alloc_bytes']:,} | {a['peak_bytes']:,} |"
            )
        lines.append("")

    lines += [
        "### Zero-noise Allocation Counts (counting global allocator)",
        "",
        "| case | base allocs | head allocs | dAllocs | base bytes | head bytes | dBytes | "
        "base peak | head peak | dPeak | status |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|",
    ]
    for row in rows:
        al = row["alloc"]
        b, h, d = al["base"], al["head"], al["delta"]
        case_md = md_escape(row["case"])
        lines.append(
            f"| `{case_md}` | {b['alloc_count']:,} | {h['alloc_count']:,} | "
            f"{d['alloc_count']:+,} | {b['alloc_bytes']:,} | {h['alloc_bytes']:,} | "
            f"{d['alloc_bytes']:+,} | {b['peak_bytes']:,} | {h['peak_bytes']:,} | "
            f"{d['peak_bytes']:+,} | **{row['status']}** |"
        )

    if eval_res["failures"]:
        lines += ["", "### Gate Violations", ""]
        for item in eval_res["failures"]:
            lines.append(f"- {item}")

    return "\n".join(lines) + "\n"


CSV_HEADER = [
    "label",
    "arch",
    "mode",
    "case",
    "status",
    "base_ir",
    "head_ir",
    "delta_ir",
    "ir_delta_pct",
    "base_dr",
    "head_dr",
    "base_dw",
    "head_dw",
    "base_d1mr",
    "head_d1mr",
    "base_dlmr",
    "head_dlmr",
    "base_bc",
    "head_bc",
    "base_bcm",
    "head_bcm",
    "base_alloc_count",
    "head_alloc_count",
    "delta_alloc_count",
    "base_alloc_bytes",
    "head_alloc_bytes",
    "delta_alloc_bytes",
    "base_peak_bytes",
    "head_peak_bytes",
    "delta_peak_bytes",
]


def write_csv(path: str, doc: dict[str, Any]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    meta = doc["meta"]
    label = meta.get("label") or meta["host"]["arch"]
    arch = meta["host"]["arch"]
    mode = meta["mode"]
    with open(path, "w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle)
        writer.writerow(CSV_HEADER)
        for row in doc["evaluation"]["rows"]:
            cg = row["callgrind"]
            al = row["alloc"]
            b, h, d = cg["base"], cg["head"], cg["delta"]
            ab, ah, ad = al["base"], al["head"], al["delta"]
            writer.writerow(
                [
                    label,
                    arch,
                    mode,
                    row["case"],
                    row["status"],
                    b["Ir"],
                    h["Ir"],
                    d["Ir"],
                    cg["ir_delta_pct"],
                    b["Dr"],
                    h["Dr"],
                    b["Dw"],
                    h["Dw"],
                    b["D1mr"],
                    h["D1mr"],
                    b["DLmr"],
                    h["DLmr"],
                    b["Bc"],
                    h["Bc"],
                    b["Bcm"],
                    h["Bcm"],
                    ab["alloc_count"],
                    ah["alloc_count"],
                    ad["alloc_count"],
                    ab["alloc_bytes"],
                    ah["alloc_bytes"],
                    ad["alloc_bytes"],
                    ab["peak_bytes"],
                    ah["peak_bytes"],
                    ad["peak_bytes"],
                ]
            )


def write_json(path: str, doc: dict[str, Any]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(doc, handle, indent=2)
        handle.write("\n")


def first_cmd_line(cmd: list[str], prefix: str = "") -> str | None:
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not prefix:
            if line:
                return line
        elif line.startswith(prefix):
            val = line[len(prefix):].strip()
            if val and val != "-":
                return val
    return None


def collect_host_facts() -> dict[str, str]:
    cpu = first_cmd_line(["lscpu"], "Model name:")
    if not cpu:
        try:
            with open("/proc/cpuinfo", encoding="utf-8") as handle:
                for line in handle:
                    if line.lower().startswith("model name"):
                        cpu = line.split(":", 1)[1].strip()
                        break
        except OSError:
            pass
    os_name = None
    try:
        with open("/etc/os-release", encoding="utf-8") as handle:
            for line in handle:
                if line.startswith("PRETTY_NAME="):
                    os_name = line.split("=", 1)[1].strip().strip('"')
                    break
    except OSError:
        pass
    vg = first_cmd_line(["valgrind", "--version"]) or "valgrind"
    if HOST_OPTIONS:
        vg = f"{vg} {' '.join(HOST_OPTIONS)}"
    return {
        "cpu": cpu or platform.machine(),
        "arch": platform.machine(),
        "os": os_name or platform.platform(),
        "valgrind": vg,
    }


def detect_host_triple() -> str:
    proc = subprocess.run(["rustc", "-vV"], capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`rustc -vV` failed ({proc.returncode}): {proc.stderr.strip()}")
    for line in proc.stdout.splitlines():
        if line.startswith("host:"):
            triple = line.split(":", 1)[1].strip()
            if triple:
                return triple
    die("could not determine host triple from `rustc -vV`")
    raise AssertionError("unreachable")


def find_icount_package(tree: str, wanted_pkg: str | None) -> str | None:
    """Return package name declaring bench target `icount` in `tree`, or None."""
    manifest = os.path.join(tree, "Cargo.toml")
    if not os.path.isfile(manifest):
        return None
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--manifest-path", manifest],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        die(f"`cargo metadata` failed in `{tree}`: {proc.stderr.strip()}")
    meta = json.loads(proc.stdout)
    for pkg in meta.get("packages") or []:
        if wanted_pkg and pkg.get("name") != wanted_pkg:
            continue
        for target in pkg.get("targets") or []:
            if target.get("name") == "icount" and "bench" in (target.get("kind") or []):
                return str(pkg["name"])
    return None


def resolve_shared_lock(head_tree: str, base_tree: str, repo_root: str, host_triple: str) -> None:
    """Resolve one shared Cargo.lock from head and copy it to base."""
    repo_lock = os.path.join(repo_root, "Cargo.lock")
    head_lock = os.path.join(head_tree, "Cargo.lock")
    if os.path.isfile(repo_lock) and os.path.abspath(head_tree) != os.path.abspath(repo_root):
        shutil.copy2(repo_lock, head_lock)
    elif not os.path.isfile(head_lock):
        proc = subprocess.run(
            ["cargo", "generate-lockfile", "--quiet"],
            cwd=head_tree,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            die(f"`cargo generate-lockfile` failed in head tree: {proc.stderr.strip()}")

    for side_name, tree in (("head", head_tree), ("base", base_tree)):
        if side_name == "base":
            shutil.copy2(head_lock, os.path.join(base_tree, "Cargo.lock"))
        proc = subprocess.run(
            ["cargo", "metadata", "--format-version", "1", "--filter-platform", host_triple],
            cwd=tree,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            die(f"failed to resolve lockfile on {side_name}: {proc.stderr.strip()}")


def build_icount_binary(
    side: str,
    tree: str,
    pkg_name: str,
    target_dir: str,
    host_triple: str,
    extra_rustflags: str,
    features_arg: str,
) -> str:
    """Build bench target `icount` with single-CGU and target-scoped alignment flags."""
    cmd = [
        "cargo",
        "bench",
        "--locked",
        "-p",
        pkg_name,
        "--target",
        host_triple,
        "--bench",
        "icount",
        "--no-run",
        "--message-format=json-render-diagnostics",
    ]
    if features_arg.strip():
        cmd.extend(features_arg.split())

    flags_parts = [p for p in (extra_rustflags.strip(), "-C symbol-mangling-version=v0") if p]
    if " " not in tree:
        flags_parts.append(f"--remap-path-prefix={tree}=/src")
    scoped_flags = " ".join(flags_parts)
    triple_var = "CARGO_TARGET_" + host_triple.upper().replace("-", "_") + "_RUSTFLAGS"

    env = dict(os.environ)
    env.pop("RUSTFLAGS", None)
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env["CARGO_TARGET_DIR"] = target_dir
    env["CARGO_PROFILE_BENCH_CODEGEN_UNITS"] = "1"
    env["CARGO_INCREMENTAL"] = "0"
    env[triple_var] = scoped_flags

    proc = subprocess.run(cmd, cwd=tree, env=env, stdout=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        die(f"build of `{side}` icount failed with exit code {proc.returncode}")

    exe = None
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        if msg.get("reason") != "compiler-artifact":
            continue
        target = msg.get("target") or {}
        if (
            target.get("name") == "icount"
            and "bench" in (target.get("kind") or [])
            and msg.get("executable")
        ):
            exe = str(msg["executable"])

    if not exe or not os.path.isfile(exe):
        die(f"failed to locate compiled `icount` executable for `{side}`")
    return exe


def probe_base_protocol(cmd_prefix: list[str]) -> str | None:
    """Check whether a base `icount` binary speaks the scaffold CLI protocol.

    Returns `None` when compliant, or a short reason string when the binary uses
    an older pre-scaffold CLI (exit code 2 on flags/positional args, missing
    `<case> <iters>` confirmation line, or non-scaffold `--alloc` output) so the
    caller can fall back to `--self`. Raises `IcountError` (fail-closed) on real
    invariant/checksum failures (exit code 1) or crash signals (`< 0` / `>= 128`).
    """
    for flag_args in (["--check"], ["--alloc", "--check"]):
        proc = subprocess.run([*cmd_prefix, *flag_args], capture_output=True, text=True)
        if proc.returncode == 0:
            continue
        if proc.returncode == 2:
            return f"base icount rejected `{' '.join(flag_args)}` with usage exit 2"
        raise IcountError(
            f"`base` `{' '.join(flag_args)}` failed ({proc.returncode}): "
            f"{(proc.stderr or proc.stdout).strip()}"
        )

    list_proc = subprocess.run([*cmd_prefix, "--list"], capture_output=True, text=True)
    if list_proc.returncode == 2:
        return "base icount rejected `--list` with usage exit 2"
    if list_proc.returncode != 0:
        raise IcountError(
            f"`base` `--list` failed ({list_proc.returncode}): "
            f"{(list_proc.stderr or list_proc.stdout).strip()}"
        )
    rows = [ln.strip() for ln in list_proc.stdout.splitlines() if ln.strip()]
    if not rows:
        raise IcountError("`base` `--list` returned zero cases")

    first_case = rows[0]
    pos_proc = subprocess.run([*cmd_prefix, first_case, "000001"], capture_output=True, text=True)
    if pos_proc.returncode == 2:
        return "base icount rejected positional `<case> <iters>` with usage exit 2"
    if pos_proc.returncode != 0:
        raise IcountError(
            f"`base` `{first_case} 000001` failed ({pos_proc.returncode}): "
            f"{(pos_proc.stderr or pos_proc.stdout).strip()}"
        )
    out_lines = [ln.strip() for ln in pos_proc.stdout.splitlines() if ln.strip()]
    parts = out_lines[-1].split() if out_lines else []
    if len(parts) < 2 or parts[0] != first_case or not parts[1].isdigit() or int(parts[1]) != 1:
        return "base icount did not emit `<case> <iters>` confirmation line"

    alloc_proc = subprocess.run([*cmd_prefix, "--alloc"], capture_output=True, text=True)
    if alloc_proc.returncode == 2:
        return "base icount rejected `--alloc` with usage exit 2"
    if alloc_proc.returncode != 0:
        raise IcountError(
            f"`base` `--alloc` failed ({alloc_proc.returncode}): "
            f"{(alloc_proc.stderr or alloc_proc.stdout).strip()}"
        )
    try:
        parse_alloc_json(alloc_proc.stdout, "`base` `--alloc` probe")
    except IcountError:
        return "base icount `--alloc` output does not match scaffold JSON schema"

    return None


def run_check_and_list(binary: str, side: str) -> list[str]:
    for check_args in (["--check"], ["--alloc", "--check"]):
        proc = subprocess.run([binary, *check_args], capture_output=True, text=True)
        if proc.returncode != 0:
            die(
                f"`{side}` `{' '.join(check_args)}` failed ({proc.returncode}): "
                f"{(proc.stderr or proc.stdout).strip()}"
            )
    proc = subprocess.run([binary, "--list"], capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`{side}` `--list` failed ({proc.returncode}): {proc.stderr.strip()}")
    rows = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if not rows:
        die(f"`{side}` `--list` returned zero cases")
    return rows


def original_case_names(path: str) -> list[str]:
    """Read the original static case list before replacing the benchmark input."""
    with open(path, encoding="utf-8") as handle:
        source = handle.read()
    marker = "const CASES: &[Case] = &["
    if source.count(marker) != 1:
        die("cannot locate the original static icount case list")
    entries, end, _ = source.split(marker, 1)[1].partition("\n  ];")
    if not end:
        die("cannot find the end of the original icount case list")
    pattern = re.compile(
        r'Case\s*\{\s*name:\s*"([a-zA-Z0-9_]+)",\s*'
        r'kind:\s*CaseKind::[a-zA-Z0-9_]+,\s*'
        r'expect_zero_alloc:\s*(?:true|false),\s*\}'
    )
    names = pattern.findall(entries)
    if not names or len(set(names)) != len(names) or re.sub(r"[\s,]", "", pattern.sub("", entries)):
        die("cannot read every original icount case")
    return names


def run_alloc_deterministic(binary: str, side: str) -> dict[str, dict[str, int]]:
    """Run `icount --alloc` twice and verify exact zero-noise reproducibility."""
    readings: list[dict[str, dict[str, int]]] = []
    for attempt in (1, 2):
        proc = subprocess.run([binary, "--alloc"], capture_output=True, text=True)
        if proc.returncode != 0:
            die(
                f"`{side}` `--alloc` (attempt {attempt}) failed ({proc.returncode}): "
                f"{(proc.stderr or proc.stdout).strip()}"
            )
        try:
            readings.append(parse_alloc_json(proc.stdout, f"`{side}` `--alloc` run {attempt}"))
        except IcountError as err:
            die(str(err))
    if readings[0] != readings[1]:
        die(
            f"`{side}` `--alloc` was not deterministic between two runs: "
            f"{readings[0]} vs {readings[1]}"
        )
    return readings[0]


def run_callgrind_case(
    side: str,
    binary: str,
    case: str,
    case_idx: int,
    k1: int,
    k2: int,
    cg_dir: str,
    timeout: float,
) -> dict[str, float]:
    width = max(6, len(str(k2)))
    totals_by_k: dict[int, dict[str, int]] = {}
    for k in (k1, k2):
        k_str = f"{k:0{width}d}"
        out_path = os.path.join(cg_dir, f"cg_{side}_{case_idx:03d}_{k_str}.out")
        cmd = [
            "valgrind",
            *CALLGRIND_ARGS,
            f"--callgrind-out-file={out_path}",
            *HOST_OPTIONS,
            binary,
            case,
            k_str,
        ]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            die(f"valgrind timed out after {timeout:g}s on `{side}` `{case}` k={k}")
        if proc.returncode != 0:
            die(
                f"valgrind failed on `{side}` `{case}` k={k} "
                f"(exit {proc.returncode}):\n{proc.stderr.strip()}"
            )
        out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        if not out_lines:
            die(f"`{side}` `{case}` k={k} printed no confirmation line")
        parts = out_lines[-1].split()
        if len(parts) < 2 or parts[0] != case or not parts[1].isdigit() or int(parts[1]) != k:
            die(
                f"`{side}` `{case}` k={k} printed unexpected confirmation `{out_lines[-1]}`"
            )
        try:
            totals_by_k[k] = parse_callgrind(out_path)
        except IcountError as err:
            die(str(err))
        finally:
            if os.path.exists(out_path):
                os.remove(out_path)

    try:
        return diff_two_point(side, case, k1, k2, totals_by_k[k1], totals_by_k[k2])
    except IcountError as err:
        die(str(err))
    raise AssertionError("unreachable")


def git_rev_parse(repo: str, rev: str) -> str:
    proc = subprocess.run(
        ["git", "-C", repo, "rev-parse", "--verify", f"{rev}^{{commit}}"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        die(f"cannot resolve git revision `{rev}` in `{repo}`: {proc.stderr.strip()}")
    return proc.stdout.strip()


def run_icount(args: argparse.Namespace) -> int:
    if not shutil.which("valgrind"):
        die("`valgrind` is not installed or not on PATH")

    repo_root = os.path.abspath(args.head_tree)
    if not os.path.isfile(os.path.join(repo_root, "Cargo.toml")):
        die(f"head tree `{repo_root}` lacks Cargo.toml")

    work_dir = os.path.abspath(args.work_dir) if args.work_dir else tempfile.mkdtemp(prefix="icount-")
    cleanup_work_dir = args.work_dir is None
    os.makedirs(work_dir, exist_ok=True)
    cg_dir = os.path.join(work_dir, "callgrind")
    os.makedirs(cg_dir, exist_ok=True)

    head_rev = git_rev_parse(repo_root, "HEAD")
    explicit_self = bool(args.self_check)
    base_rev = head_rev if explicit_self else git_rev_parse(repo_root, args.base_rev)
    self_mode = explicit_self or (base_rev == head_rev)
    mode = "self" if self_mode else "ab"
    fallback_reason = ""
    if args.require_exact_ir and (self_mode or args.filter or not args.enforce_gate):
        die("exact Ir comparison requires distinct revisions, no filter, and an enforced gate")

    base_tree = os.path.join(work_dir, "base")
    head_tree = os.path.join(work_dir, "head")
    if os.path.exists(base_tree) or os.path.exists(head_tree):
        die(f"worktree directory already exists under `{work_dir}`; pass a fresh `--work-dir`")

    created_wts: list[str] = []

    def add_wt(path: str, rev: str) -> None:
        proc = subprocess.run(
            ["git", "-C", repo_root, "worktree", "add", "--detach", path, rev],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            die(f"git worktree add `{rev}` -> `{path}` failed: {proc.stderr.strip()}")
        created_wts.append(path)

    def remove_wt(path: str) -> None:
        if path in created_wts:
            subprocess.run(
                ["git", "-C", repo_root, "worktree", "remove", "--force", path],
                capture_output=True,
                text=True,
            )
            created_wts.remove(path)

    try:
        status_proc = subprocess.run(
            ["git", "-C", repo_root, "status", "--porcelain"],
            capture_output=True,
            text=True,
        )
        if status_proc.returncode == 0 and not status_proc.stdout.strip():
            add_wt(head_tree, head_rev)
        else:
            head_tree = repo_root

        head_pkg = find_icount_package(head_tree, args.package or None)
        if not head_pkg:
            die(f"head tree `{head_tree}` does not declare bench target `icount`")

        add_wt(base_tree, base_rev)
        base_pkg = find_icount_package(base_tree, args.package or None)
        if not base_pkg:
            if args.overlay_head_icount or args.require_exact_ir:
                die("base does not declare the icount benchmark")
            fallback_reason = (
                f"base `{base_rev[:12]}` predates bench target `icount`; "
                "running `--self` determinism check on head"
            )
            print(f"::notice::icount_run: {fallback_reason}", file=sys.stderr)
            remove_wt(base_tree)
            base_rev = head_rev
            self_mode = True
            mode = "self-fallback"
            add_wt(base_tree, head_rev)
            base_pkg = head_pkg

        host_triple = detect_host_triple()
        host_facts = collect_host_facts()
        resolve_shared_lock(head_tree, base_tree, repo_root, host_triple)

        original_base_cases: list[str] = []
        if args.overlay_head_icount:
            if self_mode:
                die("benchmark overlay requires distinct base and head revisions")
            original_base_cases = original_case_names(os.path.join(base_tree, "benches", "icount.rs"))
            # Only the benchmark input changes; the base library remains untouched.
            shutil.copyfile(
                os.path.join(head_tree, "benches", "icount.rs"),
                os.path.join(base_tree, "benches", "icount.rs"),
            )

        base_built = build_icount_binary(
            "base",
            base_tree,
            base_pkg,
            os.path.join(work_dir, "target-base"),
            host_triple,
            args.rustflags,
            args.cargo_features,
        )
        head_built = build_icount_binary(
            "head",
            head_tree,
            head_pkg,
            os.path.join(work_dir, "target-head"),
            host_triple,
            args.rustflags,
            args.cargo_features,
        )
        if os.path.samefile(base_built, head_built):
            die("base and head resolved to the exact same executable file")

        # Copy to equal-length paths so argv[0] and stack layout match identically.
        bin_base_dir = os.path.join(work_dir, "bin-base")
        bin_head_dir = os.path.join(work_dir, "bin-head")
        os.makedirs(bin_base_dir, exist_ok=True)
        os.makedirs(bin_head_dir, exist_ok=True)
        base_bin = os.path.join(bin_base_dir, "icount")
        head_bin = os.path.join(bin_head_dir, "icount")
        shutil.copy2(base_built, base_bin)
        shutil.copy2(head_built, head_bin)

        if not self_mode:
            try:
                incompat = probe_base_protocol([base_bin])
            except IcountError as err:
                die(str(err))
            if incompat is not None:
                if args.overlay_head_icount or args.require_exact_ir:
                    die(f"base icount protocol is incompatible: {incompat}")
                fallback_reason = (
                    f"base `{base_rev[:12]}` uses a pre-scaffold `icount` CLI ({incompat}); "
                    "running `--self` determinism check on head"
                )
                print(f"::notice::icount_run: {fallback_reason}", file=sys.stderr)
                remove_wt(base_tree)
                shutil.rmtree(os.path.join(work_dir, "target-base"), ignore_errors=True)
                base_rev = head_rev
                self_mode = True
                mode = "self-fallback"
                add_wt(base_tree, head_rev)
                resolve_shared_lock(head_tree, base_tree, repo_root, host_triple)
                base_built = build_icount_binary(
                    "base",
                    base_tree,
                    head_pkg,
                    os.path.join(work_dir, "target-base"),
                    host_triple,
                    args.rustflags,
                    args.cargo_features,
                )
                if os.path.samefile(base_built, head_built):
                    die("base and head resolved to the exact same executable file")
                shutil.copy2(base_built, base_bin)

        base_cases = run_check_and_list(base_bin, "base")
        head_cases = run_check_and_list(head_bin, "head")
        base_set = set(base_cases)
        head_set = set(head_cases)
        common = [c for c in head_cases if c in base_set]
        only_base = [c for c in base_cases if c not in head_set]
        only_head = [c for c in head_cases if c not in base_set]
        if not common:
            die(f"base and head share no common icount cases ({base_cases} vs {head_cases})")
        if args.require_exact_ir:
            if (len(base_set) != len(base_cases) or len(head_set) != len(head_cases)
                    or only_base or only_head):
                die(f"exact comparison requires identical unique cases: {only_base=} {only_head=}")
            required = set(original_base_cases)
            if args.overlay_head_icount:
                for shape in ("random16", "shared24"):
                    for mode_name in ("plain", "mvcc"):
                        for work in ("insert_random", "insert_ordered", "get_hit", "get_miss",
                                     "scan", "range", "scan_back", "range_short"):
                            required.add(f"list_{shape}_{mode_name}_{work}")
                    for order in ("random", "ordered"):
                        required.add(f"list_{shape}_chunked_insert_{order}")
            missing = sorted(required - base_set)
            if missing:
                die(f"exact comparison is missing required cases: {missing}")

        if args.filter:
            try:
                rx = re.compile(args.filter)
            except re.error as err:
                die(f"invalid `--filter` regex `{args.filter}`: {err}")
            common = [c for c in common if rx.search(c)]
            only_head = [c for c in only_head if rx.search(c)]
            if not common and not only_head:
                die(f"`--filter {args.filter}` matched zero icount cases")

        alloc_base = run_alloc_deterministic(base_bin, "base")
        alloc_head = run_alloc_deterministic(head_bin, "head")
        for case in common + only_head:
            if case not in alloc_head or (case in base_set and case not in alloc_base):
                die(f"case `{case}` missing from `--alloc` output")

        cg_base: dict[str, dict[str, float]] = {}
        cg_head: dict[str, dict[str, float]] = {}
        for idx, case in enumerate(common):
            cg_base[case] = run_callgrind_case(
                "base", base_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
            )
            cg_head[case] = run_callgrind_case(
                "head", head_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
            )
        head_only = [
            {
                "case": case,
                "callgrind": run_callgrind_case(
                    "head", head_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
                ),
                "alloc": alloc_head[case],
            }
            for idx, case in enumerate(only_head, start=len(common))
        ]

        evaluation = evaluate_results(
            common,
            cg_base,
            cg_head,
            alloc_base,
            alloc_head,
            self_mode=self_mode,
            max_ir_regression_pct=args.max_ir_regression_pct,
            max_alloc_count_delta=args.max_alloc_count_delta,
            enforce_gate=args.enforce_gate,
            exact_ir=args.require_exact_ir,
        )

        doc: dict[str, Any] = {
            "meta": {
                "mode": mode,
                "self_mode": self_mode,
                "fallback_reason": fallback_reason,
                "label": args.label,
                "base_rev": base_rev,
                "head_rev": head_rev,
                "k1": args.k1,
                "k2": args.k2,
                "host_triple": host_triple,
                "host": host_facts,
                "only_base": only_base,
                "gate": {
                    "max_ir_regression_pct": args.max_ir_regression_pct,
                    "max_alloc_count_delta": args.max_alloc_count_delta,
                    "enforce_gate": args.enforce_gate,
                    "exact_ir": args.require_exact_ir,
                },
            },
            "evaluation": evaluation,
            "head_only": head_only,
        }

        if args.json_out:
            write_json(args.json_out, doc)
        if args.csv_out:
            write_csv(args.csv_out, doc)

        sys.stdout.write(render_markdown(doc))
        return 0 if evaluation["passed"] else 1
    finally:
        for wt in list(created_wts):
            remove_wt(wt)
        if cleanup_work_dir:
            shutil.rmtree(work_dir, ignore_errors=True)


def selftest() -> int:
    """Verify Callgrind parser, k1/k2 differencing, alloc checks, --self zero-drift, and gates."""
    failures: list[str] = []

    def expect(label: str, ok: bool, detail: str = "") -> None:
        print(f"  {'ok' if ok else 'FAILED'}: {label}")
        if not ok:
            failures.append(label)
            if detail:
                print("    " + detail.replace("\n", "\n    "))

    def write_cg(
        path: str,
        events: str,
        totals: tuple[int, ...] | None,
        summary: tuple[int, ...] | None = None,
    ) -> None:
        lines = ["# callgrind format", f"events: {events}"]
        if summary is not None:
            lines.append("summary: " + " ".join(str(v) for v in summary))
        if totals is not None:
            lines.append("totals: " + " ".join(str(v) for v in totals))
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("\n".join(lines) + "\n")

    root = tempfile.mkdtemp(prefix="icount-run-selftest-")
    try:
        cases_path = os.path.join(root, "original_cases.rs")
        with open(cases_path, "w", encoding="utf-8") as handle:
            handle.write(
                'const CASES: &[Case] = &[\n'
                '  Case { name: "old", kind: CaseKind::Old, expect_zero_alloc: true },\n'
                '  ];\n'
            )
        expect("original case inventory is read", original_case_names(cases_path) == ["old"])
        ev = "Ir Dr Dw I1mr D1mr D1mw ILmr DLmr DLmw Bc Bcm Bi Bim"
        startup = (50_000, 12_000, 8_000, 20, 400, 100, 5, 80, 10, 5_000, 100, 20, 2)
        per_iter = (1_000, 250, 120, 0, 10, 2, 0, 4, 1, 150, 5, 0, 0)

        p1 = os.path.join(root, "k100.out")
        p2 = os.path.join(root, "k200.out")
        s1 = tuple(a + 100 * b for a, b in zip(startup, per_iter))
        s2 = tuple(a + 200 * b for a, b in zip(startup, per_iter))
        # Include small realistic summary-vs-totals gap (2 Ir) within TOTALS_SLACK.
        t1 = (s1[0] + 2,) + s1[1:]
        t2 = (s2[0] + 2,) + s2[1:]
        write_cg(p1, ev, t1, summary=s1)
        write_cg(p2, ev, t2, summary=s2)

        parsed1 = parse_callgrind(p1)
        parsed2 = parse_callgrind(p2)
        diff = diff_two_point("head", "version_scan", 100, 200, parsed1, parsed2)
        expect(
            "k1/k2 differencing cancels startup overhead exactly",
            diff["Ir"] == 1000.0
            and diff["Dr"] == 250.0
            and diff["Dw"] == 120.0
            and diff["D1mr"] == 10.0
            and diff["DLmr"] == 4.0
            and diff["Bc"] == 150.0
            and diff["Bcm"] == 5.0,
            str(diff),
        )

        # Truncated file missing totals: fails.
        p_notot = os.path.join(root, "notot.out")
        write_cg(p_notot, ev, None, summary=s1)
        try:
            parse_callgrind(p_notot)
            expect("missing totals: fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("missing totals: fails", "totals:" in str(err), str(err))

        # Summary vs totals gap past TOTALS_SLACK fails.
        p_slack = os.path.join(root, "slack.out")
        write_cg(p_slack, ev, (s1[0] + TOTALS_SLACK + 10,) + s1[1:], summary=s1)
        try:
            parse_callgrind(p_slack)
            expect("summary/totals divergence past slack fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("summary/totals divergence past slack fails", "diverges" in str(err), str(err))

        # Missing required metric (DLmr) fails.
        p_missing = os.path.join(root, "missing.out")
        write_cg(p_missing, "Ir Dr Dw D1mr Bc Bcm", (1000, 100, 50, 10, 50, 2))
        try:
            parse_callgrind(p_missing)
            expect("missing required event DLmr fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("missing required event DLmr fails", "DLmr" in str(err), str(err))

        # Bcm > Bc fails.
        p_bad_bc = os.path.join(root, "bad_bc.out")
        write_cg(p_bad_bc, "Ir Dr Dw D1mr DLmr Bc Bcm", (1000, 100, 50, 10, 2, 10, 20))
        try:
            parse_callgrind(p_bad_bc)
            expect("Bcm > Bc fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("Bcm > Bc fails", "Bcm" in str(err), str(err))

        # Non-monotonic k2 < k1 fails.
        try:
            diff_two_point("head", "c", 100, 200, parsed2, parsed1)
            expect("non-monotonic k2 < k1 fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("non-monotonic k2 < k1 fails", "non-positive" in str(err), str(err))

        # Exact execution counter (Bc) drop of even 1 fails.
        bc_drop = dict(parsed2, Bc=parsed1["Bc"] - 1)
        try:
            diff_two_point("head", "c", 100, 200, parsed1, bc_drop)
            expect("exact execution counter Bc drop fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("exact execution counter Bc drop fails", "non-monotonic Bc" in str(err), str(err))

        # Small simulated branch-mispredict teardown alias clamps cleanly to 0.0.
        bcm_alias = dict(parsed2, Bcm=parsed1["Bcm"] - 13)
        diff_alias = diff_two_point("head", "c", 100, 200, parsed1, bcm_alias)
        expect("small Bcm teardown alias clamps to 0.0", diff_alias["Bcm"] == 0.0, str(diff_alias))

        # Large simulated miss drop past slack still fails loudly.
        bcm_corrupt = dict(parsed2, Bcm=max(0, parsed1["Bcm"] - MISS_MONOTONIC_SLACK - 50))
        if parsed1["Bcm"] > MISS_MONOTONIC_SLACK:
            try:
                diff_two_point("head", "c", 100, 200, parsed1, bcm_corrupt)
                expect("large Bcm drop past slack fails", False, "unexpectedly succeeded")
            except IcountError as err:
                expect("large Bcm drop past slack fails", "beyond teardown slack" in str(err), str(err))
        else:
            high_bcm_k1 = dict(parsed1, Bcm=5000, Bc=6000)
            high_bcm_k2 = dict(parsed2, Bcm=4500, Bc=20000)
            try:
                diff_two_point("head", "c", 100, 200, high_bcm_k1, high_bcm_k2)
                expect("large Bcm drop past slack fails", False, "unexpectedly succeeded")
            except IcountError as err:
                expect("large Bcm drop past slack fails", "beyond teardown slack" in str(err), str(err))

        # Alloc JSON valid + refusal checks.
        valid_alloc = parse_alloc_json(
            '{"cases": {"version_scan": {"alloc_count": 0, "alloc_bytes": 0, "peak_bytes": 0}, '
            '"name_alloc": {"alloc_count": 1, "alloc_bytes": 11, "peak_bytes": 11}}}',
            "selftest",
        )
        expect("valid alloc JSON parses", valid_alloc["name_alloc"]["peak_bytes"] == 11)

        try:
            parse_alloc_json(
                '{"cases": {"bad": {"alloc_count": 1, "alloc_bytes": 8, "peak_bytes": 16}}}',
                "selftest",
            )
            expect("peak_bytes > alloc_bytes fails", False, "unexpectedly succeeded")
        except IcountError as err:
            expect("peak_bytes > alloc_bytes fails", "peak_bytes" in str(err), str(err))

        # Gate checks: --self zero-drift pass & fail.
        cg_a = {"version_scan": diff, "name_alloc": dict(diff, Ir=2000.0)}
        al_a = valid_alloc
        res_self_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_a,
            al_a,
            al_a,
            self_mode=True,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("--self with exact 0 drift passes", res_self_ok["passed"] and res_self_ok["overall"] == "PASS")

        cg_drift = {"version_scan": dict(diff, Ir=1000.1), "name_alloc": dict(diff, Ir=2000.0)}
        res_self_ir_fail = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_drift,
            al_a,
            al_a,
            self_mode=True,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect(
            "--self rejects even 0.01% Ir drift",
            not res_self_ir_fail["passed"] and res_self_ir_fail["overall"] == "FAIL",
            str(res_self_ir_fail),
        )

        al_drift = {
            "version_scan": {"alloc_count": 1, "alloc_bytes": 8, "peak_bytes": 8},
            "name_alloc": {"alloc_count": 1, "alloc_bytes": 11, "peak_bytes": 11},
        }
        res_self_alloc_fail = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_a,
            al_a,
            al_drift,
            self_mode=True,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect(
            "--self rejects non-zero alloc delta",
            not res_self_alloc_fail["passed"] and res_self_alloc_fail["overall"] == "FAIL",
        )

        # A/B gate pass (+1.5% Ir, 0 alloc delta) vs fail (+2.5% Ir, and +1 alloc).
        cg_ab_ok = {"version_scan": dict(diff, Ir=1015.0), "name_alloc": dict(diff, Ir=1980.0)}
        res_ab_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_ok,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +1.5% Ir & 0 alloc passes 2.0% gate", res_ab_ok["passed"])

        exact_args = dict(
            self_mode=False,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            exact_ir=True,
        )
        exact_equal = evaluate_results(
            ["version_scan", "name_alloc"], cg_a, cg_a, al_a, al_a, **exact_args
        )
        exact_changed = evaluate_results(
            ["version_scan", "name_alloc"], cg_a, cg_ab_ok, al_a, al_a, **exact_args
        )
        expect("exact A/B accepts equal instructions", exact_equal["passed"])
        expect(
            "exact A/B rejects both increases and decreases",
            not exact_changed["passed"] and all(row["status"] == "FAIL" for row in exact_changed["rows"]),
        )

        cg_ab_bad = {"version_scan": dict(diff, Ir=1025.0), "name_alloc": dict(diff, Ir=2000.0)}
        res_ab_bad = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_bad,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +2.5% Ir fails 2.0% gate", not res_ab_bad["passed"] and res_ab_bad["overall"] == "FAIL")

        res_ab_warn = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_bad,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=False,
        )
        expect("enforce_gate=False downgrades violation to WARN", res_ab_warn["passed"] and res_ab_warn["overall"] == "WARN")

        res_ab_alloc_bad = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_a,
            al_a,
            al_drift,
            self_mode=False,
            max_ir_regression_pct=2.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +1 alloc fails max_alloc_count_delta=0 gate", not res_ab_alloc_bad["passed"])

        # Base protocol probe checks: compliant vs legacy exit-2 / missing confirmation vs real exit-1 failure.
        mock_ok = os.path.join(root, "mock_ok.py")
        with open(mock_ok, "w", encoding="utf-8") as handle:
            handle.write(
                "import sys\n"
                "args = sys.argv[1:]\n"
                "if args == ['--list']: print('c1')\n"
                "elif args in (['--check'], ['--alloc', '--check']): print('ok')\n"
                "elif args == ['--alloc']: print('{\"cases\":{\"c1\":{\"alloc_count\":0,\"alloc_bytes\":0,\"peak_bytes\":0}}}')\n"
                "elif len(args) == 2 and args[0] == 'c1': print(f'c1 {int(args[1]):08d} 0000000000000001')\n"
                "else: sys.exit(2)\n"
            )
        expect(
            "compliant base binary passes protocol probe",
            probe_base_protocol([sys.executable, "-B", mock_ok]) is None,
        )

        mock_legacy_exit2 = os.path.join(root, "mock_legacy_exit2.py")
        with open(mock_legacy_exit2, "w", encoding="utf-8") as handle:
            handle.write(
                "import sys\n"
                "if '--alloc' in sys.argv[1:]: sys.exit(2)\n"
                "print('ok')\n"
            )
        reason_exit2 = probe_base_protocol([sys.executable, "-B", mock_legacy_exit2])
        expect(
            "legacy base rejecting --alloc with exit 2 triggers --self fallback",
            reason_exit2 is not None and "exit 2" in reason_exit2,
            str(reason_exit2),
        )

        mock_legacy_quiet = os.path.join(root, "mock_legacy_quiet.py")
        with open(mock_legacy_quiet, "w", encoding="utf-8") as handle:
            handle.write(
                "import sys\n"
                "args = sys.argv[1:]\n"
                "if args == ['--list']: print('c1')\n"
                "elif args in (['--check'], ['--alloc', '--check']): print('ok')\n"
                "elif len(args) == 2: pass\n"
                "else: sys.exit(2)\n"
            )
        reason_quiet = probe_base_protocol([sys.executable, "-B", mock_legacy_quiet])
        expect(
            "legacy base omitting confirmation line triggers --self fallback",
            reason_quiet is not None and "confirmation line" in reason_quiet,
            str(reason_quiet),
        )

        mock_broken_exit1 = os.path.join(root, "mock_broken_exit1.py")
        with open(mock_broken_exit1, "w", encoding="utf-8") as handle:
            handle.write("import sys; sys.stderr.write('checksum mismatch\\n'); sys.exit(1)\n")
        try:
            probe_base_protocol([sys.executable, "-B", mock_broken_exit1])
            expect("broken base exiting 1 fails closed", False, "unexpectedly fell back")
        except IcountError as err:
            expect("broken base exiting 1 fails closed", "failed (1)" in str(err), str(err))

        # Markdown + CSV + JSON rendering.
        doc = {
            "meta": {
                "mode": "self",
                "self_mode": True,
                "fallback_reason": "",
                "label": "ubuntu-x86_64",
                "base_rev": "a" * 40,
                "head_rev": "a" * 40,
                "k1": 100,
                "k2": 200,
                "host_triple": "x86_64-unknown-linux-gnu",
                "host": {"cpu": "EPYC", "arch": "x86_64", "os": "Ubuntu", "valgrind": "valgrind-3.22"},
                "only_base": [],
                "gate": {
                    "max_ir_regression_pct": 2.0,
                    "max_alloc_count_delta": 0,
                    "enforce_gate": True,
                },
            },
            "evaluation": res_self_ok,
            "head_only": [
                {
                    "case": "new|case",
                    "callgrind": {ev: 1234.5 for ev in CALLGRIND_METRICS},
                    "alloc": {key: 7 for key in ALLOC_METRICS},
                }
            ],
        }
        md = render_markdown(doc)
        csv_p = os.path.join(root, "icount.csv")
        json_p = os.path.join(root, "icount.json")
        write_csv(csv_p, doc)
        write_json(json_p, doc)
        expect(
            "Markdown renders both Callgrind and Allocation tables with +0.000%",
            "+0.000%" in md and "Zero-noise Allocation Counts" in md and "version_scan" in md,
            md,
        )
        expect("Markdown renders a case that only head has", "| `new\\|case` | 1,234.5 |" in md, md)
        expect("CSV and JSON files written", os.path.isfile(csv_p) and os.path.isfile(json_p))
    finally:
        shutil.rmtree(root, ignore_errors=True)

    print("selftest:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--self", dest="self_check", action="store_true", help="Compare HEAD against itself")
    parser.add_argument("--base-rev", help="Base git ref/SHA to compare against")
    parser.add_argument("--head-tree", default=".", help="Path to repository checkout (default: .)")
    parser.add_argument("--work-dir", help="Scratch directory for isolated builds and dumps")
    parser.add_argument(
        "--package",
        default=os.environ.get("ICOUNT_PACKAGE") or os.environ.get("BENCH_PACKAGE") or "",
    )
    parser.add_argument("--label", default="")
    parser.add_argument("--filter", default="")
    parser.add_argument(
        "--overlay-head-icount", action="store_true",
        help="Use the head icount benchmark input with the base library",
    )
    parser.add_argument(
        "--require-exact-ir", action="store_true",
        help="Require every compared case to have exactly equal base and head instructions",
    )
    parser.add_argument(
        "--k1",
        type=int,
        default=int(os.environ.get("ICOUNT_K1") or DEFAULT_K1),
    )
    parser.add_argument(
        "--k2",
        type=int,
        default=int(os.environ.get("ICOUNT_K2") or DEFAULT_K2),
    )
    parser.add_argument("--timeout", type=float, default=600.0)
    parser.add_argument(
        "--rustflags",
        default=os.environ.get("ICOUNT_TARGET_RUSTFLAGS", "-C llvm-args=-align-all-functions=6"),
    )
    parser.add_argument(
        "--cargo-features",
        default=os.environ.get("ICOUNT_CARGO_FEATURES", "--all-features"),
    )
    parser.add_argument(
        "--max-ir-regression-pct",
        type=float,
        default=float(
            os.environ.get("ICOUNT_MAX_IR_REGRESSION_PCT") or DEFAULT_MAX_IR_REGRESSION_PCT
        ),
    )
    parser.add_argument(
        "--max-alloc-count-delta",
        type=int,
        default=int(
            os.environ.get("ICOUNT_MAX_ALLOC_COUNT_DELTA") or DEFAULT_MAX_ALLOC_COUNT_DELTA
        ),
    )
    parser.add_argument(
        "--enforce-gate",
        default=os.environ.get("ICOUNT_ENFORCE_GATE", "true"),
        help="true/false (default: true)",
    )
    parser.add_argument("--json-out")
    parser.add_argument("--csv-out")
    args = parser.parse_args()

    if args.selftest:
        return selftest()

    try:
        args.enforce_gate = parse_bool_env(str(args.enforce_gate), True)
    except IcountError as err:
        parser.error(str(err))

    if not args.self_check and not args.base_rev:
        parser.error("either --self or --base-rev is required")
    if args.k1 <= 0 or args.k2 <= args.k1:
        parser.error(f"require 0 < --k1 < --k2 (got k1={args.k1}, k2={args.k2})")

    return run_icount(args)


if __name__ == "__main__":
    sys.exit(main())
