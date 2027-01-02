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

try:
    import tomllib  # type: ignore[import-not-found]
except ImportError:
    tomllib = None  # type: ignore[assignment]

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
DEFAULT_MAX_IR_REGRESSION_PCT = 1.0
DEFAULT_RELEASE_MAX_IR_REGRESSION_PCT = 2.0
DEFAULT_MAX_ALLOC_COUNT_DELTA = 0
DEFAULT_ALLOWED_RELPATH = os.path.join("ci", "bench", "allowed.toml")
RELEASE_TAG_RE = re.compile(r"^(?:[A-Za-z0-9_.-]+-)?v?\d+\.\d+(?:\.\d+)?$")
ALLOWED_ENTRY_KEYS = frozenset({"row", "processor", "percent", "reason"})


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


def _strip_toml_comment(line: str) -> str:
    """Strip an unquoted `# ...` comment from a single TOML line."""
    in_string = False
    escaped = False
    for idx, ch in enumerate(line):
        if escaped:
            escaped = False
            continue
        if in_string:
            if ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
        elif ch == "#":
            return line[:idx]
    return line


def _parse_allowed_toml_fallback(text: str, source: str) -> dict[str, Any]:
    """Minimal strict TOML parser for `allowed.toml` on Python 3.9/3.10."""
    entries: list[dict[str, Any]] = []
    current: dict[str, Any] | None = None
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = _strip_toml_comment(raw).strip()
        if not line:
            continue
        if line == "[[allow]]":
            current = {}
            entries.append(current)
            continue
        if line.startswith("["):
            raise IcountError(f"{source}:{lineno}: unsupported table header `{line}`")
        if current is None:
            raise IcountError(f"{source}:{lineno}: key outside `[[allow]]` table")
        if "=" not in line:
            raise IcountError(f"{source}:{lineno}: expected `key = value`")
        key, val_raw = (part.strip() for part in line.split("=", 1))
        if not re.fullmatch(r"[A-Za-z0-9_-]+", key):
            raise IcountError(f"{source}:{lineno}: invalid key `{key}`")
        if key in current:
            raise IcountError(f"{source}:{lineno}: duplicate key `{key}` in `[[allow]]`")
        if val_raw.startswith('"'):
            try:
                val: Any = json.loads(val_raw)
            except ValueError as err:
                raise IcountError(f"{source}:{lineno}: invalid string value: {err}") from err
        elif val_raw.lower() in ("true", "false"):
            val = val_raw.lower() == "true"
        else:
            try:
                val = float(val_raw) if ("." in val_raw or "e" in val_raw.lower()) else int(val_raw)
            except ValueError as err:
                raise IcountError(f"{source}:{lineno}: invalid value `{val_raw}`") from err
        current[key] = val
    return {"allow": entries} if entries else {}


def parse_allowed_toml(text: str, source: str) -> list[dict[str, Any]]:
    """Parse and validate `ci/bench/allowed.toml` entries."""
    if tomllib is not None:
        try:
            doc = tomllib.loads(text)
        except Exception as err:
            raise IcountError(f"failed to parse `{source}`: {err}") from err
    else:
        doc = _parse_allowed_toml_fallback(text, source)

    if not isinstance(doc, dict):
        raise IcountError(f"`{source}` root must be a table")
    unknown_top = set(doc.keys()) - {"allow"}
    if unknown_top:
        raise IcountError(f"`{source}` has unexpected top-level key(s): {sorted(unknown_top)}")

    raw_entries = doc.get("allow", [])
    if not isinstance(raw_entries, list):
        raise IcountError(f"`{source}` `allow` must be an array of tables (`[[allow]]`)")

    seen: set[tuple[str, str]] = set()
    validated: list[dict[str, Any]] = []
    for idx, entry in enumerate(raw_entries, start=1):
        if not isinstance(entry, dict):
            raise IcountError(f"`{source}` allow[{idx}] must be a table")
        keys = set(entry.keys())
        missing = ALLOWED_ENTRY_KEYS - keys
        extra = keys - ALLOWED_ENTRY_KEYS
        if missing or extra:
            raise IcountError(
                f"`{source}` allow[{idx}] keys mismatch: missing={sorted(missing)}, extra={sorted(extra)}"
            )
        row = entry["row"]
        processor = entry["processor"]
        percent = entry["percent"]
        reason = entry["reason"]
        if not isinstance(row, str) or not row.strip() or "\n" in row or "\r" in row:
            raise IcountError(f"`{source}` allow[{idx}] `row` must be a non-empty single-line string")
        if (
            not isinstance(processor, str)
            or not processor.strip()
            or "\n" in processor
            or "\r" in processor
        ):
            raise IcountError(
                f"`{source}` allow[{idx}] `processor` must be a non-empty single-line string"
            )
        if (
            isinstance(percent, bool)
            or not isinstance(percent, (int, float))
            or not math.isfinite(float(percent))
            or float(percent) <= 0.0
        ):
            raise IcountError(f"`{source}` allow[{idx}] `percent` must be a positive finite number")
        if not isinstance(reason, str) or not reason.strip() or "\n" in reason or "\r" in reason:
            raise IcountError(
                f"`{source}` allow[{idx}] `reason` must be a non-empty single-line sentence"
            )
        pair = (row.strip(), processor.strip())
        if pair in seen:
            raise IcountError(
                f"`{source}` contains duplicate allow entry for row `{pair[0]}` on `{pair[1]}`"
            )
        seen.add(pair)
        validated.append(
            {
                "row": pair[0],
                "processor": pair[1],
                "percent": float(percent),
                "reason": reason.strip(),
            }
        )
    return validated


def load_allowed_file(path: str) -> list[dict[str, Any]]:
    with open(path, encoding="utf-8") as handle:
        return parse_allowed_toml(handle.read(), path)


def resolve_ir_limit(
    case: str,
    label: str,
    arch: str,
    default_limit: float,
    allowed: list[dict[str, Any]],
) -> tuple[float, dict[str, Any] | None]:
    """Return `(effective_ir_limit_pct, matching_allow_entry)` with label > arch > `*` priority."""
    matches = [entry for entry in allowed if entry["row"] == case]
    if not matches:
        return default_limit, None
    for target in (label, arch, "*"):
        if not target:
            continue
        for entry in matches:
            if entry["processor"] == target:
                return float(entry["percent"]), entry
    return default_limit, None


def find_last_release_tag(repo: str) -> str | None:
    """Return the highest stable release git tag in `repo`, or None if none exist."""
    proc = subprocess.run(
        ["git", "-C", repo, "tag", "--sort=-v:refname"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return None
    for raw in proc.stdout.splitlines():
        tag = raw.strip()
        if tag and RELEASE_TAG_RE.match(tag):
            return tag
    return None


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
    enforce_limits: bool = True,
    exact_ir: bool = False,
    label: str = "",
    arch: str = "",
    allowed: list[dict[str, Any]] | None = None,
    missing_cases: list[str] | None = None,
) -> dict[str, Any]:
    """Compare base vs head metrics and apply regression or `--self` zero-drift gates."""
    rows: list[dict[str, Any]] = []
    ir_ratios: list[float] = []
    failures: list[str] = []
    applied_allows: list[dict[str, Any]] = []
    allow_list = allowed or []
    missing_list = list(missing_cases or [])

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

        ir_limit = max_ir_regression_pct
        allow_entry: dict[str, Any] | None = None
        reasons: list[str] = []
        if self_mode:
            if h_ir != b_ir:
                reasons.append(f"self Ir drift {ir_delta:+.3f} ({ir_delta_pct:+.3f}%) != 0.000%")
            if d_alloc_count != 0 or d_alloc_bytes != 0 or d_peak_bytes != 0:
                reasons.append(
                    f"self alloc drift ({d_alloc_count:+d} allocs, "
                    f"{d_alloc_bytes:+d} B, {d_peak_bytes:+d} peak B)"
                )
        elif enforce_limits:
            if exact_ir:
                if ir_delta != 0:
                    reasons.append(f"Ir delta {ir_delta:+.3f} != 0")
            else:
                ir_limit, allow_entry = resolve_ir_limit(
                    case, label, arch, max_ir_regression_pct, allow_list
                )
                if allow_entry is not None:
                    applied_allows.append(
                        {
                            "row": case,
                            "processor": allow_entry["processor"],
                            "percent": ir_limit,
                            "ir_delta_pct": ir_delta_pct,
                            "reason": allow_entry["reason"],
                        }
                    )
                if ir_delta_pct > ir_limit:
                    suffix = " (allowed.toml)" if allow_entry is not None else ""
                    reasons.append(
                        f"Ir {ir_delta_pct:+.3f}% > +{ir_limit:.2f}% limit{suffix}"
                    )
            if d_alloc_count > max_alloc_count_delta:
                reasons.append(
                    f"alloc_count {d_alloc_count:+d} > +{max_alloc_count_delta:d} limit"
                )

        if reasons:
            status = "FAIL" if enforce_gate else "WARN"
            failures.append(f"{case}: {'; '.join(reasons)}")
        elif not self_mode and not enforce_limits:
            status = "INFO"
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
                "ir_limit_pct": ir_limit,
                "allowed": allow_entry,
                "status": status,
                "reasons": reasons,
            }
        )

    if not self_mode:
        for case in missing_list:
            failures.append(f"{case}: benchmark row disappeared (present on base, missing on head)")

    geomean_ir = math.exp(sum(math.log(r) for r in ir_ratios) / len(ir_ratios)) if ir_ratios else 1.0
    overall = "PASS" if not failures else ("FAIL" if enforce_gate else "WARN")

    return {
        "overall": overall,
        "passed": len(failures) == 0 or not enforce_gate,
        "failures": failures,
        "applied_allows": applied_allows,
        "missing_cases": missing_list,
        "summary": {
            "cases": len(rows),
            "missing_cases": len(missing_list),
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
    elif not gate.get("enforce_limits", True):
        reason = meta.get("limits_skip_reason") or "regression limits skipped (informational only)"
        lines.append(
            f"- gate: {reason}; missing-row check enforced=`{str(gate['enforce_gate']).lower()}` "
            f"-> **{eval_res['overall']}**"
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
    if meta.get("harness_note"):
        lines.append(f"- harness: {meta['harness_note']}")
    lines.append(
        f"- {eval_res['summary']['cases']} case(s); geometric mean `head Ir / base Ir`: "
        f"`{eval_res['summary']['geomean_ir_ratio']:.4f}`"
    )
    if meta.get("only_base"):
        lines.append(
            "- disappeared rows (present on base, missing on head): "
            + ", ".join(f"`{c}`" for c in meta["only_base"])
        )
    if meta.get("changed_harness_rows"):
        lines.append(
            "- rows changed in the harness (from then on they measure something else): "
            + ", ".join(f"`{c}`" for c in meta["changed_harness_rows"])
        )
    release_doc = doc.get("release")
    if isinstance(release_doc, dict) and release_doc.get("status") == "skipped":
        lines.append(f"- release comparison: {release_doc['reason']}")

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
            "### Cases that only head has (not measured on base, no gate)",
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

    if eval_res.get("applied_allows"):
        lines += ["", "### Allowed Exceptions (`allowed.toml`)", ""]
        for item in eval_res["applied_allows"]:
            lines.append(
                f"- `{item['row']}` (`{item['processor']}`): observed `{item['ir_delta_pct']:+.3f}%`, "
                f"limit `+{item['percent']:.2f}%` — {item['reason']}"
            )

    if eval_res["failures"]:
        lines += ["", "### Gate Violations", ""]
        for item in eval_res["failures"]:
            lines.append(f"- {item}")

    if isinstance(release_doc, dict) and release_doc.get("status") == "compared":
        rel_eval = release_doc["evaluation"]
        rel_tag = release_doc["tag"]
        rel_rev = release_doc["rev"][:12]
        rel_limit = release_doc["max_ir_regression_pct"]
        lines += [
            "",
            f"### Last Release Comparison (`{rel_tag}` `{rel_rev}` vs head, limit `+{rel_limit:.2f}%`)",
            "",
        ]
        if release_doc.get("harness_note"):
            lines.append(f"- harness: {release_doc['harness_note']}")
        if release_doc.get("limits_skip_reason"):
            lines.append(f"- release gate: {release_doc['limits_skip_reason']}")
        if release_doc.get("changed_harness_rows"):
            lines.append(
                "- rows changed in the harness since release (from then on they measure something else): "
                + ", ".join(f"`{c}`" for c in release_doc["changed_harness_rows"])
            )
        lines += [
            f"- {rel_eval['summary']['cases']} case(s); geometric mean `head Ir / release Ir`: "
            f"`{rel_eval['summary']['geomean_ir_ratio']:.4f}` -> **{rel_eval['overall']}**",
            "",
            "| case | release Ir | head Ir | dIr | Ir % | dAllocs | status |",
            "|---|---:|---:|---:|---:|---:|:---:|",
        ]
        for row in rel_eval["rows"]:
            cg = row["callgrind"]
            al = row["alloc"]
            b, h, d = cg["base"], cg["head"], cg["delta"]
            lines.append(
                f"| `{md_escape(row['case'])}` | {b['Ir']:,.1f} | {h['Ir']:,.1f} | "
                f"{d['Ir']:+,.1f} | {cg['ir_delta_pct']:+.3f}% | "
                f"{al['delta']['alloc_count']:+,} | **{row['status']}** |"
            )
        if rel_eval["failures"]:
            lines += ["", "### Release Gate Violations", ""]
            for item in rel_eval["failures"]:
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


def find_icount_target_info(
    tree: str, wanted_pkg: str | None, *, allow_fail: bool = False
) -> tuple[str, str, str] | None:
    """Return `(pkg_name, benches_dir_rel, icount_src_rel)` for bench target `icount`, or None."""
    manifest = os.path.join(tree, "Cargo.toml")
    if not os.path.isfile(manifest):
        return None
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--manifest-path", manifest],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        if allow_fail:
            return None
        die(f"`cargo metadata` failed in `{tree}`: {proc.stderr.strip()}")
    meta = json.loads(proc.stdout)
    tree_abs = os.path.abspath(tree)
    for pkg in meta.get("packages") or []:
        if wanted_pkg and pkg.get("name") != wanted_pkg:
            continue
        for target in pkg.get("targets") or []:
            if target.get("name") == "icount" and "bench" in (target.get("kind") or []):
                src_path = target.get("src_path") or os.path.join(tree_abs, "benches", "icount.rs")
                icount_src_rel = os.path.relpath(os.path.abspath(src_path), tree_abs)
                benches_dir_rel = os.path.dirname(icount_src_rel)
                return str(pkg["name"]), benches_dir_rel, icount_src_rel
    return None


def find_icount_package(
    tree: str, wanted_pkg: str | None, *, allow_fail: bool = False
) -> str | None:
    """Return package name declaring bench target `icount` in `tree`, or None."""
    info = find_icount_target_info(tree, wanted_pkg, allow_fail=allow_fail)
    return info[0] if info is not None else None


PRODUCTION_BASENAMES = frozenset(
    {"Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain", "rust-toolchain.toml"}
)


def is_production_file(rel_path: str) -> bool:
    """Return True if `rel_path` affects production library code, manifests, lockfile, or toolchain."""
    norm = rel_path.replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    parts = [p for p in norm.split("/") if p]
    if not parts:
        return False
    basename = parts[-1]
    if "src" in parts[:-1]:
        return True
    if basename in PRODUCTION_BASENAMES:
        return True
    if parts in ([".cargo", "config"], [".cargo", "config.toml"]):
        return True
    return False


def list_changed_files(
    repo_root: str, base_rev: str, head_rev: str, *, head_is_dirty: bool = False
) -> list[str]:
    """List repo-relative files differing between `base_rev` and `head_rev` (or dirty worktree)."""
    changed: set[str] = set()
    cmd = (
        ["git", "-C", repo_root, "diff", "--name-only", base_rev]
        if head_is_dirty
        else ["git", "-C", repo_root, "diff", "--name-only", base_rev, head_rev]
    )
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`{' '.join(cmd)}` failed ({proc.returncode}): {proc.stderr.strip()}")
    for raw in proc.stdout.splitlines():
        path = raw.strip()
        if path:
            changed.add(path)
    if head_is_dirty:
        untracked = subprocess.run(
            ["git", "-C", repo_root, "ls-files", "--others", "--exclude-standard"],
            capture_output=True,
            text=True,
        )
        if untracked.returncode == 0:
            for raw in untracked.stdout.splitlines():
                path = raw.strip()
                if path:
                    changed.add(path)
    return sorted(changed)


def changed_production_files(changed_files: list[str]) -> list[str]:
    """Filter `changed_files` down to production library/manifest/lockfile/toolchain files."""
    return [p for p in changed_files if is_production_file(p)]


def read_dir_snapshot(root: str, rel_dir: str) -> dict[str, bytes]:
    """Read all files under `root/rel_dir` into a deterministic `{rel_path: bytes}` map."""
    base_dir = os.path.join(root, rel_dir)
    if not os.path.isdir(base_dir):
        return {}
    snap: dict[str, bytes] = {}
    for dirpath, dirnames, filenames in os.walk(base_dir):
        dirnames.sort()
        for fname in sorted(filenames):
            full = os.path.join(dirpath, fname)
            rel = os.path.relpath(full, base_dir).replace("\\", "/")
            with open(full, "rb") as handle:
                snap[rel] = handle.read()
    return snap


def harness_files_differ(
    base_tree: str, base_benches_dir: str, head_tree: str, head_benches_dir: str
) -> bool:
    """Return True if the benchmark harness directory differs between `base_tree` and `head_tree`."""
    if base_benches_dir.replace("\\", "/") != head_benches_dir.replace("\\", "/"):
        return True
    return read_dir_snapshot(base_tree, base_benches_dir) != read_dir_snapshot(
        head_tree, head_benches_dir
    )


def overlay_harness_dir(
    src_tree: str, src_benches_dir: str, dst_tree: str, dst_benches_dir: str
) -> None:
    """Overlay `src_tree/src_benches_dir` onto `dst_tree/dst_benches_dir`, keeping unrelated benches."""
    src_dir = os.path.join(src_tree, src_benches_dir)
    dst_dir = os.path.join(dst_tree, dst_benches_dir)
    if not os.path.isdir(src_dir):
        die(f"source harness directory does not exist: `{src_dir}`")
    os.makedirs(dst_dir, exist_ok=True)
    shutil.copytree(src_dir, dst_dir, dirs_exist_ok=True)


def _strip_rust_line_comments(text: str) -> str:
    """Strip `//` line comments outside double-quoted string literals."""
    out_lines: list[str] = []
    for line in text.splitlines():
        in_str = False
        escaped = False
        cut = len(line)
        idx = 0
        while idx < len(line):
            ch = line[idx]
            if escaped:
                escaped = False
                idx += 1
                continue
            if in_str:
                if ch == "\\":
                    escaped = True
                elif ch == '"':
                    in_str = False
                idx += 1
                continue
            if ch == '"':
                in_str = True
                idx += 1
                continue
            if ch == "/" and idx + 1 < len(line) and line[idx + 1] == "/":
                cut = idx
                break
            idx += 1
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def _extract_balanced(text: str, open_idx: int, open_ch: str, close_ch: str) -> str:
    """Return slice from `open_idx` through its matching `close_ch`."""
    depth = 0
    in_str = False
    escaped = False
    idx = open_idx
    while idx < len(text):
        ch = text[idx]
        if escaped:
            escaped = False
            idx += 1
            continue
        if in_str:
            if ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            idx += 1
            continue
        if ch == '"':
            in_str = True
        elif ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[open_idx : idx + 1]
        idx += 1
    return text[open_idx:]


def _norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def _extract_rust_fns(clean_src: str) -> dict[str, str]:
    """Extract `fn name(...) { ... }` bodies keyed by function name."""
    fns: dict[str, str] = {}
    for match in re.finditer(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)\b", clean_src):
        name = match.group(1)
        brace = clean_src.find("{", match.end())
        semi = clean_src.find(";", match.end())
        if brace == -1 or (semi != -1 and semi < brace):
            continue
        body = _extract_balanced(clean_src, brace, "{", "}")
        fns[name] = _norm_ws(clean_src[match.start() : brace] + body)
    return fns


def _extract_case_entry(clean_src: str, case_name: str) -> str:
    """Extract the `Case { ... }` or macro entry declaring `case_name` in `CASES`."""
    needle = f'"{case_name}"'
    pos = clean_src.find("const CASES")
    search_start = pos if pos != -1 else 0
    idx = clean_src.find(needle, search_start)
    if idx == -1:
        idx = clean_src.find(needle)
    if idx == -1:
        return ""
    # Walk backwards to find enclosing `Case {` or `<macro>!(`
    window_start = max(0, idx - 240)
    prefix = clean_src[window_start:idx]
    brace_pos = prefix.rfind("{")
    paren_pos = prefix.rfind("(")
    if brace_pos > paren_pos:
        open_idx = window_start + brace_pos
        return _norm_ws(_extract_balanced(clean_src, open_idx, "{", "}"))
    if paren_pos != -1:
        open_idx = window_start + paren_pos
        return _norm_ws(_extract_balanced(clean_src, open_idx, "(", ")"))
    return _norm_ws(clean_src[window_start : min(len(clean_src), idx + 240)])


HARNESS_DISPATCH_FNS = frozenset(
    {
        "main",
        "run_counted",
        "check_cases",
        "check_alloc_cases",
        "emit_alloc_json",
        "find_case",
        "runner_for",
        "usage",
        "measure_alloc",
        "black_box",
    }
)


def _case_fingerprint(clean_src: str, fns: dict[str, str], case_name: str) -> str:
    entry = _extract_case_entry(clean_src, case_name)
    if not entry:
        return ""
    parts = [entry]
    seen: set[str] = set()
    frontier = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", entry))
    for _depth in range(2):
        next_frontier: set[str] = set()
        for ident in sorted(frontier):
            if ident in seen or ident in HARNESS_DISPATCH_FNS:
                continue
            seen.add(ident)
            if ident in fns:
                body = fns[ident]
                parts.append(body)
                next_frontier.update(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", body))
        frontier = next_frontier
    # Also include `CaseKind::<Variant>` dispatch arm if present.
    for variant in sorted(set(re.findall(r"\bCaseKind::([A-Za-z_][A-Za-z0-9_]*)\b", entry))):
        for arm in re.findall(
            rf"CaseKind::{re.escape(variant)}\b[^,}}]*=>[^,}}]+", clean_src
        ):
            parts.append(_norm_ws(arm))
            for ident in sorted(set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", arm))):
                if ident in fns and ident not in seen and ident not in HARNESS_DISPATCH_FNS:
                    seen.add(ident)
                    parts.append(fns[ident])
    return "\n".join(parts)


def detect_changed_harness_rows(
    base_src: str, head_src: str, common_cases: list[str]
) -> list[str]:
    """Return common rows whose harness definition or handler changed between base and head."""
    clean_base = _strip_rust_line_comments(base_src)
    clean_head = _strip_rust_line_comments(head_src)
    if clean_base == clean_head:
        return []
    base_fns = _extract_rust_fns(clean_base)
    head_fns = _extract_rust_fns(clean_head)
    changed: list[str] = []
    for case in common_cases:
        fp_base = _case_fingerprint(clean_base, base_fns, case)
        fp_head = _case_fingerprint(clean_head, head_fns, case)
        if fp_base != fp_head:
            changed.append(case)
    return changed


def build_optional_allocator(work_dir: str) -> str | None:
    """Compile optional `icount_malloc.c` beside this script when present."""
    source = os.path.join(os.path.dirname(os.path.abspath(__file__)), "icount_malloc.c")
    if not os.path.isfile(source):
        return None
    built = os.path.join(work_dir, "icount_malloc.o")
    if " " in built:
        die(f"`{built}` goes into RUSTFLAGS and must not contain a space")
    cmd = ["cc", "-O2", "-fPIC", "-fno-builtin", "-c", source, "-o", built]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        die(f"`{' '.join(cmd)}` failed ({proc.returncode}): {proc.stderr.strip()}")
    return built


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
    *,
    allow_fail: bool = False,
) -> str | None:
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
        if allow_fail:
            return None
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
        if allow_fail:
            return None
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


def run_check_and_list(binary: str, side: str, *, allow_fail: bool = False) -> list[str] | None:
    for check_args in (["--check"], ["--alloc", "--check"]):
        proc = subprocess.run([binary, *check_args], capture_output=True, text=True)
        if proc.returncode != 0:
            if allow_fail:
                return None
            die(
                f"`{side}` `{' '.join(check_args)}` failed ({proc.returncode}): "
                f"{(proc.stderr or proc.stdout).strip()}"
            )
    proc = subprocess.run([binary, "--list"], capture_output=True, text=True)
    if proc.returncode != 0:
        if allow_fail:
            return None
        die(f"`{side}` `--list` failed ({proc.returncode}): {proc.stderr.strip()}")
    rows = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if not rows:
        if allow_fail:
            return None
        die(f"`{side}` `--list` returned zero cases")
    return rows


def partition_cases(
    base_cases: list[str], head_cases: list[str]
) -> tuple[list[str], list[str], list[str]]:
    """Split benchmark-listed case names into common, base-only, and head-only lists."""
    base_set = set(base_cases)
    head_set = set(head_cases)
    if len(base_set) != len(base_cases):
        die(f"`base` `--list` returned duplicate case names: {base_cases}")
    if len(head_set) != len(head_cases):
        die(f"`head` `--list` returned duplicate case names: {head_cases}")
    common = [c for c in head_cases if c in base_set]
    only_base = [c for c in base_cases if c not in head_set]
    only_head = [c for c in head_cases if c not in base_set]
    return common, only_base, only_head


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
        head_is_dirty = not (status_proc.returncode == 0 and not status_proc.stdout.strip())
        if not head_is_dirty:
            add_wt(head_tree, head_rev)
        else:
            head_tree = repo_root

        head_info = find_icount_target_info(head_tree, args.package or None)
        if not head_info:
            die(f"head tree `{head_tree}` does not declare bench target `icount`")
        head_pkg, head_benches_dir, head_icount_src_rel = head_info

        add_wt(base_tree, base_rev)
        base_info = find_icount_target_info(base_tree, args.package or None)
        if not base_info:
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
            base_info = head_info
        base_pkg, base_benches_dir, base_icount_src_rel = base_info

        host_triple = detect_host_triple()
        host_facts = collect_host_facts()
        resolve_shared_lock(head_tree, base_tree, repo_root, host_triple)

        alloc_obj = build_optional_allocator(work_dir)
        effective_rustflags = (
            f"{args.rustflags} -C link-arg={alloc_obj}" if alloc_obj else args.rustflags
        )

        base_built = build_icount_binary(
            "base",
            base_tree,
            base_pkg,
            os.path.join(work_dir, "target-base"),
            host_triple,
            effective_rustflags,
            args.cargo_features,
        )
        head_built = build_icount_binary(
            "head",
            head_tree,
            head_pkg,
            os.path.join(work_dir, "target-head"),
            host_triple,
            effective_rustflags,
            args.cargo_features,
        )
        assert base_built is not None and head_built is not None
        if os.path.samefile(base_built, head_built):
            die("base and head resolved to the exact same executable file")

        # Copy to equal-length paths so argv[0] and stack layout match identically.
        def stage_bin(tag: str, built: str) -> str:
            if len(tag) != 4:
                die(f"internal error: bin tag `{tag}` must be 4 chars")
            bdir = os.path.join(work_dir, f"bin-{tag}")
            os.makedirs(bdir, exist_ok=True)
            dst = os.path.join(bdir, "icount")
            shutil.copy2(built, dst)
            return dst

        base_own_bin = stage_bin("base", base_built)
        head_own_bin = stage_bin("head", head_built)

        if not self_mode:
            try:
                incompat = probe_base_protocol([base_own_bin])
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
                base_pkg, base_benches_dir, base_icount_src_rel = head_info
                resolve_shared_lock(head_tree, base_tree, repo_root, host_triple)
                base_built = build_icount_binary(
                    "base",
                    base_tree,
                    head_pkg,
                    os.path.join(work_dir, "target-base"),
                    host_triple,
                    effective_rustflags,
                    args.cargo_features,
                )
                assert base_built is not None
                if os.path.samefile(base_built, head_built):
                    die("base and head resolved to the exact same executable file")
                base_own_bin = stage_bin("base", base_built)

        # Own lists are ALWAYS checked before any harness overlay (Rule 3).
        base_own_cases = run_check_and_list(base_own_bin, "base")
        head_own_cases = run_check_and_list(head_own_bin, "head")
        assert base_own_cases is not None and head_own_cases is not None
        own_common, only_base, own_only_head = partition_cases(base_own_cases, head_own_cases)

        changed_harness_rows: list[str] = []
        harness_differs = False
        if not self_mode:
            harness_differs = harness_files_differ(
                base_tree, base_benches_dir, head_tree, head_benches_dir
            )
            if harness_differs:
                base_src_path = os.path.join(base_tree, base_icount_src_rel)
                head_src_path = os.path.join(head_tree, head_icount_src_rel)
                if os.path.isfile(base_src_path) and os.path.isfile(head_src_path):
                    with open(base_src_path, encoding="utf-8") as fh:
                        base_src_txt = fh.read()
                    with open(head_src_path, encoding="utf-8") as fh:
                        head_src_txt = fh.read()
                    changed_harness_rows = detect_changed_harness_rows(
                        base_src_txt, head_src_txt, own_common
                    )

        prod_changed: list[str] = []
        if not self_mode:
            changed_files = list_changed_files(
                repo_root, base_rev, head_rev, head_is_dirty=head_is_dirty
            )
            prod_changed = changed_production_files(changed_files)

        def make_head_overlay_tree(dst: str) -> None:
            if not head_is_dirty:
                add_wt(dst, head_rev)
            else:
                shutil.copytree(
                    head_tree,
                    dst,
                    ignore=shutil.ignore_patterns(".git", "target"),
                )

        cmp_base_bin = base_own_bin
        cmp_head_bin = head_own_bin
        common = list(own_common)
        only_head = list(own_only_head)
        enforce_limits = True
        limits_skip_reason = ""
        harness_note = ""

        if not self_mode:
            if not prod_changed and not args.overlay_head_icount and not args.require_exact_ir:
                enforce_limits = False
                limits_skip_reason = (
                    "no production files differ (src/, Cargo.toml, Cargo.lock, build.rs, toolchain); "
                    "regression limits do not apply (informational only)"
                )
                print(f"::notice::icount_run: {limits_skip_reason}", file=sys.stderr)
                harness_note = (
                    "no production files differ; each revision ran its own harness (informational)"
                )
            elif harness_differs or args.overlay_head_icount:
                # Rule 2: try head's harness over base first.
                base_ov_tree = os.path.join(work_dir, "base-ov")
                add_wt(base_ov_tree, base_rev)
                shutil.copy2(
                    os.path.join(head_tree, "Cargo.lock"),
                    os.path.join(base_ov_tree, "Cargo.lock"),
                )
                overlay_harness_dir(head_tree, head_benches_dir, base_ov_tree, base_benches_dir)
                base_ov_built = build_icount_binary(
                    "base-overlay",
                    base_ov_tree,
                    base_pkg,
                    os.path.join(work_dir, "target-bovl"),
                    host_triple,
                    effective_rustflags,
                    args.cargo_features,
                    allow_fail=not args.overlay_head_icount,
                )
                base_ov_cases: list[str] | None = None
                base_ov_bin = ""
                if base_ov_built is not None:
                    base_ov_bin = stage_bin("bovl", base_ov_built)
                    base_ov_cases = run_check_and_list(
                        base_ov_bin, "base-overlay", allow_fail=not args.overlay_head_icount
                    )

                if base_ov_cases is not None:
                    harness_note = "same harness on both sides: head harness laid over base"
                    print(f"::notice::icount_run: {harness_note}", file=sys.stderr)
                    cmp_base_bin = base_ov_bin
                    cmp_head_bin = head_own_bin
                    ov_common, _, ov_only_head = partition_cases(base_ov_cases, head_own_cases)
                    common = ov_common
                    only_head = ov_only_head
                else:
                    # Fallback: try base's harness over head.
                    head_ov_tree = os.path.join(work_dir, "head-ov")
                    make_head_overlay_tree(head_ov_tree)
                    shutil.copy2(
                        os.path.join(head_tree, "Cargo.lock"),
                        os.path.join(head_ov_tree, "Cargo.lock"),
                    )
                    overlay_harness_dir(
                        base_tree, base_benches_dir, head_ov_tree, head_benches_dir
                    )
                    head_ov_built = build_icount_binary(
                        "head-overlay",
                        head_ov_tree,
                        head_pkg,
                        os.path.join(work_dir, "target-hovl"),
                        host_triple,
                        effective_rustflags,
                        args.cargo_features,
                        allow_fail=True,
                    )
                    head_ov_cases: list[str] | None = None
                    head_ov_bin = ""
                    if head_ov_built is not None:
                        head_ov_bin = stage_bin("hovl", head_ov_built)
                        head_ov_cases = run_check_and_list(
                            head_ov_bin, "head-overlay", allow_fail=True
                        )

                    if head_ov_cases is not None:
                        harness_note = (
                            "head harness does not build on base; base harness laid over head "
                            "for common rows (head-only rows measured without a limit)"
                        )
                        print(f"::notice::icount_run: {harness_note}", file=sys.stderr)
                        cmp_base_bin = base_own_bin
                        cmp_head_bin = head_ov_bin
                        ov_set = set(head_ov_cases)
                        common = [c for c in own_common if c in ov_set]
                        only_head = list(own_only_head)
                    else:
                        harness_note = (
                            "neither harness builds on the other revision (public interface "
                            "changed); comparing each with its own harness"
                        )
                        limits_skip_reason = (
                            "public interface changed (neither harness builds on the other "
                            "revision); regression limits do not apply"
                        )
                        print(f"::notice::icount_run: {limits_skip_reason}", file=sys.stderr)
                        cmp_base_bin = base_own_bin
                        cmp_head_bin = head_own_bin
                        common = list(own_common)
                        only_head = list(own_only_head)
                        enforce_limits = False
            else:
                harness_note = "same harness on both sides (harness unchanged)"

        if not common and not only_base:
            die(f"base and head share no common icount cases ({base_own_cases} vs {head_own_cases})")

        missing_base = list(only_base)
        if args.filter:
            try:
                rx = re.compile(args.filter)
            except re.error as err:
                die(f"invalid `--filter` regex `{args.filter}`: {err}")
            common = [c for c in common if rx.search(c)]
            only_head = [c for c in only_head if rx.search(c)]
            missing_base = [c for c in missing_base if rx.search(c)]
            if not common and not only_head and not missing_base:
                die(f"`--filter {args.filter}` matched zero icount cases")

        alloc_base = run_alloc_deterministic(cmp_base_bin, "base")
        alloc_head_cmp = (
            run_alloc_deterministic(cmp_head_bin, "head")
            if cmp_head_bin != head_own_bin
            else None
        )
        alloc_head_own = run_alloc_deterministic(head_own_bin, "head")
        if alloc_head_cmp is None:
            alloc_head_cmp = alloc_head_own
        for case in common:
            if case not in alloc_head_cmp or case not in alloc_base:
                die(f"case `{case}` missing from `--alloc` output")
        for case in only_head:
            if case not in alloc_head_own:
                die(f"head-only case `{case}` missing from `--alloc` output")

        allowed_entries: list[dict[str, Any]] = []
        allowed_path = ""
        if getattr(args, "allowed_file", ""):
            allowed_path = os.path.abspath(args.allowed_file)
            if not os.path.isfile(allowed_path):
                die(f"`--allowed-file` does not exist: `{allowed_path}`")
            try:
                allowed_entries = load_allowed_file(allowed_path)
            except IcountError as err:
                die(str(err))
        else:
            default_allowed = os.path.join(head_tree, DEFAULT_ALLOWED_RELPATH)
            if os.path.isfile(default_allowed):
                allowed_path = default_allowed
                try:
                    allowed_entries = load_allowed_file(default_allowed)
                except IcountError as err:
                    die(str(err))

        cg_base: dict[str, dict[str, float]] = {}
        cg_head: dict[str, dict[str, float]] = {}
        cg_head_own: dict[str, dict[str, float]] = {}
        for idx, case in enumerate(common):
            cg_base[case] = run_callgrind_case(
                "base", cmp_base_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
            )
            cg_head[case] = run_callgrind_case(
                "head", cmp_head_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
            )
            if cmp_head_bin == head_own_bin:
                cg_head_own[case] = cg_head[case]
        head_only = [
            {
                "case": case,
                "callgrind": run_callgrind_case(
                    "head", head_own_bin, case, idx, args.k1, args.k2, cg_dir, args.timeout
                ),
                "alloc": alloc_head_own[case],
            }
            for idx, case in enumerate(only_head, start=len(common))
        ]
        for item in head_only:
            cg_head_own[item["case"]] = item["callgrind"]

        evaluation = evaluate_results(
            common,
            cg_base,
            cg_head,
            alloc_base,
            alloc_head_cmp,
            self_mode=self_mode,
            max_ir_regression_pct=args.max_ir_regression_pct,
            max_alloc_count_delta=args.max_alloc_count_delta,
            enforce_gate=args.enforce_gate,
            enforce_limits=enforce_limits,
            exact_ir=args.require_exact_ir,
            label=args.label,
            arch=host_facts["arch"],
            allowed=allowed_entries,
            missing_cases=missing_base,
        )

        release_doc: dict[str, Any] | None = None
        release_req = (getattr(args, "release_rev", "") or "").strip()
        if release_req:
            release_tag = (
                find_last_release_tag(repo_root) if release_req == "auto" else release_req
            )
            if not release_tag:
                reason = "no released git tag found; skipping release comparison"
                print(f"::notice::icount_run: {reason}", file=sys.stderr)
                release_doc = {"status": "skipped", "reason": reason}
            else:
                rel_rev = git_rev_parse(repo_root, release_tag)
                if rel_rev == head_rev:
                    reason = f"last release `{release_tag}` ({rel_rev[:12]}) is HEAD; skipping release comparison"
                    print(f"::notice::icount_run: {reason}", file=sys.stderr)
                    release_doc = {
                        "status": "skipped",
                        "tag": release_tag,
                        "rev": rel_rev,
                        "reason": reason,
                    }
                elif not self_mode and rel_rev == base_rev:
                    rel_eval = evaluate_results(
                        common,
                        cg_base,
                        cg_head,
                        alloc_base,
                        alloc_head_cmp,
                        self_mode=False,
                        max_ir_regression_pct=args.release_max_ir_regression_pct,
                        max_alloc_count_delta=args.max_alloc_count_delta,
                        enforce_gate=args.enforce_gate,
                        enforce_limits=enforce_limits,
                        exact_ir=False,
                        label=args.label,
                        arch=host_facts["arch"],
                        allowed=allowed_entries,
                        missing_cases=missing_base,
                    )
                    release_doc = {
                        "status": "compared",
                        "tag": release_tag,
                        "rev": rel_rev,
                        "reused_base": True,
                        "max_ir_regression_pct": args.release_max_ir_regression_pct,
                        "only_release": only_base,
                        "harness_note": harness_note,
                        "limits_skip_reason": limits_skip_reason,
                        "changed_harness_rows": changed_harness_rows,
                        "evaluation": rel_eval,
                    }
                else:
                    rel_tree = os.path.join(work_dir, "rtag")
                    add_wt(rel_tree, rel_rev)
                    rel_info = find_icount_target_info(
                        rel_tree, args.package or None, allow_fail=True
                    )
                    if not rel_info:
                        reason = (
                            f"last release `{release_tag}` ({rel_rev[:12]}) has none of the "
                            "current icount rows (no `icount` bench target); continuing"
                        )
                        print(f"::notice::icount_run: {reason}", file=sys.stderr)
                        release_doc = {
                            "status": "skipped",
                            "tag": release_tag,
                            "rev": rel_rev,
                            "reason": reason,
                        }
                    else:
                        rel_pkg, rel_benches_dir, rel_icount_src_rel = rel_info
                        resolve_shared_lock(head_tree, rel_tree, repo_root, host_triple)
                        rel_built = build_icount_binary(
                            "release",
                            rel_tree,
                            rel_pkg,
                            os.path.join(work_dir, "target-rtag"),
                            host_triple,
                            effective_rustflags,
                            args.cargo_features,
                        )
                        assert rel_built is not None
                        rel_own_bin = stage_bin("rtag", rel_built)
                        try:
                            rel_incompat = probe_base_protocol([rel_own_bin])
                        except IcountError as err:
                            die(str(err))
                        if rel_incompat is not None:
                            reason = (
                                f"last release `{release_tag}` ({rel_rev[:12]}) has none of the "
                                f"current icount rows ({rel_incompat}); continuing"
                            )
                            print(f"::notice::icount_run: {reason}", file=sys.stderr)
                            release_doc = {
                                "status": "skipped",
                                "tag": release_tag,
                                "rev": rel_rev,
                                "reason": reason,
                            }
                        else:
                            rel_own_cases = run_check_and_list(rel_own_bin, "release")
                            assert rel_own_cases is not None
                            rel_own_common, rel_only_base, _ = partition_cases(
                                rel_own_cases, head_own_cases
                            )
                            rel_harness_differs = harness_files_differ(
                                rel_tree, rel_benches_dir, head_tree, head_benches_dir
                            )
                            rel_changed_rows: list[str] = []
                            if rel_harness_differs:
                                rel_src_path = os.path.join(rel_tree, rel_icount_src_rel)
                                head_src_path = os.path.join(head_tree, head_icount_src_rel)
                                if os.path.isfile(rel_src_path) and os.path.isfile(head_src_path):
                                    with open(rel_src_path, encoding="utf-8") as fh:
                                        rel_src_txt = fh.read()
                                    with open(head_src_path, encoding="utf-8") as fh:
                                        head_src_txt = fh.read()
                                    rel_changed_rows = detect_changed_harness_rows(
                                        rel_src_txt, head_src_txt, rel_own_common
                                    )

                            rel_prod_changed = changed_production_files(
                                list_changed_files(
                                    repo_root, rel_rev, head_rev, head_is_dirty=head_is_dirty
                                )
                            )
                            rel_cmp_bin = rel_own_bin
                            rel_head_cmp_bin = head_own_bin
                            rel_common = list(rel_own_common)
                            rel_enforce_limits = True
                            rel_limits_skip_reason = ""
                            rel_harness_note = ""

                            if not rel_prod_changed:
                                rel_enforce_limits = False
                                rel_limits_skip_reason = (
                                    "no production files differ since last release; "
                                    "release regression limits do not apply (informational only)"
                                )
                                print(f"::notice::icount_run: {rel_limits_skip_reason}", file=sys.stderr)
                                rel_harness_note = (
                                    "no production files differ since last release; "
                                    "each revision ran its own harness"
                                )
                            elif rel_harness_differs:
                                rel_ov_tree = os.path.join(work_dir, "rtag-ov")
                                add_wt(rel_ov_tree, rel_rev)
                                shutil.copy2(
                                    os.path.join(head_tree, "Cargo.lock"),
                                    os.path.join(rel_ov_tree, "Cargo.lock"),
                                )
                                overlay_harness_dir(
                                    head_tree, head_benches_dir, rel_ov_tree, rel_benches_dir
                                )
                                rel_ov_built = build_icount_binary(
                                    "release-overlay",
                                    rel_ov_tree,
                                    rel_pkg,
                                    os.path.join(work_dir, "target-rovl"),
                                    host_triple,
                                    effective_rustflags,
                                    args.cargo_features,
                                    allow_fail=True,
                                )
                                rel_ov_cases: list[str] | None = None
                                rel_ov_bin = ""
                                if rel_ov_built is not None:
                                    rel_ov_bin = stage_bin("rovl", rel_ov_built)
                                    rel_ov_cases = run_check_and_list(
                                        rel_ov_bin, "release-overlay", allow_fail=True
                                    )
                                if rel_ov_cases is not None:
                                    rel_harness_note = (
                                        "same harness on both sides: head harness laid over release"
                                    )
                                    rel_cmp_bin = rel_ov_bin
                                    rel_head_cmp_bin = head_own_bin
                                    rel_common, _, _ = partition_cases(
                                        rel_ov_cases, head_own_cases
                                    )
                                else:
                                    hrel_ov_tree = os.path.join(work_dir, "hrel-ov")
                                    make_head_overlay_tree(hrel_ov_tree)
                                    shutil.copy2(
                                        os.path.join(head_tree, "Cargo.lock"),
                                        os.path.join(hrel_ov_tree, "Cargo.lock"),
                                    )
                                    overlay_harness_dir(
                                        rel_tree, rel_benches_dir, hrel_ov_tree, head_benches_dir
                                    )
                                    hrel_ov_built = build_icount_binary(
                                        "head-release-overlay",
                                        hrel_ov_tree,
                                        head_pkg,
                                        os.path.join(work_dir, "target-hrov"),
                                        host_triple,
                                        effective_rustflags,
                                        args.cargo_features,
                                        allow_fail=True,
                                    )
                                    hrel_ov_cases: list[str] | None = None
                                    hrel_ov_bin = ""
                                    if hrel_ov_built is not None:
                                        hrel_ov_bin = stage_bin("hrov", hrel_ov_built)
                                        hrel_ov_cases = run_check_and_list(
                                            hrel_ov_bin, "head-release-overlay", allow_fail=True
                                        )
                                    if hrel_ov_cases is not None:
                                        rel_harness_note = (
                                            "head harness does not build on release; release "
                                            "harness laid over head for common rows"
                                        )
                                        rel_cmp_bin = rel_own_bin
                                        rel_head_cmp_bin = hrel_ov_bin
                                        hrov_set = set(hrel_ov_cases)
                                        rel_common = [c for c in rel_own_common if c in hrov_set]
                                    else:
                                        rel_harness_note = (
                                            "neither harness builds on the other revision "
                                            "(public interface changed since release); comparing "
                                            "each with its own harness"
                                        )
                                        rel_limits_skip_reason = (
                                            "public interface changed since release (neither "
                                            "harness builds on the other); release regression "
                                            "limits do not apply"
                                        )
                                        print(
                                            f"::notice::icount_run: {rel_limits_skip_reason}",
                                            file=sys.stderr,
                                        )
                                        rel_cmp_bin = rel_own_bin
                                        rel_head_cmp_bin = head_own_bin
                                        rel_common = list(rel_own_common)
                                        rel_enforce_limits = False
                            else:
                                rel_harness_note = "same harness on both sides (harness unchanged)"

                            rel_missing = list(rel_only_base)
                            if args.filter:
                                rx_rel = re.compile(args.filter)
                                rel_common = [c for c in rel_common if rx_rel.search(c)]
                                rel_missing = [c for c in rel_missing if rx_rel.search(c)]
                            if not rel_common and not rel_missing:
                                reason = (
                                    f"last release `{release_tag}` ({rel_rev[:12]}) has none of "
                                    "the current icount rows; continuing"
                                )
                                print(f"::notice::icount_run: {reason}", file=sys.stderr)
                                release_doc = {
                                    "status": "skipped",
                                    "tag": release_tag,
                                    "rev": rel_rev,
                                    "reason": reason,
                                }
                            else:
                                alloc_rel = run_alloc_deterministic(rel_cmp_bin, "release")
                                alloc_rel_head = (
                                    alloc_head_own
                                    if rel_head_cmp_bin == head_own_bin
                                    else run_alloc_deterministic(rel_head_cmp_bin, "head-release")
                                )
                                for case in rel_common:
                                    if case not in alloc_rel or case not in alloc_rel_head:
                                        die(
                                            f"case `{case}` missing from release/head `--alloc` output"
                                        )
                                cg_rel: dict[str, dict[str, float]] = {}
                                cg_rel_head: dict[str, dict[str, float]] = {}
                                for idx, case in enumerate(rel_common):
                                    cg_rel[case] = run_callgrind_case(
                                        "rtag",
                                        rel_cmp_bin,
                                        case,
                                        idx,
                                        args.k1,
                                        args.k2,
                                        cg_dir,
                                        args.timeout,
                                    )
                                    if rel_head_cmp_bin == head_own_bin and case in cg_head_own:
                                        cg_rel_head[case] = cg_head_own[case]
                                    else:
                                        cg_rel_head[case] = run_callgrind_case(
                                            "hrel",
                                            rel_head_cmp_bin,
                                            case,
                                            idx,
                                            args.k1,
                                            args.k2,
                                            cg_dir,
                                            args.timeout,
                                        )
                                rel_eval = evaluate_results(
                                    rel_common,
                                    cg_rel,
                                    cg_rel_head,
                                    alloc_rel,
                                    alloc_rel_head,
                                    self_mode=False,
                                    max_ir_regression_pct=args.release_max_ir_regression_pct,
                                    max_alloc_count_delta=args.max_alloc_count_delta,
                                    enforce_gate=args.enforce_gate,
                                    enforce_limits=rel_enforce_limits,
                                    exact_ir=False,
                                    label=args.label,
                                    arch=host_facts["arch"],
                                    allowed=allowed_entries,
                                    missing_cases=rel_missing,
                                )
                                release_doc = {
                                    "status": "compared",
                                    "tag": release_tag,
                                    "rev": rel_rev,
                                    "reused_base": False,
                                    "max_ir_regression_pct": args.release_max_ir_regression_pct,
                                    "only_release": rel_only_base,
                                    "harness_note": rel_harness_note,
                                    "limits_skip_reason": rel_limits_skip_reason,
                                    "changed_harness_rows": rel_changed_rows,
                                    "evaluation": rel_eval,
                                }

        doc: dict[str, Any] = {
            "meta": {
                "mode": mode,
                "self_mode": self_mode,
                "fallback_reason": fallback_reason,
                "harness_note": harness_note,
                "limits_skip_reason": limits_skip_reason,
                "changed_harness_rows": changed_harness_rows,
                "production_files_changed": prod_changed,
                "label": args.label,
                "base_rev": base_rev,
                "head_rev": head_rev,
                "k1": args.k1,
                "k2": args.k2,
                "host_triple": host_triple,
                "host": host_facts,
                "only_base": only_base,
                "allowed_file": allowed_path,
                "gate": {
                    "max_ir_regression_pct": args.max_ir_regression_pct,
                    "release_max_ir_regression_pct": args.release_max_ir_regression_pct,
                    "max_alloc_count_delta": args.max_alloc_count_delta,
                    "enforce_gate": args.enforce_gate,
                    "enforce_limits": enforce_limits,
                    "exact_ir": args.require_exact_ir,
                },
            },
            "evaluation": evaluation,
            "head_only": head_only,
            "release": release_doc,
        }

        if args.json_out:
            write_json(args.json_out, doc)
        if args.csv_out:
            write_csv(args.csv_out, doc)

        sys.stdout.write(render_markdown(doc))
        release_passed = (
            release_doc is None
            or release_doc.get("status") != "compared"
            or bool(release_doc["evaluation"]["passed"])
        )
        return 0 if (evaluation["passed"] and release_passed) else 1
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
        common, only_base, only_head = partition_cases(
            ["shared_a", "old_only", "shared_b"],
            ["shared_b", "new_only", "shared_a"],
        )
        expect(
            "partition_cases separates common, base-only, and head-only cases",
            common == ["shared_b", "shared_a"]
            and only_base == ["old_only"]
            and only_head == ["new_only"],
            f"{common=} {only_base=} {only_head=}",
        )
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

        # Default PR gate is 1.0% Ir and release gate is 2.0% Ir.
        expect(
            "default PR limit is 1.0% and release limit is 2.0%",
            DEFAULT_MAX_IR_REGRESSION_PCT == 1.0
            and DEFAULT_RELEASE_MAX_IR_REGRESSION_PCT == 2.0,
        )

        cg_pr_ok = {"version_scan": dict(diff, Ir=1009.0), "name_alloc": dict(diff, Ir=1990.0)}
        res_pr_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_pr_ok,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=DEFAULT_MAX_IR_REGRESSION_PCT,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +0.9% Ir & 0 alloc passes 1.0% PR gate", res_pr_ok["passed"])

        # A/B +1.5% Ir fails 1.0% PR gate, passes 2.0% release gate.
        cg_ab_ok = {"version_scan": dict(diff, Ir=1015.0), "name_alloc": dict(diff, Ir=1980.0)}
        res_pr_fail = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_ok,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=DEFAULT_MAX_IR_REGRESSION_PCT,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +1.5% Ir fails 1.0% PR gate", not res_pr_fail["passed"])

        res_ab_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_ok,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=DEFAULT_RELEASE_MAX_IR_REGRESSION_PCT,
            max_alloc_count_delta=0,
            enforce_gate=True,
        )
        expect("A/B +1.5% Ir & 0 alloc passes 2.0% release gate", res_ab_ok["passed"])

        # allowed.toml parsing, validation, fallback parser parity, and precedence.
        allow_text = (
            "# comment line\n"
            "[[allow]]\n"
            'row = "version_scan"\n'
            'processor = "ubuntu-x86_64"\n'
            "percent = 2.0\n"
            'reason = "Expected extra check for version boundary."\n'
            "[[allow]]\n"
            'row = "version_scan"\n'
            'processor = "x86_64"\n'
            "percent = 1.6\n"
            'reason = "Arch-wide fallback limit."\n'
            "[[allow]]\n"
            'row = "version_scan"\n'
            'processor = "*"\n'
            "percent = 1.2\n"
            'reason = "Wildcard fallback limit."\n'
        )
        parsed_allow = parse_allowed_toml(allow_text, "allowed.toml")
        fallback_doc = _parse_allowed_toml_fallback(allow_text, "allowed.toml")
        expect(
            "allowed.toml parses and fallback parser matches",
            len(parsed_allow) == 3 and len(fallback_doc.get("allow", [])) == 3,
            f"{parsed_allow=} {fallback_doc=}",
        )
        expect("empty/comment-only allowed.toml yields empty list", parse_allowed_toml("# empty\n", "a") == [])
        lim_lbl, _ = resolve_ir_limit("version_scan", "ubuntu-x86_64", "x86_64", 1.0, parsed_allow)
        lim_arch, _ = resolve_ir_limit("version_scan", "other-x86", "x86_64", 1.0, parsed_allow)
        lim_wild, _ = resolve_ir_limit("version_scan", "ubuntu-aarch64", "aarch64", 1.0, parsed_allow)
        expect(
            "allowed.toml precedence is label > arch > *",
            lim_lbl == 2.0 and lim_arch == 1.6 and lim_wild == 1.2,
            f"{lim_lbl=} {lim_arch=} {lim_wild=}",
        )
        res_allowed_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_ok,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            label="ubuntu-x86_64",
            arch="x86_64",
            allowed=parsed_allow,
        )
        expect(
            "allowed.toml allows +1.5% Ir under 2.0% entry",
            res_allowed_ok["passed"] and len(res_allowed_ok["applied_allows"]) == 1,
            str(res_allowed_ok),
        )
        res_allowed_alloc_fail = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_ab_ok,
            al_a,
            al_drift,
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            label="ubuntu-x86_64",
            arch="x86_64",
            allowed=parsed_allow,
        )
        expect(
            "allowed.toml never exempts +1 allocation",
            not res_allowed_alloc_fail["passed"],
        )
        for bad_name, bad_toml in (
            ("unknown key", '[[allow]]\nrow="a"\narch="x86_64"\npercent=2.0\nreason="ok"\n'),
            ("non-positive percent", '[[allow]]\nrow="a"\nprocessor="*"\npercent=0.0\nreason="ok"\n'),
            ("empty reason", '[[allow]]\nrow="a"\nprocessor="*"\npercent=2.0\nreason=" "\n'),
            (
                "duplicate pair",
                '[[allow]]\nrow="a"\nprocessor="*"\npercent=2.0\nreason="r1"\n'
                '[[allow]]\nrow="a"\nprocessor="*"\npercent=3.0\nreason="r2"\n',
            ),
        ):
            try:
                parse_allowed_toml(bad_toml, "bad.toml")
                expect(f"malformed allowed.toml ({bad_name}) fails", False, "unexpectedly succeeded")
            except IcountError:
                expect(f"malformed allowed.toml ({bad_name}) fails", True)

        # find_last_release_tag picks highest stable tag and ignores prereleases.
        tag_repo = os.path.join(root, "tag-repo")
        os.makedirs(tag_repo, exist_ok=True)
        git_env = dict(
            os.environ,
            GIT_AUTHOR_NAME="t",
            GIT_AUTHOR_EMAIL="t@example.com",
            GIT_COMMITTER_NAME="t",
            GIT_COMMITTER_EMAIL="t@example.com",
        )
        subprocess.run(["git", "init", "-q", tag_repo], check=True)
        with open(os.path.join(tag_repo, "f"), "w", encoding="utf-8") as handle:
            handle.write("x\n")
        subprocess.run(["git", "-C", tag_repo, "add", "f"], check=True)
        subprocess.run(
            ["git", "-C", tag_repo, "commit", "-q", "--no-gpg-sign", "-m", "init"],
            check=True,
            env=git_env,
        )
        for tag in ("0.9", "0.11", "v0.23.0", "v0.24.0-rc.1"):
            subprocess.run(["git", "-C", tag_repo, "tag", tag], check=True)
        picked_tag = find_last_release_tag(tag_repo)
        expect(
            "find_last_release_tag selects highest stable tag and skips rc",
            picked_tag == "v0.23.0",
            f"got {picked_tag!r}",
        )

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

        # Disappeared row (present on base, missing on head) fails the gate.
        res_missing_fail = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_a,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            missing_cases=["removed_row"],
        )
        expect(
            "disappeared row fails enforced gate",
            not res_missing_fail["passed"]
            and res_missing_fail["overall"] == "FAIL"
            and res_missing_fail["missing_cases"] == ["removed_row"]
            and any("removed_row" in item and "disappeared" in item for item in res_missing_fail["failures"]),
            str(res_missing_fail),
        )
        res_missing_warn = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            cg_a,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=False,
            missing_cases=["removed_row"],
        )
        expect(
            "disappeared row downgrades to WARN when enforce_gate=False",
            res_missing_warn["passed"] and res_missing_warn["overall"] == "WARN",
            str(res_missing_warn),
        )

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
                    "max_ir_regression_pct": 1.0,
                    "release_max_ir_regression_pct": 2.0,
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
            "release": {
                "status": "skipped",
                "tag": "0.11",
                "rev": "b" * 40,
                "reason": "last release `0.11` has none of the current icount rows; continuing",
            },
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
        expect("Markdown renders one-line release skip notice", "last release `0.11`" in md, md)
        doc_rel_compared = dict(
            doc,
            evaluation=res_allowed_ok,
            release={
                "status": "compared",
                "tag": "v0.23.0",
                "rev": "c" * 40,
                "max_ir_regression_pct": 2.0,
                "evaluation": res_ab_ok,
            },
        )
        md_rel = render_markdown(doc_rel_compared)
        expect(
            "Markdown renders release comparison table and allowed.toml section",
            "Last Release Comparison (`v0.23.0`" in md_rel and "Allowed Exceptions" in md_rel,
            md_rel,
        )
        expect("Markdown renders a case that only head has", "| `new\\|case` | 1,234.5 |" in md, md)
        expect("CSV and JSON files written", os.path.isfile(csv_p) and os.path.isfile(json_p))

        # Production-file detection tests.
        expect(
            "is_production_file classifies src, manifests, lock, build.rs, and toolchain",
            is_production_file("src/lib.rs")
            and is_production_file("radex/src/iter.rs")
            and is_production_file("Cargo.toml")
            and is_production_file("bench/Cargo.toml")
            and is_production_file("Cargo.lock")
            and is_production_file("build.rs")
            and is_production_file("rust-toolchain.toml")
            and is_production_file(".cargo/config.toml")
            and not is_production_file("benches/icount.rs")
            and not is_production_file("ci/bench/icount_run.py")
            and not is_production_file(".github/workflows/benchmark.yml")
            and not is_production_file("README.md")
            and not is_production_file("tests/integration.rs"),
        )

        # Informational mode (enforce_limits=False): Ir/alloc deltas do not fail, missing row still fails.
        res_info_ok = evaluate_results(
            ["version_scan", "name_alloc"],
            cg_a,
            {"version_scan": dict(diff, Ir=1100.0), "name_alloc": dict(diff, Ir=2000.0)},
            al_a,
            {
                "version_scan": {"alloc_count": 2, "alloc_bytes": 16, "peak_bytes": 16},
                "name_alloc": al_a["name_alloc"],
            },
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            enforce_limits=False,
        )
        expect(
            "enforce_limits=False passes despite +10% Ir and +2 allocs (INFO rows)",
            res_info_ok["passed"]
            and res_info_ok["overall"] == "PASS"
            and all(r["status"] == "INFO" for r in res_info_ok["rows"]),
            str(res_info_ok),
        )
        res_info_missing = evaluate_results(
            ["version_scan"],
            cg_a,
            cg_a,
            al_a,
            al_a,
            self_mode=False,
            max_ir_regression_pct=1.0,
            max_alloc_count_delta=0,
            enforce_gate=True,
            enforce_limits=False,
            missing_cases=["name_alloc"],
        )
        expect(
            "enforce_limits=False still fails RED on disappeared row",
            not res_info_missing["passed"]
            and res_info_missing["overall"] == "FAIL"
            and any("disappeared" in f for f in res_info_missing["failures"]),
            str(res_info_missing),
        )

        # Changed harness row detection.
        src_base = """
        fn row_a() -> u64 { 1 }
        fn row_b() -> u64 { helper_b() }
        fn helper_b() -> u64 { 2 }
        const CASES: &[Case] = &[
            Case { name: "a", func: row_a },
            Case { name: "b", func: row_b },
        ];
        """
        src_head = """
        fn row_a() -> u64 { 1 } // comment only
        fn row_b() -> u64 { helper_b() }
        fn helper_b() -> u64 { 42 }
        fn row_c() -> u64 { 3 }
        const CASES: &[Case] = &[
            Case { name: "a", func: row_a },
            Case { name: "b", func: row_b },
            Case { name: "c", func: row_c },
        ];
        """
        changed_rows = detect_changed_harness_rows(src_base, src_head, ["a", "b"])
        expect(
            "detect_changed_harness_rows flags modified row_b and ignores comment-only row_a",
            changed_rows == ["b"],
            str(changed_rows),
        )

        # Markdown renders harness note, limits-skip reason, and changed harness rows.
        doc_info = {
            "meta": {
                **doc["meta"],
                "mode": "ab",
                "self_mode": False,
                "harness_note": "no production files differ; each revision ran its own harness",
                "limits_skip_reason": "no production files differ; regression limits do not apply",
                "changed_harness_rows": ["version_scan"],
                "gate": {**doc["meta"]["gate"], "enforce_limits": False},
            },
            "evaluation": res_info_ok,
            "head_only": [],
            "release": None,
        }
        md_info = render_markdown(doc_info)
        expect(
            "Markdown renders limits-skip reason, harness note, and changed harness rows",
            "no production files differ" in md_info
            and "rows changed in the harness" in md_info
            and "`version_scan`" in md_info,
            md_info,
        )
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
        "--release-rev",
        default=os.environ.get("ICOUNT_RELEASE_REV", ""),
        help="Optional git ref/tag (or 'auto') for a second comparison against the last release",
    )
    parser.add_argument(
        "--release-max-ir-regression-pct",
        type=float,
        default=float(
            os.environ.get("ICOUNT_RELEASE_MAX_IR_REGRESSION_PCT")
            or DEFAULT_RELEASE_MAX_IR_REGRESSION_PCT
        ),
    )
    parser.add_argument(
        "--allowed-file",
        default=os.environ.get("ICOUNT_ALLOWED_FILE", ""),
        help="Optional path to allowed.toml (defaults to ci/bench/allowed.toml if present)",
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
