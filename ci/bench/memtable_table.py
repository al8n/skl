#!/usr/bin/env python3
"""Compare each `benches/memtable.rs` `skl*` row against the fastest non-`skl` map.

Reads Criterion estimate trees (single baseline or multi-round `ab_bench.sh` outputs),
`ci/bench/ab_compare.py` JSON outputs, `ci/bench/summarize_matrix.py` JSON outputs, or
raw matrix leg artifact directories. For every `<work>/<keys>/<entries>` row of
`benches/memtable.rs`, divides each present `skl*` map time by the lowest non-`skl`
competitor time in that exact row (`ratio < 1.00x` means `skl` is faster), prints a
Markdown report for stdout / `$GITHUB_STEP_SUMMARY`, and optionally writes CSV and JSON.

Python 3.9+ standard library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import re
import statistics
import sys
from typing import Any

# Keep imports bytecode-free so the tree never collects __pycache__ artifacts.
sys.dont_write_bytecode = True
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import ab_compare  # noqa: E402

DASH = "—"

WORK_ORDER = (
    "insert_random",
    "insert_ordered",
    "get_hit",
    "get_miss",
    "scan",
    "range",
    "scan_back",
    "range_short",
    "write_4_threads",
    "write_1_read_3_threads",
)
KEYS_ORDER = ("random16", "shared24", "user")
SKL_ORDER = (
    "skl",
    "skl_mvcc",
    "skl_with",
    "skl_by",
    "skl_ttl",
    "skl_list",
    "skl_list_writer",
    "skl_list_mvcc",
)
PLATFORM_ORDER = (
    "ubuntu-x86_64",
    "ubuntu-aarch64",
    "macos-aarch64",
    "windows-x86_64",
    "windows-aarch64",
)
REQUIRED_MACHINE_FIELDS = ("label", "os", "arch", "cpu", "rustc", "head")

_HEAD_ROUND_RE = re.compile(r"^head_r([1-9][0-9]*)$")
_HEAD1_ROUND_RE = re.compile(r"^head1_r([1-9][0-9]*)$")

CSV_HEADER = [
    "label",
    "host",
    "work",
    "keys",
    "entries",
    "row",
    "skl_map",
    "skl_ns",
    "best_other",
    "best_other_ns",
    "ratio",
    "competitors",
]


class TableError(ValueError):
    """Raised when benchmark inputs are missing, malformed, or inconsistent."""


def die(message: str) -> None:
    print(f"::error::memtable_table: {message}", file=sys.stderr)
    sys.exit(1)


def _rank_key(name: str, order: tuple[str, ...]) -> tuple[int, str]:
    try:
        return (order.index(name), name)
    except ValueError:
        return (len(order), name)


def work_order_key(work: str) -> tuple[int, str]:
    return _rank_key(work, WORK_ORDER)


def keys_order_key(keys: str) -> tuple[int, str]:
    return _rank_key(keys, KEYS_ORDER)


def skl_order_key(skl_map: str) -> tuple[int, str]:
    return _rank_key(skl_map, SKL_ORDER)


def platform_order_key(label: str) -> tuple[int, str]:
    return _rank_key(label, PLATFORM_ORDER)


def is_skl_map(map_name: str) -> bool:
    return map_name == "skl" or map_name.startswith("skl_")


def parse_memtable_id(full_id: str) -> tuple[str, str, int, str] | None:
    """Parse `<work>/<keys>/<entries>/<map>` from `benches/memtable.rs`, or return None."""
    parts = full_id.split("/")
    if len(parts) != 4:
        return None
    work, keys, entries_raw, map_name = parts
    if not (work and keys and entries_raw and map_name):
        return None
    if not entries_raw.isascii() or not entries_raw.isdigit():
        return None
    entries = int(entries_raw)
    if entries <= 0:
        return None
    return work, keys, entries, map_name


def _validate_positive_int(value: object, context: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise TableError(f"expected positive integer for {context}, got `{value!r}`")
    return value


def load_criterion_timings(
    criterion_home: str,
    *,
    meta: dict[str, Any] | None = None,
    mode: str | None = None,
    rounds: int | None = None,
    baseline: str | None = None,
) -> tuple[dict[str, float], str, int, str]:
    """Load `{full_id: median_ns}` from a Criterion output tree.

    Returns `(timings, source_description, round_count, baseline_label)`.
    """
    if not os.path.isdir(criterion_home):
        raise TableError(f"criterion directory does not exist: `{criterion_home}`")

    if baseline:
        if mode is not None or rounds is not None:
            raise TableError("`--baseline` cannot be combined with `--mode` or `--rounds`")
        try:
            loaded = ab_compare.load_baseline(criterion_home, baseline)
        except ab_compare.CompareError as err:
            raise TableError(str(err)) from err
        if not loaded:
            raise TableError(f"no `{baseline}` results under `{criterion_home}`")
        return (
            {fid: vals[0] for fid, vals in loaded.items()},
            f"Criterion baseline `{baseline}`",
            1,
            baseline,
        )

    if meta is not None or mode is not None or rounds is not None:
        meta_doc = meta or {}
        resolved_mode = mode or str(meta_doc.get("mode") or "ab")
        if resolved_mode not in ("ab", "ab-control", "head-only"):
            raise TableError(f"unsupported benchmark mode `{resolved_mode}`")
        raw_rounds = rounds if rounds is not None else meta_doc.get("rounds", 2)
        resolved_rounds = _validate_positive_int(raw_rounds, "rounds")
        side = ab_compare.HEAD1 if resolved_mode == "ab-control" else ab_compare.HEAD
        try:
            per_round = ab_compare.load_rounds(criterion_home, side, resolved_rounds)
        except ab_compare.CompareError as err:
            raise TableError(str(err)) from err
        timings = {
            fid: statistics.median(entry[0] for entry in entries)
            for fid, entries in per_round.items()
        }
        bl_label = f"{side}_r1..r{resolved_rounds}"
        return (
            timings,
            f"{resolved_rounds} `{side}` round(s) from Criterion (`{resolved_mode}`)",
            resolved_rounds,
            bl_label,
        )

    # Auto-detect Criterion baselines when neither --meta nor explicit mode/rounds/baseline is given.
    head1_rounds: set[int] = set()
    head_rounds: set[int] = set()
    has_new = False
    for dirpath, _dirnames, filenames in os.walk(criterion_home):
        if "estimates.json" not in filenames:
            continue
        base = os.path.basename(dirpath)
        m1 = _HEAD1_ROUND_RE.match(base)
        if m1:
            head1_rounds.add(int(m1.group(1)))
            continue
        m0 = _HEAD_ROUND_RE.match(base)
        if m0:
            head_rounds.add(int(m0.group(1)))
            continue
        if base == "new":
            has_new = True

    if head1_rounds:
        max_r = max(head1_rounds)
        missing = sorted(set(range(1, max_r + 1)) - head1_rounds)
        if missing:
            raise TableError(
                f"incomplete `head1_r*` rounds under `{criterion_home}`: missing round(s) {missing}"
            )
        return load_criterion_timings(criterion_home, mode="ab-control", rounds=max_r)
    if head_rounds:
        max_r = max(head_rounds)
        missing = sorted(set(range(1, max_r + 1)) - head_rounds)
        if missing:
            raise TableError(
                f"incomplete `head_r*` rounds under `{criterion_home}`: missing round(s) {missing}"
            )
        return load_criterion_timings(criterion_home, mode="ab", rounds=max_r)
    if has_new:
        return load_criterion_timings(criterion_home, baseline="new")
    raise TableError(f"no Criterion head or `new` estimates found under `{criterion_home}`")


def _extract_ab_rows(rows_obj: object, context: str) -> dict[str, float]:
    if not isinstance(rows_obj, list):
        raise TableError(f"`rows` must be a list in {context}")
    timings: dict[str, float] = {}
    for idx, row in enumerate(rows_obj):
        if not isinstance(row, dict):
            raise TableError(f"row {idx} is not an object in {context}")
        fid = row.get("id")
        if not isinstance(fid, str) or not fid.strip():
            raise TableError(f"row {idx} has missing or empty `id` in {context}")
        if fid in timings:
            raise TableError(f"duplicate benchmark id `{fid}` in {context}")
        try:
            ns = ab_compare.parse_positive_ns(row.get("head_ns"), f"{context} row `{fid}`")
        except ab_compare.CompareError as err:
            raise TableError(str(err)) from err
        timings[fid] = ns
    return timings


def load_ab_json(path: str) -> tuple[dict[str, float], dict[str, Any]]:
    """Load `{full_id: head_ns}` and metadata from `ab_compare.py --json-out`."""
    try:
        with open(path, encoding="utf-8") as handle:
            doc = json.load(handle)
    except (OSError, ValueError) as err:
        raise TableError(f"cannot read `{path}`: {err}") from err
    if not isinstance(doc, dict):
        raise TableError(f"`{path}` must contain a JSON object")
    if "rows" not in doc:
        raise TableError(f"`{path}` is missing required key `rows`")
    timings = _extract_ab_rows(doc["rows"], f"`{path}`")
    raw_rounds = doc.get("rounds", 1)
    rounds = _validate_positive_int(raw_rounds, f"`{path}` rounds")
    meta = {
        "label": str(doc.get("label") or ""),
        "host": str(doc.get("host") or ""),
        "head_rev": str(doc.get("head_rev") or ""),
        "rounds": rounds,
        "source": f"`ab_compare` JSON (`{os.path.basename(path)}`)",
        "baseline": "head_ns",
    }
    return timings, meta


def evaluate_memtable(
    timings: dict[str, float],
    *,
    label: str = "",
    host: str = "",
    head_rev: str = "",
    source: str = "",
    rounds: int = 1,
    baseline: str = "",
) -> dict[str, Any]:
    """Group `benches/memtable.rs` timings by row and divide each `skl*` map by best non-`skl`."""
    grouped: dict[tuple[str, str, int], dict[str, float]] = {}
    skipped_non_memtable = 0

    for full_id, ns in timings.items():
        try:
            validated_ns = ab_compare.parse_positive_ns(ns, f"benchmark `{full_id}`")
        except ab_compare.CompareError as err:
            raise TableError(str(err)) from err
        parsed = parse_memtable_id(full_id)
        if parsed is None:
            skipped_non_memtable += 1
            continue
        work, keys, entries, map_name = parsed
        key = (work, keys, entries)
        bucket = grouped.setdefault(key, {})
        if map_name in bucket:
            raise TableError(
                f"duplicate parsed memtable entry `{work}/{keys}/{entries}/{map_name}`"
            )
        bucket[map_name] = validated_ns

    ordered_groups = sorted(
        grouped,
        key=lambda item: (item[2], keys_order_key(item[1]), work_order_key(item[0])),
    )

    rows: list[dict[str, Any]] = []
    skl_only_rows: list[str] = []
    other_only_rows: list[str] = []
    per_skl_ratios: dict[str, list[tuple[float, str]]] = {}
    per_skl_uncompared: dict[str, int] = {}

    for work, keys, entries in ordered_groups:
        maps = grouped[(work, keys, entries)]
        row_id = f"{work}/{keys}/{entries}"
        skl_maps = {m: ns for m, ns in maps.items() if is_skl_map(m)}
        other_maps = {m: ns for m, ns in maps.items() if not is_skl_map(m)}

        if not skl_maps:
            other_only_rows.append(row_id)
            continue

        if other_maps:
            best_other_ns: float | None = min(other_maps.values())
            best_other_tied = sorted(m for m, ns in other_maps.items() if ns == best_other_ns)
            best_other: str | None = best_other_tied[0]
        else:
            best_other_ns = None
            best_other_tied = []
            best_other = None
            skl_only_rows.append(row_id)

        for skl_map in sorted(skl_maps, key=skl_order_key):
            skl_ns = skl_maps[skl_map]
            ratio: float | None = (
                skl_ns / best_other_ns if best_other_ns is not None else None
            )
            if ratio is not None:
                per_skl_ratios.setdefault(skl_map, []).append((ratio, row_id))
            else:
                per_skl_uncompared[skl_map] = per_skl_uncompared.get(skl_map, 0) + 1
            rows.append(
                {
                    "row": row_id,
                    "work": work,
                    "keys": keys,
                    "entries": entries,
                    "skl_map": skl_map,
                    "skl_ns": skl_ns,
                    "best_other": best_other,
                    "best_other_tied": best_other_tied,
                    "best_other_ns": best_other_ns,
                    "ratio": ratio,
                    "competitors": dict(sorted(other_maps.items())),
                }
            )

    all_skl_maps = sorted(
        set(per_skl_ratios) | set(per_skl_uncompared),
        key=skl_order_key,
    )
    summary: list[dict[str, Any]] = []
    for skl_map in all_skl_maps:
        pairs = per_skl_ratios.get(skl_map, [])
        uncompared = per_skl_uncompared.get(skl_map, 0)
        if pairs:
            ratios_only = [r for r, _ in pairs]
            geomean = math.exp(sum(math.log(r) for r in ratios_only) / len(ratios_only))
            wins = sum(1 for r in ratios_only if r < 1.0)
            min_ratio, min_row = min(pairs, key=lambda item: (item[0], item[1]))
            max_ratio, max_row = max(pairs, key=lambda item: (item[0], item[1]))
        else:
            geomean = None
            wins = 0
            min_ratio = None
            min_row = None
            max_ratio = None
            max_row = None
        summary.append(
            {
                "skl_map": skl_map,
                "compared_rows": len(pairs),
                "uncompared_rows": uncompared,
                "wins": wins,
                "geomean_ratio": geomean,
                "min_ratio": min_ratio,
                "min_row": min_row,
                "max_ratio": max_ratio,
                "max_row": max_row,
            }
        )

    return {
        "label": label,
        "host": host,
        "head_rev": head_rev,
        "source": source,
        "rounds": rounds,
        "baseline": baseline,
        "skipped_non_memtable": skipped_non_memtable,
        "skl_only_rows": skl_only_rows,
        "other_only_rows": other_only_rows,
        "summary": summary,
        "rows": rows,
    }


def _format_best_other(row: dict[str, Any]) -> str:
    best = row["best_other"]
    if best is None:
        return DASH
    tied = row["best_other_tied"]
    escaped = f"`{ab_compare.md_escape(best)}`"
    if len(tied) <= 1:
        return escaped
    others = ", ".join(f"`{ab_compare.md_escape(name)}`" for name in tied[1:])
    return f"{escaped} (tie: {others})"


def _format_ratio(ratio: float | None) -> str:
    return DASH if ratio is None else f"{ratio:.2f}x"


def render_markdown(result: dict[str, Any], heading_level: str = "##") -> str:
    label = result["label"]
    host = result["host"]
    head_rev = result["head_rev"]
    source = result["source"]
    rows = result["rows"]
    summary = result["summary"]
    suffix = f" ({ab_compare.md_escape(label)})" if label else ""
    sub = heading_level + "#" if len(heading_level) < 4 else heading_level

    lines = [f"{heading_level} Memtable: skl vs best other{suffix}", ""]
    if head_rev:
        lines.append(f"- head: `{ab_compare.md_escape(head_rev[:12])}`")
    if host and host != "unknown":
        lines.append(f"- host: `{ab_compare.md_escape(host)}`")
    if source:
        lines.append(f"- source: {source}")
    lines.append(
        "- ratio = `skl / best_other` (`< 1.00x` means `skl` is faster than every other map in that row)"
    )
    if result["skl_only_rows"]:
        lines.append(
            f"- {len(result['skl_only_rows'])} row(s) had no non-`skl` competitor measured "
            "(ratio omitted)"
        )
    if result["other_only_rows"]:
        lines.append(
            f"- {len(result['other_only_rows'])} row(s) had only non-`skl` maps "
            "(no `skl*` entry to compare)"
        )

    if not rows:
        lines.append("- No memtable comparison rows found in input.")
        return "\n".join(lines) + "\n"

    compared_summary = [item for item in summary if item["compared_rows"] > 0]
    if compared_summary:
        lines += [
            "",
            f"{sub} Summary by skl map",
            "",
            "| skl map | rows | wins (< 1.00x) | geomean | best | worst |",
            "|---|---:|---:|---:|---|---|",
        ]
        for item in compared_summary:
            skl_md = ab_compare.md_escape(item["skl_map"])
            best_cell = (
                f"{item['min_ratio']:.2f}x (`{ab_compare.md_escape(item['min_row'])}`)"
            )
            worst_cell = (
                f"{item['max_ratio']:.2f}x (`{ab_compare.md_escape(item['max_row'])}`)"
            )
            lines.append(
                f"| `{skl_md}` | {item['compared_rows']} | {item['wins']} | "
                f"{item['geomean_ratio']:.2f}x | {best_cell} | {worst_cell} |"
            )

    lines += [
        "",
        f"{sub} Per-row comparison",
        "",
        "| row | skl map | skl | best other | best | skl / best |",
        "|---|---|---:|---|---:|---:|",
    ]
    for row in rows:
        row_md = ab_compare.md_escape(row["row"])
        skl_md = ab_compare.md_escape(row["skl_map"])
        skl_time = ab_compare.duration(row["skl_ns"])
        best_other_cell = _format_best_other(row)
        best_time = (
            ab_compare.duration(row["best_other_ns"])
            if row["best_other_ns"] is not None
            else DASH
        )
        lines.append(
            f"| `{row_md}` | `{skl_md}` | {skl_time} | {best_other_cell} | "
            f"{best_time} | {_format_ratio(row['ratio'])} |"
        )
    return "\n".join(lines) + "\n"


def iter_csv_rows(result: dict[str, Any]) -> list[list[Any]]:
    label = result["label"]
    host = result["host"]
    out: list[list[Any]] = []
    for row in result["rows"]:
        out.append(
            [
                label,
                host,
                row["work"],
                row["keys"],
                row["entries"],
                row["row"],
                row["skl_map"],
                row["skl_ns"],
                "" if row["best_other"] is None else row["best_other"],
                "" if row["best_other_ns"] is None else row["best_other_ns"],
                "" if row["ratio"] is None else row["ratio"],
                len(row["competitors"]),
            ]
        )
    return out


def _read_machine_file(path: str) -> dict[str, str]:
    if not os.path.isfile(path):
        raise TableError(f"missing required metadata file `{path}`")
    info: dict[str, str] = {}
    with open(path, encoding="utf-8", errors="replace") as handle:
        for raw in handle:
            line = raw.rstrip("\r\n")
            if not line or "=" not in line:
                continue
            key, val = line.split("=", 1)
            key = key.strip()
            if key and key not in info:
                info[key] = val.strip()
    missing = [f for f in REQUIRED_MACHINE_FIELDS if not info.get(f)]
    if missing:
        raise TableError(f"`{path}` is missing required field(s): {', '.join(missing)}")
    return info


def evaluate_artifacts_dir(
    artifacts_dir: str,
    expected: list[str] | None = None,
    allow_partial: bool = False,
) -> tuple[str, dict[str, Any], list[list[Any]]]:
    """Load matrix leg directories directly from Criterion trees and render cross-platform table."""
    if not os.path.isdir(artifacts_dir):
        raise TableError(f"artifacts directory does not exist: `{artifacts_dir}`")

    discovered: dict[str, tuple[dict[str, str], dict[str, Any]]] = {}
    incomplete_labels: list[str] = []
    seen_labels: set[str] = set()
    for entry in sorted(os.listdir(artifacts_dir)):
        leg_dir = os.path.join(artifacts_dir, entry)
        if not os.path.isdir(leg_dir):
            continue
        machine = _read_machine_file(os.path.join(leg_dir, "machine.txt"))
        label = machine["label"]
        if label in seen_labels:
            raise TableError(f"duplicate platform label `{label}` in `{artifacts_dir}`")
        seen_labels.add(label)

        meta_path = os.path.join(leg_dir, "ab-meta.json")
        criterion_dir = os.path.join(leg_dir, "criterion")
        if not os.path.isfile(meta_path):
            if allow_partial:
                incomplete_labels.append(label)
                continue
            raise TableError(f"missing required `{meta_path}`")
        if not os.path.isdir(criterion_dir):
            if allow_partial:
                incomplete_labels.append(label)
                continue
            raise TableError(
                f"platform `{label}`: criterion directory does not exist: `{criterion_dir}`"
            )
        try:
            with open(meta_path, encoding="utf-8") as handle:
                meta = json.load(handle)
        except (OSError, ValueError) as err:
            raise TableError(f"cannot read `{meta_path}`: {err}") from err
        if not isinstance(meta, dict):
            raise TableError(f"`{meta_path}` must contain a JSON object")

        host = f"{machine['cpu']} ({machine['arch']})"
        try:
            timings, source, rounds, bl_label = load_criterion_timings(
                criterion_dir, meta=meta
            )
        except TableError as err:
            raise TableError(f"platform `{label}`: {err}") from err
        evaluated = evaluate_memtable(
            timings,
            label=label,
            host=host,
            head_rev=str(meta.get("head_rev") or machine["head"]),
            source=source,
            rounds=rounds,
            baseline=bl_label,
        )
        discovered[label] = (machine, evaluated)

    if not discovered:
        raise TableError(f"no completed platform artifact directories found under `{artifacts_dir}`")

    expected_list = list(expected or [])
    missing_labels = [lbl for lbl in expected_list if lbl not in discovered]
    for lbl in incomplete_labels:
        if lbl not in missing_labels:
            missing_labels.append(lbl)
    if missing_labels and not allow_partial:
        raise TableError(f"missing expected platform artifact(s): {', '.join(missing_labels)}")

    head_shas = sorted({m["head"] for m, _ in discovered.values()})
    if len(head_shas) != 1:
        raise TableError(f"inconsistent head commits across platforms: {head_shas}")

    return _render_matrix_bundle(
        discovered,
        head_rev=head_shas[0],
        expected=expected_list,
        missing=missing_labels,
    )


def evaluate_matrix_json(path: str) -> tuple[str, dict[str, Any], list[list[Any]]]:
    """Load `summarize_matrix.py --json-out` and render a cross-platform comparison table."""
    try:
        with open(path, encoding="utf-8") as handle:
            doc = json.load(handle)
    except (OSError, ValueError) as err:
        raise TableError(f"cannot read `{path}`: {err}") from err
    if not isinstance(doc, dict):
        raise TableError(f"`{path}` must contain a JSON object")
    platforms = doc.get("platforms")
    if not isinstance(platforms, dict) or not platforms:
        raise TableError(f"`{path}` must contain a non-empty `platforms` object")

    discovered: dict[str, tuple[dict[str, str], dict[str, Any]]] = {}
    for label, entry in platforms.items():
        if not isinstance(label, str) or not label.strip():
            raise TableError(f"`{path}` contains an invalid platform label `{label!r}`")
        if not isinstance(entry, dict):
            raise TableError(f"`{path}` platform `{label}` must be an object")
        machine_raw = entry.get("machine")
        eval_raw = entry.get("evaluation")
        if not isinstance(machine_raw, dict) or not isinstance(eval_raw, dict):
            raise TableError(
                f"`{path}` platform `{label}` must contain `machine` and `evaluation` objects"
            )
        if "rows" not in eval_raw:
            raise TableError(f"`{path}` platform `{label}` evaluation is missing `rows`")
        timings = _extract_ab_rows(eval_raw["rows"], f"`{path}` platform `{label}`")
        raw_rounds = eval_raw.get("rounds", 1)
        rounds = _validate_positive_int(raw_rounds, f"`{path}` platform `{label}` rounds")
        machine = {str(k): str(v) for k, v in machine_raw.items()}
        host = str(eval_raw.get("host") or "")
        if not host and machine.get("cpu") and machine.get("arch"):
            host = f"{machine['cpu']} ({machine['arch']})"
        evaluated = evaluate_memtable(
            timings,
            label=label,
            host=host,
            head_rev=str(eval_raw.get("head_rev") or doc.get("head_rev") or ""),
            source=f"`summarize_matrix` JSON (`{os.path.basename(path)}`)",
            rounds=rounds,
            baseline="head_ns",
        )
        discovered[label] = (machine, evaluated)

    head_rev = str(doc.get("head_rev") or "")
    expected_raw = doc.get("expected")
    expected = [str(x) for x in expected_raw] if isinstance(expected_raw, list) else []
    missing_raw = doc.get("missing")
    missing = [str(x) for x in missing_raw] if isinstance(missing_raw, list) else []
    return _render_matrix_bundle(
        discovered,
        head_rev=head_rev,
        expected=expected,
        missing=missing,
    )


def _render_matrix_bundle(
    discovered: dict[str, tuple[dict[str, str], dict[str, Any]]],
    *,
    head_rev: str,
    expected: list[str],
    missing: list[str],
) -> tuple[str, dict[str, Any], list[list[Any]]]:
    present_labels = sorted(discovered, key=platform_order_key)
    all_labels = present_labels + [lbl for lbl in expected if lbl not in discovered]
    for lbl in missing:
        if lbl not in all_labels:
            all_labels.append(lbl)

    lines: list[str] = [
        f"## Cross-Platform Memtable: skl vs best other ({len(present_labels)}/{len(all_labels)} platforms)",
        "",
    ]
    if head_rev:
        lines.append(f"- head: `{ab_compare.md_escape(head_rev[:12])}`")
    lines.append(
        "- ratio = `skl / best_other` computed per platform (`< 1.00x` means `skl` is faster than every other map in that row)"
    )
    if missing:
        lines.append(
            "- **partial matrix** — missing platform(s): "
            + ", ".join(f"`{ab_compare.md_escape(lbl)}`" for lbl in missing)
        )

    all_row_keys: dict[tuple[str, str], tuple[int, tuple[int, str], tuple[int, str], tuple[int, str]]] = {}
    by_plat_row: dict[str, dict[tuple[str, str], dict[str, Any]]] = {}
    by_plat_summary: dict[str, dict[str, dict[str, Any]]] = {}

    for lbl in present_labels:
        _, ev = discovered[lbl]
        by_plat_row[lbl] = {}
        for row in ev["rows"]:
            rkey = (row["row"], row["skl_map"])
            by_plat_row[lbl][rkey] = row
            if rkey not in all_row_keys:
                all_row_keys[rkey] = (
                    row["entries"],
                    keys_order_key(row["keys"]),
                    work_order_key(row["work"]),
                    skl_order_key(row["skl_map"]),
                )
        by_plat_summary[lbl] = {item["skl_map"]: item for item in ev["summary"]}

    ordered_row_keys = sorted(all_row_keys, key=lambda rk: all_row_keys[rk])

    if not ordered_row_keys:
        lines.append("- No memtable comparison rows found across platforms.")
    else:
        all_skl_maps = sorted(
            {
                s["skl_map"]
                for lbl in present_labels
                for s in discovered[lbl][1]["summary"]
                if s["compared_rows"] > 0
            },
            key=skl_order_key,
        )
        if all_skl_maps:
            lines += [
                "",
                "### Cross-Platform Summary (geomean `skl / best other`, wins/rows)",
                "",
                "| skl map | "
                + " | ".join(f"`{ab_compare.md_escape(lbl)}`" for lbl in all_labels)
                + " |",
                "|---|" + "|".join("---:" for _ in all_labels) + "|",
            ]
            for skl_map in all_skl_maps:
                cells = [f"`{ab_compare.md_escape(skl_map)}`"]
                for lbl in all_labels:
                    item = by_plat_summary.get(lbl, {}).get(skl_map)
                    if not item or item["geomean_ratio"] is None:
                        cells.append(DASH)
                    else:
                        cells.append(
                            f"{item['geomean_ratio']:.2f}x ({item['wins']}/{item['compared_rows']})"
                        )
                lines.append("| " + " | ".join(cells) + " |")

        lines += [
            "",
            "### Cross-Platform Per-Row Overview (`skl / best other`)",
            "",
            "| row | skl map | "
            + " | ".join(f"`{ab_compare.md_escape(lbl)}`" for lbl in all_labels)
            + " |",
            "|---|---|" + "|".join("---:" for _ in all_labels) + "|",
        ]
        for row_id, skl_map in ordered_row_keys:
            cells = [
                f"`{ab_compare.md_escape(row_id)}`",
                f"`{ab_compare.md_escape(skl_map)}`",
            ]
            for lbl in all_labels:
                row = by_plat_row.get(lbl, {}).get((row_id, skl_map))
                if not row:
                    cells.append(DASH)
                elif row["ratio"] is None:
                    cells.append(f"{ab_compare.duration(row['skl_ns'])} ({DASH})")
                else:
                    cells.append(
                        f"{row['ratio']:.2f}x (`{ab_compare.md_escape(row['best_other'])}`)"
                    )
            lines.append("| " + " | ".join(cells) + " |")

        for lbl in present_labels:
            _, ev = discovered[lbl]
            lbl_md = ab_compare.md_escape(lbl)
            lines += [
                "",
                "<details>",
                f"<summary>Per-platform memtable timings: <code>{lbl_md}</code></summary>",
                "",
                render_markdown(ev, heading_level="####").rstrip(),
                "",
                "</details>",
            ]

    csv_rows: list[list[Any]] = []
    json_platforms: dict[str, Any] = {}
    for lbl in present_labels:
        machine, ev = discovered[lbl]
        csv_rows.extend(iter_csv_rows(ev))
        json_platforms[lbl] = {"machine": machine, "comparison": ev}

    payload: dict[str, Any] = {
        "head_rev": head_rev,
        "expected": expected,
        "missing": missing,
        "platforms": json_platforms,
    }
    return "\n".join(lines) + "\n", payload, csv_rows


def write_csv(path: str, csv_rows: list[list[Any]]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(path, "w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle)
        writer.writerow(CSV_HEADER)
        writer.writerows(csv_rows)


def write_json(path: str, payload: dict[str, Any]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2)
        handle.write("\n")


def selftest() -> int:
    """Verify exact ratios, tie-breaking, partial rows, all input formats, and error handling."""
    import shutil
    import subprocess
    import tempfile

    failures: list[str] = []

    def expect(label: str, ok: bool, detail: str = "") -> None:
        print(f"  {'ok' if ok else 'FAILED'}: {label}")
        if not ok:
            failures.append(label)
            if detail:
                print("    " + detail.replace("\n", "\n    "))

    def write_est(
        crit_dir: str,
        full_id: str,
        baseline: str,
        ns: float,
        *,
        broken: bool = False,
        omit_meta: bool = False,
    ) -> None:
        bdir = os.path.join(crit_dir, *full_id.split("/"), baseline)
        os.makedirs(bdir, exist_ok=True)
        with open(os.path.join(bdir, "estimates.json"), "w", encoding="utf-8") as handle:
            if broken:
                handle.write("{")
            else:
                json.dump({"median": {"point_estimate": ns}}, handle)
        if not omit_meta:
            with open(os.path.join(bdir, "benchmark.json"), "w", encoding="utf-8") as handle:
                json.dump({"full_id": full_id}, handle)

    def run_cli(extra_args: list[str]) -> tuple[int, str]:
        proc = subprocess.run(
            [sys.executable, "-B", os.path.abspath(__file__), *extra_args],
            capture_output=True,
            text=True,
        )
        return proc.returncode, proc.stdout + proc.stderr

    roots: list[str] = []
    try:
        # 1. Multi-round Criterion AB tree including `only_head` competitor, exact ratios,
        #    multiple skl* variants, tie-breaking, partial `holds(key_len)` rows, and `skl_bench`
        #    2-part rows ignored cleanly.
        root_ab = tempfile.mkdtemp(prefix="memtable-table-ab-")
        roots.append(root_ab)
        crit = os.path.join(root_ab, "criterion")
        meta_path = os.path.join(root_ab, "ab-meta.json")
        with open(meta_path, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "mode": "ab",
                    "rounds": 2,
                    "base_rev": "b" * 12,
                    "head_rev": "h" * 12,
                },
                handle,
            )

        # Two rounds of head_r1 / head_r2 (and only partial base_r* to verify only_head works).
        samples = [
            # skl_bench 2-part row (must be skipped cleanly)
            ("get_hit/skl", 50.0, 50.0),
            # range_short/random16/2048: skl faster than best other (0.50x), skl_list 0.40x
            ("range_short/random16/2048/skl", 40.0, 60.0),  # median 50
            ("range_short/random16/2048/skl_list", 40.0, 40.0),  # median 40
            ("range_short/random16/2048/artmap", 100.0, 100.0),  # only_head best = 100
            ("range_short/random16/2048/crossbeam_array", 200.0, 200.0),
            # get_hit/random16/2048: exact tie between artmap and masstree at 100.0 -> artmap wins
            ("get_hit/random16/2048/skl", 250.0, 250.0),  # ratio 2.50x
            ("get_hit/random16/2048/skl_mvcc", 300.0, 300.0),  # ratio 3.00x
            ("get_hit/random16/2048/skl_with", 260.0, 260.0),  # ratio 2.60x
            ("get_hit/random16/2048/masstree", 100.0, 100.0),
            ("get_hit/random16/2048/artmap", 100.0, 100.0),
            ("get_hit/random16/2048/crossbeam_array", 400.0, 400.0),
            # get_hit/shared24/65536: no crossbeam_array / skl_with (holds(32) == false)
            ("get_hit/shared24/65536/skl", 150.0, 150.0),  # ratio 1.00x vs masstree
            ("get_hit/shared24/65536/skl_by", 300.0, 300.0),  # ratio 2.00x
            ("get_hit/shared24/65536/skl_ttl", 180.0, 180.0),  # ratio 1.20x
            ("get_hit/shared24/65536/masstree", 150.0, 150.0),
            ("get_hit/shared24/65536/crossbeam_boxed", 450.0, 450.0),
            # insert_random/random16/1048576: tests numeric entries sort (2048 < 65536 < 1048576)
            ("insert_random/random16/1048576/skl", 80.0, 80.0),  # ratio 0.80x
            ("insert_random/random16/1048576/arenaskiplist", 100.0, 100.0),
        ]
        for fid, r1, r2 in samples:
            write_est(crit, fid, "head_r1", r1)
            write_est(crit, fid, "head_r2", r2)
        # Base only had skl + crossbeam_array (not artmap/masstree) to mimic new-competitor PR.
        write_est(crit, "range_short/random16/2048/skl", "base_r1", 55.0)
        write_est(crit, "range_short/random16/2048/skl", "base_r2", 55.0)

        csv_out = os.path.join(root_ab, "table.csv")
        json_out = os.path.join(root_ab, "table.json")
        code, out = run_cli(
            [
                "--criterion-home",
                crit,
                "--meta",
                meta_path,
                "--host",
                "test-cpu",
                "--label",
                "ubuntu-x86_64",
                "--csv",
                csv_out,
                "--json-out",
                json_out,
            ]
        )
        expect("2-round Criterion AB run exits 0", code == 0, out)
        expect("CSV and JSON artifacts created", os.path.isfile(csv_out) and os.path.isfile(json_out))
        expect("only_head artmap picked as best other", "`artmap`" in out and "0.50x" in out, out)
        expect(
            "tie-break selects lexicographically first competitor and notes tie",
            "`artmap` (tie: `masstree`)" in out,
            out,
        )
        expect(
            "entries sort numerically (2048 before 65536 before 1048576)",
            out.find("`get_hit/random16/2048`")
            < out.find("`get_hit/shared24/65536`")
            < out.find("`insert_random/random16/1048576`"),
            out,
        )
        if os.path.isfile(json_out):
            with open(json_out, encoding="utf-8") as handle:
                payload = json.load(handle)
            row_map = {(r["row"], r["skl_map"]): r for r in payload["rows"]}
            expect(
                "exact ratios computed accurately",
                math.isclose(row_map[("range_short/random16/2048", "skl")]["ratio"], 0.5)
                and math.isclose(row_map[("range_short/random16/2048", "skl_list")]["ratio"], 0.4)
                and math.isclose(row_map[("get_hit/random16/2048", "skl")]["ratio"], 2.5)
                and math.isclose(row_map[("get_hit/shared24/65536", "skl")]["ratio"], 1.0)
                and math.isclose(row_map[("insert_random/random16/1048576", "skl")]["ratio"], 0.8),
                json.dumps(payload["rows"]),
            )
            expect(
                "tie-break metadata records deterministic winner and all tied maps",
                row_map[("get_hit/random16/2048", "skl")]["best_other"] == "artmap"
                and row_map[("get_hit/random16/2048", "skl")]["best_other_tied"]
                == ["artmap", "masstree"],
                json.dumps(row_map[("get_hit/random16/2048", "skl")]),
            )
            skl_sum = next(s for s in payload["summary"] if s["skl_map"] == "skl")
            expected_gm = (0.5 * 2.5 * 1.0 * 0.8) ** 0.25
            expect(
                "skl summary wins (2) and geomean exact",
                skl_sum["compared_rows"] == 4
                and skl_sum["wins"] == 2
                and math.isclose(skl_sum["geomean_ratio"], expected_gm, rel_tol=1e-9),
                json.dumps(skl_sum),
            )
            expect(
                "non-memtable 2-part row counted as skipped",
                payload["skipped_non_memtable"] == 1,
                str(payload["skipped_non_memtable"]),
            )

        # 2. Auto-detect Criterion rounds without --meta, and raw `new/` baseline.
        code, out = run_cli(["--criterion-home", crit])
        expect("auto-detect multi-round head_r* exits 0", code == 0 and "0.50x" in out, out)

        root_new = tempfile.mkdtemp(prefix="memtable-table-new-")
        roots.append(root_new)
        write_est(root_new, "scan/random16/2048/skl", "new", 60.0)
        write_est(root_new, "scan/random16/2048/ferntree", "new", 120.0)
        code, out = run_cli(["--criterion-home", root_new])
        expect("auto-detect raw `new/` baseline exits 0", code == 0 and "0.50x" in out, out)

        # 3. Criterion ab-control mode reads head1_r* (ignoring base_r* and head2_r*).
        root_ctl = tempfile.mkdtemp(prefix="memtable-table-ctl-")
        roots.append(root_ctl)
        ctl_crit = os.path.join(root_ctl, "criterion")
        ctl_meta = os.path.join(root_ctl, "ab-meta.json")
        with open(ctl_meta, "w", encoding="utf-8") as handle:
            json.dump({"mode": "ab-control", "rounds": 2, "head_rev": "c" * 12}, handle)
        for r, skl_v, art_v in ((1, 90.0, 100.0), (2, 110.0, 100.0)):
            write_est(ctl_crit, "scan/random16/2048/skl", f"base_r{r}", 999.0)
            write_est(ctl_crit, "scan/random16/2048/skl", f"head1_r{r}", skl_v)
            write_est(ctl_crit, "scan/random16/2048/skl", f"head2_r{r}", 500.0)
            write_est(ctl_crit, "scan/random16/2048/artmap", f"head1_r{r}", art_v)
            write_est(ctl_crit, "scan/random16/2048/artmap", f"head2_r{r}", 50.0)
        code, out = run_cli(["--criterion-home", ctl_crit, "--meta", ctl_meta])
        expect("ab-control mode uses head1_r* median (1.00x)", code == 0 and "1.00x" in out, out)

        # 3b. head-only mode with --meta.
        root_ho = tempfile.mkdtemp(prefix="memtable-table-ho-")
        roots.append(root_ho)
        ho_crit = os.path.join(root_ho, "criterion")
        ho_meta = os.path.join(root_ho, "ab-meta.json")
        with open(ho_meta, "w", encoding="utf-8") as handle:
            json.dump({"mode": "head-only", "rounds": 2, "head_rev": "9" * 12}, handle)
        for r, skl_v, cb_v in ((1, 50.0, 100.0), (2, 70.0, 100.0)):
            write_est(ho_crit, "scan/random16/2048/skl", f"head_r{r}", skl_v)
            write_est(ho_crit, "scan/random16/2048/crossbeam_array", f"head_r{r}", cb_v)
        code, out = run_cli(["--criterion-home", ho_crit, "--meta", ho_meta])
        expect("head-only mode uses head_r* median (0.60x)", code == 0 and "0.60x" in out, out)

        # 4. Filtered / partial runs: skl-only, competitor-only, and non-memtable-only all exit 0.
        root_filt = tempfile.mkdtemp(prefix="memtable-table-filt-")
        roots.append(root_filt)
        skl_only_json = os.path.join(root_filt, "skl_only.json")
        with open(skl_only_json, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "label": "ubuntu-x86_64",
                    "rows": [{"id": "get_hit/random16/2048/skl", "head_ns": 120.0}],
                },
                handle,
            )
        code, out = run_cli(["--ab-json", skl_only_json])
        expect(
            "skl-only filtered input exits 0 with omitted ratio",
            code == 0 and "ratio omitted" in out and f"| {DASH} | {DASH} | {DASH} |" in out,
            out,
        )

        other_only_json = os.path.join(root_filt, "other_only.json")
        with open(other_only_json, "w", encoding="utf-8") as handle:
            json.dump(
                {"rows": [{"id": "get_hit/random16/2048/artmap", "head_ns": 80.0}]},
                handle,
            )
        code, out = run_cli(["--ab-json", other_only_json])
        expect(
            "competitor-only filtered input exits 0 cleanly",
            code == 0 and "No memtable comparison rows found" in out,
            out,
        )

        non_mem_json = os.path.join(root_filt, "non_mem.json")
        with open(non_mem_json, "w", encoding="utf-8") as handle:
            json.dump({"rows": [{"id": "seq_insert/skl", "head_ns": 80.0}]}, handle)
        code, out = run_cli(["--ab-json", non_mem_json])
        expect(
            "skl_bench-only filtered input exits 0 cleanly",
            code == 0 and "No memtable comparison rows found" in out,
            out,
        )

        # 5. Valid --ab-json input + pipe escaping in GFM tables.
        ab_json_path = os.path.join(root_filt, "ab.json")
        with open(ab_json_path, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "label": "ubuntu-aarch64",
                    "host": "Neoverse",
                    "head_rev": "a" * 12,
                    "rounds": 2,
                    "rows": [
                        {"id": "scan/random16/2048/skl", "head_ns": 75.0},
                        {"id": "scan/random16/2048/other|map", "head_ns": 100.0},
                    ],
                },
                handle,
            )
        code, out = run_cli(["--ab-json", ab_json_path])
        expect(
            "--ab-json computes exact 0.75x ratio and escapes pipes",
            code == 0 and "0.75x" in out and "`other\\|map`" in out,
            out,
        )

        # 6. --matrix-json input.
        matrix_json_path = os.path.join(root_filt, "matrix.json")
        with open(matrix_json_path, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "head_rev": "d" * 12,
                    "expected": ["ubuntu-x86_64", "macos-aarch64"],
                    "missing": [],
                    "platforms": {
                        "ubuntu-x86_64": {
                            "machine": {"label": "ubuntu-x86_64", "cpu": "EPYC", "arch": "x86_64"},
                            "evaluation": {
                                "head_rev": "d" * 12,
                                "rounds": 2,
                                "rows": [
                                    {"id": "scan/random16/2048/skl", "head_ns": 80.0},
                                    {"id": "scan/random16/2048/artmap", "head_ns": 100.0},
                                ],
                            },
                        },
                        "macos-aarch64": {
                            "machine": {"label": "macos-aarch64", "cpu": "Apple M1", "arch": "arm64"},
                            "evaluation": {
                                "head_rev": "d" * 12,
                                "rounds": 2,
                                "rows": [
                                    {"id": "scan/random16/2048/skl", "head_ns": 120.0},
                                    {"id": "scan/random16/2048/ferntree", "head_ns": 100.0},
                                ],
                            },
                        },
                    },
                },
                handle,
            )
        code, out = run_cli(["--matrix-json", matrix_json_path])
        expect(
            "--matrix-json renders cross-platform overview for both platforms",
            code == 0 and "0.80x (`artmap`)" in out and "1.20x (`ferntree`)" in out,
            out,
        )

        # 7. --artifacts-dir input (strict missing-platform fail, --allow-partial pass, SHA mismatch fail).
        root_art = tempfile.mkdtemp(prefix="memtable-table-art-")
        roots.append(root_art)
        for lbl, os_n, arch, cpu, skl_ns, other_name, other_ns in (
            ("ubuntu-x86_64", "Linux", "x86_64", "EPYC", 90.0, "artmap", 100.0),
            ("macos-aarch64", "macOS", "arm64", "M1", 110.0, "masstree", 100.0),
        ):
            leg = os.path.join(root_art, f"matrix-bench-{lbl}")
            os.makedirs(leg, exist_ok=True)
            with open(os.path.join(leg, "machine.txt"), "w", encoding="utf-8") as handle:
                handle.write(
                    f"label={lbl}\nos={os_n}\narch={arch}\ncpu={cpu}\n"
                    f"rustc=rustc 1.100.0\nhead={'e' * 12}\nbase={'f' * 12}\n"
                )
            with open(os.path.join(leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
                json.dump({"mode": "ab", "rounds": 2, "head_rev": "e" * 12}, handle)
            leg_crit = os.path.join(leg, "criterion")
            for r in (1, 2):
                write_est(leg_crit, "range/random16/2048/skl", f"head_r{r}", skl_ns)
                write_est(leg_crit, f"range/random16/2048/{other_name}", f"head_r{r}", other_ns)
        art_csv = os.path.join(root_art, "matrix-table.csv")
        art_json = os.path.join(root_art, "matrix-table.json")
        code, out = run_cli(
            [
                "--artifacts-dir",
                root_art,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "--csv",
                art_csv,
                "--json-out",
                art_json,
            ]
        )
        expect(
            "--artifacts-dir renders both legs and writes CSV/JSON",
            code == 0
            and "0.90x (`artmap`)" in out
            and "1.10x (`masstree`)" in out
            and os.path.isfile(art_csv)
            and os.path.isfile(art_json),
            out,
        )
        code, out = run_cli(
            [
                "--artifacts-dir",
                root_art,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "windows-x86_64",
            ]
        )
        expect(
            "--artifacts-dir fails strictly when expected platform is missing",
            code == 1 and "windows-x86_64" in out,
            out,
        )
        code, out = run_cli(
            [
                "--artifacts-dir",
                root_art,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "windows-x86_64",
                "--allow-partial",
            ]
        )
        expect(
            "--artifacts-dir succeeds with --allow-partial on missing platform",
            code == 0 and "**partial matrix**" in out,
            out,
        )

        # 7b. Incomplete uploaded leg (machine.txt only, crashed before ab-meta.json/criterion/).
        root_inc = tempfile.mkdtemp(prefix="memtable-table-inc-")
        roots.append(root_inc)
        good_leg = os.path.join(root_inc, "matrix-bench-ubuntu-x86_64")
        os.makedirs(good_leg, exist_ok=True)
        with open(os.path.join(good_leg, "machine.txt"), "w", encoding="utf-8") as handle:
            handle.write(
                f"label=ubuntu-x86_64\nos=Linux\narch=x86_64\ncpu=EPYC\n"
                f"rustc=rustc 1.100.0\nhead={'e' * 12}\nbase={'f' * 12}\n"
            )
        with open(os.path.join(good_leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
            json.dump({"mode": "ab", "rounds": 1, "head_rev": "e" * 12}, handle)
        write_est(os.path.join(good_leg, "criterion"), "scan/random16/2048/skl", "head_r1", 80.0)
        write_est(
            os.path.join(good_leg, "criterion"), "scan/random16/2048/artmap", "head_r1", 100.0
        )

        crashed_leg = os.path.join(root_inc, "matrix-bench-windows-x86_64")
        os.makedirs(crashed_leg, exist_ok=True)
        with open(os.path.join(crashed_leg, "machine.txt"), "w", encoding="utf-8") as handle:
            handle.write(
                f"label=windows-x86_64\nos=Windows\narch=x86_64\ncpu=EPYC\n"
                f"rustc=rustc 1.100.0\nhead={'e' * 12}\nbase={'f' * 12}\n"
            )

        code, out = run_cli(["--artifacts-dir", root_inc])
        expect(
            "incomplete uploaded leg fails without --allow-partial",
            code == 1 and "ab-meta.json" in out,
            out,
        )
        inc_json = os.path.join(root_inc, "inc.json")
        code, out = run_cli(
            [
                "--artifacts-dir",
                root_inc,
                "--allow-partial",
                "--json-out",
                inc_json,
            ]
        )
        expect(
            "incomplete uploaded leg treated as missing with --allow-partial",
            code == 0
            and "**partial matrix**" in out
            and "`windows-x86_64`" in out
            and "0.80x (`artmap`)" in out,
            out,
        )
        if os.path.isfile(inc_json):
            with open(inc_json, encoding="utf-8") as handle:
                inc_payload = json.load(handle)
            expect(
                "incomplete uploaded leg recorded in JSON missing list",
                inc_payload["missing"] == ["windows-x86_64"],
                json.dumps(inc_payload["missing"]),
            )

        # Incomplete leg with valid ab-meta.json but missing criterion/ directory.
        with open(os.path.join(crashed_leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
            json.dump({"mode": "ab", "rounds": 1, "head_rev": "e" * 12}, handle)
        code, out = run_cli(["--artifacts-dir", root_inc])
        expect(
            "leg missing criterion/ fails without --allow-partial",
            code == 1 and "criterion directory does not exist" in out,
            out,
        )
        code, out = run_cli(["--artifacts-dir", root_inc, "--allow-partial"])
        expect(
            "leg missing criterion/ treated as missing with --allow-partial",
            code == 0 and "**partial matrix**" in out and "`windows-x86_64`" in out,
            out,
        )

        # Even with --allow-partial, corrupt ab-meta.json must still fail closed.
        with open(os.path.join(crashed_leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
            handle.write("{")
        os.makedirs(os.path.join(crashed_leg, "criterion"), exist_ok=True)
        code, out = run_cli(["--artifacts-dir", root_inc, "--allow-partial"])
        expect(
            "corrupt ab-meta.json still fails closed under --allow-partial",
            code == 1 and "cannot read" in out,
            out,
        )

        # 8. Malformed / invalid input refusals (all must fail closed with exit code 1).
        root_bad = tempfile.mkdtemp(prefix="memtable-table-bad-")
        roots.append(root_bad)

        bad_est = os.path.join(root_bad, "bad_est")
        write_est(bad_est, "scan/random16/2048/skl", "new", 10.0, broken=True)
        code, out = run_cli(["--criterion-home", bad_est])
        expect("malformed estimates.json fails", code == 1 and "cannot read" in out, out)

        no_meta = os.path.join(root_bad, "no_meta")
        write_est(no_meta, "scan/random16/2048/skl", "new", 10.0, omit_meta=True)
        code, out = run_cli(["--criterion-home", no_meta])
        expect("missing benchmark.json fails", code == 1 and "benchmark metadata" in out, out)

        gap_rounds = os.path.join(root_bad, "gap_rounds")
        write_est(gap_rounds, "scan/random16/2048/skl", "head_r1", 10.0)
        write_est(gap_rounds, "scan/random16/2048/skl", "head_r3", 10.0)
        code, out = run_cli(["--criterion-home", gap_rounds])
        expect("missing intermediate round fails", code == 1 and "missing round" in out, out)

        bad_json = os.path.join(root_bad, "broken.json")
        with open(bad_json, "w", encoding="utf-8") as handle:
            handle.write("{")
        code, out = run_cli(["--ab-json", bad_json])
        expect("malformed --ab-json fails", code == 1 and "cannot read" in out, out)

        zero_ns = os.path.join(root_bad, "zero.json")
        with open(zero_ns, "w", encoding="utf-8") as handle:
            json.dump({"rows": [{"id": "scan/random16/2048/skl", "head_ns": 0.0}]}, handle)
        code, out = run_cli(["--ab-json", zero_ns])
        expect("zero head_ns in --ab-json fails", code == 1 and "non-positive" in out, out)

        bool_ns = os.path.join(root_bad, "bool.json")
        with open(bool_ns, "w", encoding="utf-8") as handle:
            json.dump({"rows": [{"id": "scan/random16/2048/skl", "head_ns": True}]}, handle)
        code, out = run_cli(["--ab-json", bool_ns])
        expect("bool head_ns in --ab-json fails", code == 1 and "non-numeric" in out, out)

        dup_id = os.path.join(root_bad, "dup.json")
        with open(dup_id, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "rows": [
                        {"id": "scan/random16/2048/skl", "head_ns": 10.0},
                        {"id": "scan/random16/2048/skl", "head_ns": 12.0},
                    ]
                },
                handle,
            )
        code, out = run_cli(["--ab-json", dup_id])
        expect("duplicate id in --ab-json fails", code == 1 and "duplicate" in out, out)

        bad_matrix = os.path.join(root_bad, "bad_matrix.json")
        with open(bad_matrix, "w", encoding="utf-8") as handle:
            json.dump({"platforms": {}}, handle)
        code, out = run_cli(["--matrix-json", bad_matrix])
        expect("empty platforms in --matrix-json fails", code == 1 and "non-empty" in out, out)

        dup_parsed = os.path.join(root_bad, "dup_parsed.json")
        with open(dup_parsed, "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "rows": [
                        {"id": "scan/random16/2048/skl", "head_ns": 10.0},
                        {"id": "scan/random16/02048/skl", "head_ns": 12.0},
                    ]
                },
                handle,
            )
        code, out = run_cli(["--ab-json", dup_parsed])
        expect("duplicate parsed entries (2048 vs 02048) fails", code == 1 and "duplicate" in out, out)

        code, out = run_cli(["--criterion-home", root_new, "--baseline", "new", "--rounds", "2"])
        expect("--baseline combined with --rounds fails", code == 1 and "--baseline" in out, out)

        root_sha = tempfile.mkdtemp(prefix="memtable-table-sha-")
        roots.append(root_sha)
        for lbl, sha in (("ubuntu-x86_64", "1" * 12), ("macos-aarch64", "2" * 12)):
            leg = os.path.join(root_sha, f"matrix-bench-{lbl}")
            os.makedirs(leg, exist_ok=True)
            with open(os.path.join(leg, "machine.txt"), "w", encoding="utf-8") as handle:
                handle.write(
                    f"label={lbl}\nos=Linux\narch=x86_64\ncpu=CPU\n"
                    f"rustc=rustc 1.100.0\nhead={sha}\nbase={'0' * 12}\n"
                )
            with open(os.path.join(leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
                json.dump({"mode": "ab", "rounds": 1, "head_rev": sha}, handle)
            write_est(os.path.join(leg, "criterion"), "scan/random16/2048/skl", "head_r1", 10.0)
        code, out = run_cli(["--artifacts-dir", root_sha])
        expect(
            "inconsistent head SHAs across artifacts fail",
            code == 1 and "inconsistent head commits" in out,
            out,
        )
    finally:
        for r in roots:
            shutil.rmtree(r, ignore_errors=True)

    print("selftest:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--criterion-home", help="Criterion output directory (e.g. ab/criterion)")
    src.add_argument("--ab-json", help="JSON output produced by ci/bench/ab_compare.py")
    src.add_argument("--matrix-json", help="JSON output produced by ci/bench/summarize_matrix.py")
    src.add_argument("--artifacts-dir", help="Downloaded matrix-bench-* directory")
    parser.add_argument("--meta", help="Optional ab-meta.json for --criterion-home")
    parser.add_argument("--mode", choices=("ab", "ab-control", "head-only"))
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--baseline", help="Single Criterion baseline name (e.g. new)")
    parser.add_argument("--label", default="")
    parser.add_argument("--host", default="")
    parser.add_argument("--head-rev", default="")
    parser.add_argument("--expect", nargs="*", default=[])
    parser.add_argument("--allow-partial", action="store_true")
    parser.add_argument("--csv")
    parser.add_argument("--json-out")
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not (args.criterion_home or args.ab_json or args.matrix_json or args.artifacts_dir):
        parser.error(
            "one of --criterion-home, --ab-json, --matrix-json, or --artifacts-dir is required"
        )

    try:
        if args.artifacts_dir:
            markdown, payload, csv_rows = evaluate_artifacts_dir(
                args.artifacts_dir,
                expected=args.expect,
                allow_partial=args.allow_partial,
            )
        elif args.matrix_json:
            markdown, payload, csv_rows = evaluate_matrix_json(args.matrix_json)
        elif args.ab_json:
            timings, meta = load_ab_json(args.ab_json)
            result = evaluate_memtable(
                timings,
                label=args.label or meta["label"],
                host=args.host or meta["host"],
                head_rev=args.head_rev or meta["head_rev"],
                source=meta["source"],
                rounds=meta["rounds"],
                baseline=meta["baseline"],
            )
            markdown = render_markdown(result)
            payload = result
            csv_rows = iter_csv_rows(result)
        else:
            meta_doc: dict[str, Any] | None = None
            if args.meta:
                try:
                    with open(args.meta, encoding="utf-8") as handle:
                        loaded_meta = json.load(handle)
                except (OSError, ValueError) as err:
                    raise TableError(f"cannot read `--meta` file `{args.meta}`: {err}") from err
                if not isinstance(loaded_meta, dict):
                    raise TableError(f"`--meta` file `{args.meta}` must contain a JSON object")
                meta_doc = loaded_meta
            timings, source, rounds, bl_label = load_criterion_timings(
                args.criterion_home,
                meta=meta_doc,
                mode=args.mode,
                rounds=args.rounds,
                baseline=args.baseline,
            )
            head_rev = args.head_rev or str((meta_doc or {}).get("head_rev") or "")
            result = evaluate_memtable(
                timings,
                label=args.label,
                host=args.host,
                head_rev=head_rev,
                source=source,
                rounds=rounds,
                baseline=bl_label,
            )
            markdown = render_markdown(result)
            payload = result
            csv_rows = iter_csv_rows(result)
    except TableError as err:
        die(str(err))

    if args.csv:
        write_csv(args.csv, csv_rows)
    if args.json_out:
        write_json(args.json_out, payload)

    sys.stdout.write(markdown)
    return 0


if __name__ == "__main__":
    sys.exit(main())
