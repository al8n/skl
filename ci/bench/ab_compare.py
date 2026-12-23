#!/usr/bin/env python3
"""Compare Criterion A/B (ABBA), A/B + A/A control, and head-only benchmark runs.

Reads Criterion estimate trees produced by `ci/bench/ab_bench.sh`, validates every
estimate and `benchmark.json` `full_id`, renders a Markdown summary table, and
optionally writes per-round CSV and structured JSON outputs.

Python 3.9+ standard library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import statistics
import sys
from typing import Any

BASE = "base"
HEAD = "head"
HEAD1 = "head1"
HEAD2 = "head2"

# Movement past +/-5% is counted in standard ABBA summary lines.
NOTABLE = 0.05
# Criterion's default noise floor for A/A control verdicts (per cent).
BAND_FLOOR_PCT = 1.0
DASH = "—"


class CompareError(ValueError):
    """Raised when benchmark artifacts are missing, malformed, or inconsistent."""


def die(message: str) -> None:
    print(f"\n**Benchmark comparison failed:** {message}\n", file=sys.stderr)
    sys.exit(1)


def parse_positive_ns(value: object, context: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise CompareError(f"non-numeric median `{value!r}` in {context}")
    ns = float(value)
    if not math.isfinite(ns) or ns <= 0.0:
        raise CompareError(f"non-positive or non-finite median `{value!r}` in {context}")
    return ns


def parse_optional_ns(value: object) -> float | None:
    if value is None or isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    ns = float(value)
    return ns if math.isfinite(ns) and ns >= 0.0 else None


def duration(ns: float) -> str:
    for unit, scale in (("s", 1e9), ("ms", 1e6), ("µs", 1e3)):
        if ns >= scale:
            return f"{ns / scale:.3g} {unit}"
    return f"{ns:.3g} ns"


def percentile(values: list[float], q: float) -> float:
    ordered = sorted(values)
    return ordered[int(q * (len(ordered) - 1))]


def load_baseline(
    criterion_home: str, baseline: str
) -> dict[str, tuple[float, float | None, float | None]]:
    """Return `{validated full_id: (median_ns, ci_low_ns, ci_high_ns)}` under `baseline`."""
    out: dict[str, tuple[float, float | None, float | None]] = {}
    for dirpath, _dirnames, filenames in os.walk(criterion_home):
        if os.path.basename(dirpath) != baseline or "estimates.json" not in filenames:
            continue
        estimates_path = os.path.join(dirpath, "estimates.json")
        try:
            with open(estimates_path, encoding="utf-8") as handle:
                est_doc = json.load(handle)
            med_obj = est_doc["median"]
            raw_median = med_obj["point_estimate"]
            ci_obj = med_obj.get("confidence_interval") or {}
        except (OSError, ValueError, KeyError, TypeError) as err:
            raise CompareError(f"cannot read the median in `{estimates_path}`: {err}") from err
        median = parse_positive_ns(raw_median, f"`{estimates_path}`")
        ci_lo = parse_optional_ns(ci_obj.get("lower_bound")) if isinstance(ci_obj, dict) else None
        ci_hi = parse_optional_ns(ci_obj.get("upper_bound")) if isinstance(ci_obj, dict) else None

        bench_meta = os.path.join(dirpath, "benchmark.json")
        try:
            with open(bench_meta, encoding="utf-8") as handle:
                meta = json.load(handle)
        except (OSError, ValueError) as err:
            raise CompareError(f"cannot read benchmark metadata `{bench_meta}`: {err}") from err
        full_id = meta.get("full_id") if isinstance(meta, dict) else None
        if not isinstance(full_id, str) or not full_id.strip():
            raise CompareError(f"missing or empty `full_id` in `{bench_meta}`")
        if full_id in out:
            raise CompareError(
                f"duplicate benchmark `full_id` `{full_id}` under baseline `{baseline}`"
            )
        out[full_id] = (median, ci_lo, ci_hi)
    return out


def load_rounds(
    criterion_home: str, side: str, rounds: int
) -> dict[str, list[tuple[float, float | None, float | None]]]:
    """Load `{full_id: [(med_r1, lo, hi), ...]}` requiring every round to exist and match."""
    per_round: list[dict[str, tuple[float, float | None, float | None]]] = []
    for r in range(1, rounds + 1):
        label = f"{side}_r{r}"
        data = load_baseline(criterion_home, label)
        if not data:
            raise CompareError(
                f"no `{label}` results under `{criterion_home}`: "
                f"{side} round {r}/{rounds} did not run"
            )
        per_round.append(data)

    first_ids = set(per_round[0])
    for idx, data in enumerate(per_round[1:], start=2):
        ids = set(data)
        if ids != first_ids:
            missing = sorted(first_ids - ids)
            extra = sorted(ids - first_ids)
            raise CompareError(
                f"{side} round {idx} benchmark set drifted from round 1 "
                f"(missing={missing}, extra={extra})"
            )

    return {
        full_id: [data[full_id] for data in per_round]
        for full_id in sorted(first_ids)
    }


def evaluate_control_verdict(
    ab_pcts: list[float], aa_pcts: list[float]
) -> dict[str, Any]:
    """Classify A/B movement against this benchmark's own per-round A/A band."""
    aa_band = max(BAND_FLOOR_PCT, max(abs(x) for x in aa_pcts))
    ab_med_pct = statistics.median(ab_pcts)
    one_side = all(x > 0.0 for x in ab_pcts) or all(x < 0.0 for x in ab_pcts)
    if one_side and all(abs(x) > aa_band for x in ab_pcts):
        state = "moved"
    elif abs(ab_med_pct) > aa_band:
        state = "leans"
    else:
        state = "not moved"
    return {
        "state": state,
        "ab_median_pct": ab_med_pct,
        "aa_band_pct": aa_band,
        "rounds": len(ab_pcts),
    }


def evaluate_ab(
    criterion_home: str,
    mode: str,
    rounds: int,
    base_rev: str,
    head_rev: str,
    host: str,
    label: str = "",
    fallback_reason: str = "",
) -> dict[str, Any]:
    """Load Criterion rounds and compute structured summary data."""
    if not os.path.isdir(criterion_home):
        raise CompareError(f"criterion directory does not exist: `{criterion_home}`")
    if rounds <= 0:
        raise CompareError(f"rounds must be positive, got {rounds}")

    if mode == "head-only":
        head = load_rounds(criterion_home, HEAD, rounds)
        rows: list[dict[str, Any]] = []
        for name in sorted(head):
            entries = head[name]
            vals = [e[0] for e in entries]
            rows.append(
                {
                    "id": name,
                    "head_ns": statistics.median(vals),
                    "head_min_ns": min(vals),
                    "head_max_ns": max(vals),
                    "head_rounds": vals,
                    "base_ns": None,
                    "base_rounds": [],
                    "head2_ns": None,
                    "head2_rounds": [],
                    "ratio": None,
                    "ab_change_pct": None,
                    "round_ratios": [],
                    "ab_round_pcts": [],
                    "aa_round_pcts": [],
                    "aa_band_pct": None,
                    "verdict": None,
                }
            )
        return {
            "mode": "head-only",
            "control": False,
            "self_mode": base_rev == head_rev,
            "label": label,
            "host": host,
            "base_rev": base_rev,
            "head_rev": head_rev,
            "rounds": rounds,
            "fallback_reason": fallback_reason,
            "only_base": [],
            "only_head": [],
            "aa_spread": None,
            "summary": {"count": len(rows)},
            "rows": rows,
        }

    is_control = mode == "ab-control"
    base = load_rounds(criterion_home, BASE, rounds)
    head = load_rounds(criterion_home, HEAD1 if is_control else HEAD, rounds)
    head2 = load_rounds(criterion_home, HEAD2, rounds) if is_control else None

    common = sorted(set(base) & set(head))
    if is_control and head2 is not None:
        common = sorted(set(common) & set(head2))
    if not common:
        raise CompareError(
            "the two sides measured no benchmark in common, so there is nothing to compare"
        )

    rows = []
    all_aa_abs: list[float] = []
    moved_count = 0
    leans_count = 0

    for name in common:
        base_vals = [e[0] for e in base[name]]
        head_vals = [e[0] for e in head[name]]
        base_med = statistics.median(base_vals)
        head_med = statistics.median(head_vals)
        ratio = head_med / base_med
        round_ratios = [h / b for b, h in zip(base_vals, head_vals)]
        ab_round_pcts = [(h - b) / b * 100.0 for b, h in zip(base_vals, head_vals)]

        head2_vals: list[float] = []
        head2_med: float | None = None
        aa_round_pcts: list[float] = []
        aa_band_pct: float | None = None
        verdict: str | None = None
        ab_change_pct = (ratio - 1.0) * 100.0

        if is_control and head2 is not None:
            head2_vals = [e[0] for e in head2[name]]
            head2_med = statistics.median(head2_vals)
            aa_round_pcts = [(h2 - h1) / h1 * 100.0 for h1, h2 in zip(head_vals, head2_vals)]
            all_aa_abs.extend(abs(x) for x in aa_round_pcts)
            v = evaluate_control_verdict(ab_round_pcts, aa_round_pcts)
            verdict = v["state"]
            aa_band_pct = v["aa_band_pct"]
            ab_change_pct = v["ab_median_pct"]
            if verdict == "moved":
                moved_count += 1
            elif verdict == "leans":
                leans_count += 1

        rows.append(
            {
                "id": name,
                "base_ns": base_med,
                "base_rounds": base_vals,
                "head_ns": head_med,
                "head_rounds": head_vals,
                "head2_ns": head2_med,
                "head2_rounds": head2_vals,
                "ratio": ratio,
                "ab_change_pct": ab_change_pct,
                "round_ratios": round_ratios,
                "ab_round_pcts": ab_round_pcts,
                "aa_round_pcts": aa_round_pcts,
                "aa_band_pct": aa_band_pct,
                "verdict": verdict,
            }
        )

    rows.sort(key=lambda r: (-r["ratio"], r["id"]))
    ratios = [r["ratio"] for r in rows]
    geomean = math.exp(sum(math.log(r) for r in ratios) / len(ratios))
    slower = sum(1 for r in ratios if r > 1.0 + NOTABLE)
    faster = sum(1 for r in ratios if r < 1.0 - NOTABLE)

    aa_spread = None
    if all_aa_abs:
        aa_spread = {
            "median_abs_pct": statistics.median(all_aa_abs),
            "p90_abs_pct": percentile(all_aa_abs, 0.9),
            "cell_rounds": len(all_aa_abs),
        }

    return {
        "mode": mode,
        "control": is_control,
        "self_mode": base_rev == head_rev,
        "label": label,
        "host": host,
        "base_rev": base_rev,
        "head_rev": head_rev,
        "rounds": rounds,
        "fallback_reason": fallback_reason,
        "only_base": sorted(set(base) - set(head)),
        "only_head": sorted(set(head) - set(base)),
        "aa_spread": aa_spread,
        "summary": {
            "count": len(rows),
            "geomean_ratio": geomean,
            "slower_notable": slower,
            "faster_notable": faster,
            "moved": moved_count if is_control else None,
            "leans": leans_count if is_control else None,
        },
        "rows": rows,
    }


def md_escape(text: str) -> str:
    """Escape GFM table delimiters and normalize newlines."""
    return text.replace("\r", " ").replace("\n", " ").replace("|", "\\|")


def render_markdown(result: dict[str, Any], heading_level: str = "##") -> str:
    mode = result["mode"]
    rounds = result["rounds"]
    base_rev = result["base_rev"]
    head_rev = result["head_rev"]
    host = result["host"]
    label = result["label"]
    rows = result["rows"]
    suffix = f" ({label})" if label else ""

    if mode == "head-only":
        lines = [f"{heading_level} Benchmarks: head-only baseline{suffix}", ""]
        if result["fallback_reason"]:
            lines.append(f"- fallback: {result['fallback_reason']}")
        lines.append(f"- base `{base_rev[:12]}`, head `{head_rev[:12]}`")
        lines.append(f"- host: `{host}`")
        lines.append(f"- {len(rows)} benchmark(s) across {rounds} round(s)")
        if rounds > 1:
            lines += ["", "| benchmark | head (median) | min..max |", "|---|---:|---:|"]
            for row in rows:
                lines.append(
                    f"| `{md_escape(row['id'])}` | {duration(row['head_ns'])} | "
                    f"{duration(row['head_min_ns'])} .. {duration(row['head_max_ns'])} |"
                )
        else:
            lines += ["", "| benchmark | head |", "|---|---:|"]
            for row in rows:
                lines.append(f"| `{md_escape(row['id'])}` | {duration(row['head_ns'])} |")
        return "\n".join(lines) + "\n"

    summary = result["summary"]
    is_control = result["control"]
    title_mode = "A/B with A/A control" if is_control else "same-runner ABBA"
    lines = [f"{heading_level} Benchmarks: head against base ({title_mode}){suffix}", ""]
    lines.append(f"- base `{base_rev[:12]}`, head `{head_rev[:12]}`")
    if result["self_mode"]:
        lines.append(
            "- base and head are the same commit (`--self`), so every delta below is this "
            "runner's noise floor"
        )
    lines.append(f"- host: `{host}`")
    if is_control:
        lines.append(
            f"- schedule: {rounds} round(s) (`base -> head1 -> head2` per round)"
        )
        spread = result["aa_spread"]
        if spread is not None:
            lines.append(
                f"- A/A noise (head2 vs head1): median |change| `{spread['median_abs_pct']:.2f}%`, "
                f"p90 `{spread['p90_abs_pct']:.2f}%` over {spread['cell_rounds']} cell-rounds"
                + (" (use >=5 rounds for strong movement verdicts)" if rounds < 5 else "")
            )
        lines.append(
            f"- {summary['count']} benchmark(s); geometric mean head/base "
            f"`{summary['geomean_ratio']:.3f}`; "
            f"**{summary['moved']} moved**, {summary['leans']} lean beyond their A/A band"
        )
    else:
        schedule = " ".join("AB" if r % 2 == 1 else "BA" for r in range(1, rounds + 1))
        lines.append(f"- schedule: {rounds} round(s) (`{schedule}`)")
        lines.append(
            f"- {summary['count']} benchmark(s); geometric mean head/base "
            f"`{summary['geomean_ratio']:.3f}`; "
            f"{summary['slower_notable']} slower and {summary['faster_notable']} faster by >{NOTABLE:.0%}"
        )
    lines.append("- informational: shared-runner timings with no pass/fail gate")
    if result["only_base"]:
        lines.append(
            "- only base measured: " + ", ".join(f"`{n}`" for n in result["only_base"])
        )
    if result["only_head"]:
        lines.append(
            "- only head measured: " + ", ".join(f"`{n}`" for n in result["only_head"])
        )

    if is_control:
        lines += [
            "",
            "| benchmark | base | head1 | head2 | A/B change | A/A band | verdict | A/B per round | A/A per round |",
            "|---|---:|---:|---:|---:|---:|---|---|---|",
        ]
        for row in rows:
            ab_r = ", ".join(f"{x:+.1f}%" for x in row["ab_round_pcts"])
            aa_r = ", ".join(f"{x:+.1f}%" for x in row["aa_round_pcts"])
            verdict_cell = (
                f"**{row['verdict']}**" if row["verdict"] == "moved" else row["verdict"]
            )
            lines.append(
                f"| `{md_escape(row['id'])}` | {duration(row['base_ns'])} | {duration(row['head_ns'])} | "
                f"{duration(row['head2_ns'])} | {row['ab_change_pct']:+.1f}% | "
                f"±{row['aa_band_pct']:.1f}% | {verdict_cell} | {ab_r} | {aa_r} |"
            )
    elif rounds > 1:
        lines += [
            "",
            "| benchmark | base | head | head/base | change | per-round ratios |",
            "|---|---:|---:|---:|---:|---|",
        ]
        for row in rows:
            rr = ", ".join(f"{r:.3f}" for r in row["round_ratios"])
            lines.append(
                f"| `{md_escape(row['id'])}` | {duration(row['base_ns'])} | {duration(row['head_ns'])} | "
                f"{row['ratio']:.3f} | {row['ratio'] - 1.0:+.1%} | {rr} |"
            )
    else:
        lines += [
            "",
            "| benchmark | base | head | head/base | change |",
            "|---|---:|---:|---:|---:|",
        ]
        for row in rows:
            lines.append(
                f"| `{md_escape(row['id'])}` | {duration(row['base_ns'])} | {duration(row['head_ns'])} | "
                f"{row['ratio']:.3f} | {row['ratio'] - 1.0:+.1%} |"
            )
    return "\n".join(lines) + "\n"


CSV_HEADER = [
    "label",
    "host",
    "mode",
    "id",
    "round",
    "base_ns",
    "head_ns",
    "head2_ns",
    "ratio",
    "ab_change_pct",
    "aa_change_pct",
    "aa_band_pct",
    "verdict",
]


def iter_csv_rows(result: dict[str, Any]) -> list[list[Any]]:
    out: list[list[Any]] = []
    label = result["label"]
    host = result["host"]
    mode = result["mode"]
    for row in result["rows"]:
        n_rounds = len(row["head_rounds"])
        for idx in range(n_rounds):
            b = row["base_rounds"][idx] if idx < len(row["base_rounds"]) else ""
            h = row["head_rounds"][idx]
            h2 = row["head2_rounds"][idx] if idx < len(row["head2_rounds"]) else ""
            rr = row["round_ratios"][idx] if idx < len(row["round_ratios"]) else ""
            ab_p = row["ab_round_pcts"][idx] if idx < len(row["ab_round_pcts"]) else ""
            aa_p = row["aa_round_pcts"][idx] if idx < len(row["aa_round_pcts"]) else ""
            band = "" if row["aa_band_pct"] is None else row["aa_band_pct"]
            verdict = row["verdict"] or ""
            out.append([label, host, mode, row["id"], idx + 1, b, h, h2, rr, ab_p, aa_p, band, verdict])
    return out


def write_csv(path: str, result: dict[str, Any]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(path, "w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle)
        writer.writerow(CSV_HEADER)
        writer.writerows(iter_csv_rows(result))


def write_json(path: str, result: dict[str, Any]) -> None:
    out_dir = os.path.dirname(os.path.abspath(path))
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(result, handle, indent=2)
        handle.write("\n")


def selftest() -> int:
    """Verify ABBA, A/B + A/A control bands, head-only mode, CSV/JSON, and all refusal paths."""
    import shutil
    import subprocess
    import tempfile

    def make_tree(
        entries: list[tuple[str, str, str, float]],
        broken_estimates: tuple[str, str] | None = None,
        omit_bench_json: tuple[str, str] | None = None,
    ) -> str:
        root = tempfile.mkdtemp(prefix="ab-compare-selftest-")
        for baseline, rel_dir, full_id, ns in entries:
            path = os.path.join(root, *rel_dir.split("/"), baseline)
            os.makedirs(path, exist_ok=True)
            with open(os.path.join(path, "estimates.json"), "w", encoding="utf-8") as handle:
                if broken_estimates == (baseline, rel_dir):
                    handle.write("{")
                else:
                    json.dump(
                        {
                            "median": {
                                "point_estimate": ns,
                                "confidence_interval": {
                                    "lower_bound": ns * 0.99,
                                    "upper_bound": ns * 1.01,
                                },
                            }
                        },
                        handle,
                    )
            if omit_bench_json != (baseline, rel_dir):
                with open(os.path.join(path, "benchmark.json"), "w", encoding="utf-8") as handle:
                    json.dump({"full_id": full_id}, handle)
        return root

    def run_cli(extra_args: list[str]) -> tuple[int, str]:
        proc = subprocess.run(
            [sys.executable, "-B", os.path.abspath(__file__), *extra_args],
            capture_output=True,
            text=True,
        )
        return proc.returncode, proc.stdout + proc.stderr

    failures: list[str] = []

    def expect(label: str, ok: bool, output: str = "") -> None:
        print(f"  {'ok' if ok else 'FAILED'}: {label}")
        if not ok:
            failures.append(label)
            if output:
                print("    " + output.replace("\n", "\n    "))

    roots: list[str] = []
    try:
        # 1. Paired 2-round ABBA run.
        root = make_tree(
            [
                ("base_r1", "g/a", "g/a", 100.0),
                ("base_r1", "g/b", "g/b", 100.0),
                ("base_r1", "g/gone", "g/gone", 50.0),
                ("base_r2", "g/a", "g/a", 100.0),
                ("base_r2", "g/b", "g/b", 100.0),
                ("base_r2", "g/gone", "g/gone", 50.0),
                ("head_r1", "g/a", "g/a", 112.0),
                ("head_r1", "g/b", "g/b", 82.0),
                ("head_r1", "g/new", "g/new", 70.0),
                ("head_r2", "g/a", "g/a", 108.0),
                ("head_r2", "g/b", "g/b", 78.0),
                ("head_r2", "g/new", "g/new", 70.0),
            ]
        )
        roots.append(root)
        csv_path = os.path.join(root, "out.csv")
        json_path = os.path.join(root, "out.json")
        code, out = run_cli(
            [
                "--criterion-home",
                root,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "2",
                "--host",
                "selftest-cpu",
                "--label",
                "ubuntu-x86_64",
                "--csv",
                csv_path,
                "--json-out",
                json_path,
            ]
        )
        expect("paired ABBA run exits 0", code == 0, out)
        expect("slowdown sorts first", out.find("`g/a`") < out.find("`g/b`"), out)
        expect("exact +10.0% and -20.0% medians", "+10.0%" in out and "-20.0%" in out, out)
        expect("unpaired rows are listed", "`g/gone`" in out and "`g/new`" in out, out)
        expect("AB BA schedule noted", "`AB BA`" in out, out)
        expect("CSV and JSON artifacts created", os.path.isfile(csv_path) and os.path.isfile(json_path))

        # 2. Same commit calls out --self noise floor.
        code, out = run_cli(
            [
                "--criterion-home",
                root,
                "--base-rev",
                "h" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "2",
            ]
        )
        expect("same commit reports noise floor", code == 0 and "noise floor" in out, out)

        # 3. Controlled A/B + A/A noise band: moved, leans, and not moved.
        # - g/moved: A/B = +10%, +11%, +12%; A/A = +1%, -0.5%, +0.5% -> band = 1.0% -> MOVED
        # - g/leans: A/B = +8%, +9%, +0.5%; A/A = +2%, -1%, +1% -> band = 2.0%, median = +8% -> LEANS
        # - g/noise: A/B = +2%, -1%, +1.5%; A/A = +3%, -2%, +1% -> band = 3.0% -> NOT MOVED
        root_ctl = make_tree(
            [
                ("base_r1", "g/moved", "g/moved", 100.0),
                ("head1_r1", "g/moved", "g/moved", 110.0),
                ("head2_r1", "g/moved", "g/moved", 111.1),
                ("base_r2", "g/moved", "g/moved", 100.0),
                ("head1_r2", "g/moved", "g/moved", 111.0),
                ("head2_r2", "g/moved", "g/moved", 110.445),
                ("base_r3", "g/moved", "g/moved", 100.0),
                ("head1_r3", "g/moved", "g/moved", 112.0),
                ("head2_r3", "g/moved", "g/moved", 112.56),
                ("base_r1", "g/leans", "g/leans", 100.0),
                ("head1_r1", "g/leans", "g/leans", 108.0),
                ("head2_r1", "g/leans", "g/leans", 110.16),
                ("base_r2", "g/leans", "g/leans", 100.0),
                ("head1_r2", "g/leans", "g/leans", 109.0),
                ("head2_r2", "g/leans", "g/leans", 107.91),
                ("base_r3", "g/leans", "g/leans", 100.0),
                ("head1_r3", "g/leans", "g/leans", 100.5),
                ("head2_r3", "g/leans", "g/leans", 101.505),
                ("base_r1", "g/noise", "g/noise", 100.0),
                ("head1_r1", "g/noise", "g/noise", 102.0),
                ("head2_r1", "g/noise", "g/noise", 105.06),
                ("base_r2", "g/noise", "g/noise", 100.0),
                ("head1_r2", "g/noise", "g/noise", 99.0),
                ("head2_r2", "g/noise", "g/noise", 97.02),
                ("base_r3", "g/noise", "g/noise", 100.0),
                ("head1_r3", "g/noise", "g/noise", 101.5),
                ("head2_r3", "g/noise", "g/noise", 102.515),
            ]
        )
        roots.append(root_ctl)
        ctl_json = os.path.join(root_ctl, "ctl.json")
        code, out = run_cli(
            [
                "--criterion-home",
                root_ctl,
                "--mode",
                "ab-control",
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "3",
                "--json-out",
                ctl_json,
            ]
        )
        expect("control mode exits 0", code == 0, out)
        expect("control summary reports 1 moved, 1 lean", "**1 moved**, 1 lean" in out, out)
        if os.path.isfile(ctl_json):
            with open(ctl_json, encoding="utf-8") as handle:
                payload = json.load(handle)
            verdicts = {r["id"]: r["verdict"] for r in payload["rows"]}
            expect(
                "control verdicts classify moved, leans, not moved accurately",
                verdicts == {"g/moved": "moved", "g/leans": "leans", "g/noise": "not moved"},
                json.dumps(verdicts),
            )

        # 4. Head-only mode.
        root_head = make_tree(
            [
                ("head_r1", "g/a", "g/a", 100.0),
                ("head_r2", "g/a", "g/a", 110.0),
            ]
        )
        roots.append(root_head)
        code, out = run_cli(
            [
                "--criterion-home",
                root_head,
                "--mode",
                "head-only",
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "2",
            ]
        )
        expect("head-only mode renders median and range", code == 0 and "105 ns" in out, out)

        # 5. Missing round fails.
        root_missing = make_tree(
            [
                ("base_r1", "g/a", "g/a", 100.0),
                ("base_r2", "g/a", "g/a", 100.0),
                ("head_r1", "g/a", "g/a", 100.0),
            ]
        )
        roots.append(root_missing)
        code, out = run_cli(
            [
                "--criterion-home",
                root_missing,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "2",
            ]
        )
        expect("missing round 2 fails", code == 1 and "head_r2" in out, out)

        # 6. Sanitized directory collision with distinct full_id must NOT pair.
        root_collision = make_tree(
            [
                ("base_r1", "g/a_b", "g/a:b", 100.0),
                ("head_r1", "g/a_b", "g/a_b", 400.0),
            ]
        )
        roots.append(root_collision)
        code, out = run_cli(
            [
                "--criterion-home",
                root_collision,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "1",
            ]
        )
        expect("sanitized dir collision refused", code == 1 and "nothing to compare" in out, out)

        # 7. Duplicate full_id fails.
        root_dup = make_tree(
            [
                ("base_r1", "g/d1", "g/same", 100.0),
                ("base_r1", "g/d2", "g/same", 120.0),
                ("head_r1", "g/d1", "g/same", 100.0),
            ]
        )
        roots.append(root_dup)
        code, out = run_cli(
            [
                "--criterion-home",
                root_dup,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "1",
            ]
        )
        expect("duplicate full_id fails", code == 1 and "duplicate benchmark" in out, out)

        # 8. Missing benchmark.json fails.
        root_nometa = make_tree(
            [("base_r1", "g/a", "g/a", 100.0), ("head_r1", "g/a", "g/a", 100.0)],
            omit_bench_json=("head_r1", "g/a"),
        )
        roots.append(root_nometa)
        code, out = run_cli(
            [
                "--criterion-home",
                root_nometa,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "1",
            ]
        )
        expect("missing benchmark.json fails", code == 1 and "benchmark metadata" in out, out)

        # 9. Malformed estimates.json fails.
        root_broken = make_tree(
            [("base_r1", "g/a", "g/a", 100.0), ("head_r1", "g/a", "g/a", 100.0)],
            broken_estimates=("head_r1", "g/a"),
        )
        roots.append(root_broken)
        code, out = run_cli(
            [
                "--criterion-home",
                root_broken,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "1",
            ]
        )
        expect("corrupt estimates.json fails", code == 1 and "cannot read" in out, out)
        # 10. Pipe characters inside benchmark full_id are escaped for GFM tables.
        root_pipe = make_tree(
            [("base_r1", "g/a_b", "g/a|b", 100.0), ("head_r1", "g/a_b", "g/a|b", 100.0)]
        )
        roots.append(root_pipe)
        code, out = run_cli(
            [
                "--criterion-home",
                root_pipe,
                "--base-rev",
                "b" * 12,
                "--head-rev",
                "h" * 12,
                "--rounds",
                "1",
            ]
        )
        expect("pipe in full_id is escaped in GFM table", code == 0 and "`g/a\\|b`" in out, out)
    finally:
        for r in roots:
            shutil.rmtree(r, ignore_errors=True)

    print("selftest:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--criterion-home")
    parser.add_argument("--meta", help="Optional ab-meta.json produced by ab_bench.sh")
    parser.add_argument("--base-rev")
    parser.add_argument("--head-rev")
    parser.add_argument("--host", default="unknown")
    parser.add_argument("--label", default="")
    parser.add_argument("--rounds", type=int)
    parser.add_argument("--mode", choices=("ab", "ab-control", "head-only"))
    parser.add_argument("--csv")
    parser.add_argument("--json-out")
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not args.criterion_home:
        parser.error("--criterion-home is required")

    meta: dict[str, Any] = {}
    if args.meta:
        try:
            with open(args.meta, encoding="utf-8") as handle:
                meta = json.load(handle)
        except (OSError, ValueError) as err:
            die(f"cannot read `--meta` file `{args.meta}`: {err}")

    mode = args.mode or meta.get("mode") or "ab"
    rounds = args.rounds if args.rounds is not None else int(meta.get("rounds") or 2)
    base_rev = args.base_rev or meta.get("base_rev")
    head_rev = args.head_rev or meta.get("head_rev")
    fallback_reason = str(meta.get("fallback_reason") or "")

    if not (base_rev and head_rev):
        parser.error("--base-rev and --head-rev (or --meta containing them) are required")

    try:
        result = evaluate_ab(
            args.criterion_home,
            mode=mode,
            rounds=rounds,
            base_rev=base_rev,
            head_rev=head_rev,
            host=args.host,
            label=args.label,
            fallback_reason=fallback_reason,
        )
    except CompareError as err:
        die(str(err))

    if args.csv:
        write_csv(args.csv, result)
    if args.json_out:
        write_json(args.json_out, result)

    sys.stdout.write(render_markdown(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
