#!/usr/bin/env python3
"""Aggregate multi-platform Criterion A/B (and A/A control) matrix artifacts.

Reads downloaded per-platform directories under `--artifacts-dir` (each holding
`machine.txt`, `ab-meta.json`, and `criterion/`), delegates statistical pairing
and A/A noise-band evaluation to `ci/bench/ab_compare.py`, prints a unified
cross-platform Markdown report for `$GITHUB_STEP_SUMMARY`, and optionally writes
combined CSV and JSON artifacts.

Python 3.9+ standard library only.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import sys
from typing import Any

# Keep imports bytecode-free so the tree never collects __pycache__ artifacts.
sys.dont_write_bytecode = True
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import ab_compare  # noqa: E402

PLATFORM_ORDER = (
    "ubuntu-x86_64",
    "ubuntu-aarch64",
    "macos-aarch64",
    "windows-x86_64",
    "windows-aarch64",
)
REQUIRED_MACHINE_FIELDS = ("label", "os", "arch", "cpu", "rustc", "head")
DASH = "—"


class MatrixError(ValueError):
    """Raised when downloaded matrix artifacts are missing or inconsistent."""


def die(message: str) -> None:
    print(f"::error::summarize_matrix: {message}", file=sys.stderr)
    sys.exit(1)


def order_key(label: str) -> tuple[int, str]:
    try:
        return (PLATFORM_ORDER.index(label), label)
    except ValueError:
        return (len(PLATFORM_ORDER), label)


def read_machine(path: str) -> dict[str, str]:
    if not os.path.isfile(path):
        raise MatrixError(f"missing required metadata file `{path}`")
    info: dict[str, str] = {}
    with open(path, encoding="utf-8", errors="replace") as handle:
        for raw in handle:
            line = raw.rstrip("\r\n")
            if not line:
                continue
            if "=" not in line:
                continue
            key, val = line.split("=", 1)
            key = key.strip()
            if key and key not in info:
                info[key] = val.strip()
    missing = [f for f in REQUIRED_MACHINE_FIELDS if not info.get(f)]
    if missing:
        raise MatrixError(f"`{path}` is missing required field(s): {', '.join(missing)}")
    return info


def load_platform_dir(leg_dir: str) -> tuple[dict[str, str], dict[str, Any]]:
    machine = read_machine(os.path.join(leg_dir, "machine.txt"))
    meta_path = os.path.join(leg_dir, "ab-meta.json")
    if not os.path.isfile(meta_path):
        raise MatrixError(f"missing required `{meta_path}`")
    try:
        with open(meta_path, encoding="utf-8") as handle:
            meta = json.load(handle)
    except (OSError, ValueError) as err:
        raise MatrixError(f"cannot read `{meta_path}`: {err}") from err

    criterion_dir = os.path.join(leg_dir, "criterion")
    host = f"{machine['cpu']} ({machine['arch']})"
    try:
        evaluated = ab_compare.evaluate_ab(
            criterion_dir,
            mode=str(meta.get("mode") or "ab"),
            rounds=int(meta.get("rounds") or 2),
            base_rev=str(meta.get("base_rev") or machine.get("base") or machine["head"]),
            head_rev=str(meta.get("head_rev") or machine["head"]),
            host=host,
            label=machine["label"],
            fallback_reason=str(meta.get("fallback_reason") or ""),
        )
    except ab_compare.CompareError as err:
        raise MatrixError(f"platform `{machine['label']}`: {err}") from err
    return machine, evaluated


def summarize_matrix(
    artifacts_dir: str,
    expected: list[str] | None = None,
    allow_partial: bool = False,
) -> tuple[str, dict[str, Any], list[list[Any]]]:
    if not os.path.isdir(artifacts_dir):
        raise MatrixError(f"artifacts directory does not exist: `{artifacts_dir}`")

    discovered: dict[str, tuple[dict[str, str], dict[str, Any]]] = {}
    for entry in sorted(os.listdir(artifacts_dir)):
        leg_dir = os.path.join(artifacts_dir, entry)
        if not os.path.isdir(leg_dir):
            continue
        machine, evaluated = load_platform_dir(leg_dir)
        label = machine["label"]
        if label in discovered:
            raise MatrixError(f"duplicate platform label `{label}` in `{artifacts_dir}`")
        discovered[label] = (machine, evaluated)

    if not discovered:
        raise MatrixError(f"no platform artifact directories found under `{artifacts_dir}`")

    expected_list = list(expected or [])
    missing_labels = [lbl for lbl in expected_list if lbl not in discovered]
    if missing_labels and not allow_partial:
        raise MatrixError(f"missing expected platform artifact(s): {', '.join(missing_labels)}")

    head_shas = sorted({m["head"] for m, _ in discovered.values()})
    if len(head_shas) != 1:
        raise MatrixError(f"inconsistent head commits across platforms: {head_shas}")

    present_labels = sorted(discovered, key=order_key)
    all_labels = present_labels + [lbl for lbl in expected_list if lbl not in discovered]
    any_control = any(ev["control"] for _, ev in discovered.values())

    lines: list[str] = [
        f"## Cross-Platform Benchmark Matrix ({len(present_labels)}/{len(all_labels)} platforms)",
        "",
        f"- head: `{head_shas[0][:12]}`",
        "- absolute times do not compare across different runner CPUs; "
        "read per-platform A/B deltas and A/A bands",
    ]
    if missing_labels:
        lines.append(
            "- **partial matrix** — missing platform(s): "
            + ", ".join(f"`{lbl}`" for lbl in missing_labels)
        )

    lines += [
        "",
        "### Runners",
        "",
        "| platform | os | arch | cpu | rustc | base | mode | state |"
        + (" A/A |change| (med, p90) |" if any_control else ""),
        "|---|---|---|---|---|---|---|---|" + ("---:|" if any_control else ""),
    ]
    for lbl in all_labels:
        lbl_md = ab_compare.md_escape(lbl)
        if lbl not in discovered:
            row = f"| `{lbl_md}` | {DASH} | {DASH} | {DASH} | {DASH} | {DASH} | {DASH} | **MISSING** |"
            if any_control:
                row += f" {DASH} |"
            lines.append(row)
            continue
        m, ev = discovered[lbl]
        base_short = ev["base_rev"][:12]
        row = (
            f"| `{lbl_md}` | `{ab_compare.md_escape(m['os'])}` | `{ab_compare.md_escape(m['arch'])}` | "
            f"{ab_compare.md_escape(m['cpu'])} | `{ab_compare.md_escape(m['rustc'])}` | "
            f"`{base_short}` | `{ev['mode']}` | ok |"
        )
        if any_control:
            spread = ev["aa_spread"]
            if spread:
                row += f" {spread['median_abs_pct']:.2f}%, {spread['p90_abs_pct']:.2f}% |"
            else:
                row += f" {DASH} |"
        lines.append(row)

    # Unified cross-platform benchmark table.
    all_bench_ids = sorted(
        {r["id"] for _, ev in discovered.values() for r in ev["rows"]}
    )
    by_plat_bench: dict[str, dict[str, dict[str, Any]]] = {
        lbl: {r["id"]: r for r in ev["rows"]}
        for lbl, (_, ev) in discovered.items()
    }

    lines += ["", "### Cross-Platform Overview", ""]
    col_headers = []
    for lbl in all_labels:
        lbl_md = ab_compare.md_escape(lbl)
        if lbl in discovered:
            cpu = ab_compare.md_escape(discovered[lbl][0]["cpu"])
            col_headers.append(f"`{lbl_md}`<br>{cpu}")
        else:
            col_headers.append(f"`{lbl_md}`<br>MISSING")
    lines.append("| benchmark | " + " | ".join(col_headers) + " |")
    lines.append("|---|" + "|".join("---:" for _ in all_labels) + "|")

    for bench_id in all_bench_ids:
        cells = [f"`{ab_compare.md_escape(bench_id)}`"]
        for lbl in all_labels:
            if lbl not in discovered or bench_id not in by_plat_bench[lbl]:
                cells.append(DASH)
                continue
            r = by_plat_bench[lbl][bench_id]
            ev = discovered[lbl][1]
            head_str = ab_compare.duration(r["head_ns"])
            if ev["mode"] == "head-only":
                cells.append(head_str)
            elif ev["control"]:
                verdict = r["verdict"]
                tag = f"**{verdict}**" if verdict == "moved" else verdict
                cells.append(f"{head_str} ({r['ab_change_pct']:+.1f}%, {tag})")
            else:
                cells.append(f"{head_str} ({r['ratio'] - 1.0:+.1%})")
        lines.append("| " + " | ".join(cells) + " |")

    # Per-platform detailed sections.
    csv_rows: list[list[Any]] = []
    json_platforms: dict[str, Any] = {}
    for lbl in present_labels:
        m, ev = discovered[lbl]
        lines += ["", ab_compare.render_markdown(ev, heading_level="###").rstrip()]
        csv_rows.extend(ab_compare.iter_csv_rows(ev))
        json_platforms[lbl] = {"machine": m, "evaluation": ev}

    payload: dict[str, Any] = {
        "head_rev": head_shas[0],
        "expected": expected_list,
        "missing": missing_labels,
        "platforms": json_platforms,
    }
    return "\n".join(lines) + "\n", payload, csv_rows


def selftest() -> int:
    """Verify multi-platform aggregation, control summaries, missing-platform handling, and refusals."""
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

    def write_est(crit_dir: str, full_id: str, baseline: str, ns: float, broken: bool = False) -> None:
        bdir = os.path.join(crit_dir, *full_id.split("/"), baseline)
        os.makedirs(bdir, exist_ok=True)
        with open(os.path.join(bdir, "estimates.json"), "w", encoding="utf-8") as handle:
            if broken:
                handle.write("{")
            else:
                json.dump({"median": {"point_estimate": ns}}, handle)
        with open(os.path.join(bdir, "benchmark.json"), "w", encoding="utf-8") as handle:
            json.dump({"full_id": full_id}, handle)

    def make_leg(
        parent: str,
        label: str,
        os_name: str,
        arch: str,
        cpu: str,
        head_sha: str,
        base_sha: str,
        *,
        control: bool = False,
        broken: bool = False,
    ) -> None:
        leg = os.path.join(parent, f"matrix-bench-{label}")
        os.makedirs(leg, exist_ok=True)
        with open(os.path.join(leg, "machine.txt"), "w", encoding="utf-8") as handle:
            handle.write(
                f"label={label}\nos={os_name}\narch={arch}\ncpu={cpu}\n"
                f"rustc=rustc 1.90.0\nhead={head_sha}\nbase={base_sha}\n"
            )
        with open(os.path.join(leg, "ab-meta.json"), "w", encoding="utf-8") as handle:
            json.dump(
                {
                    "mode": "ab-control" if control else "ab",
                    "control": control,
                    "rounds": 2,
                    "base_rev": base_sha,
                    "head_rev": head_sha,
                },
                handle,
            )
        crit = os.path.join(leg, "criterion")
        if control:
            for r in (1, 2):
                write_est(crit, "version", f"base_r{r}", 100.0, broken=broken and r == 1)
                write_est(crit, "version", f"head1_r{r}", 85.0)
                write_est(crit, "version", f"head2_r{r}", 85.5)
        else:
            for r in (1, 2):
                write_est(crit, "version", f"base_r{r}", 100.0, broken=broken and r == 1)
                write_est(crit, "version", f"head_r{r}", 90.0)

    def run_cli(extra: list[str]) -> tuple[int, str]:
        proc = subprocess.run(
            [sys.executable, "-B", os.path.abspath(__file__), *extra],
            capture_output=True,
            text=True,
        )
        return proc.returncode, proc.stdout + proc.stderr

    roots: list[str] = []
    try:
        # 1. Valid multi-platform ABBA aggregation.
        root = tempfile.mkdtemp(prefix="summarize-matrix-selftest-")
        roots.append(root)
        make_leg(root, "ubuntu-x86_64", "Linux", "x86_64", "EPYC", "h" * 12, "b" * 12)
        make_leg(root, "macos-aarch64", "macOS", "arm64", "Apple M1", "h" * 12, "b" * 12)
        csv_out = os.path.join(root, "summary.csv")
        json_out = os.path.join(root, "summary.json")
        code, out = run_cli(
            [
                "--artifacts-dir",
                root,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "--csv",
                csv_out,
                "--json-out",
                json_out,
            ]
        )
        expect("valid 2-platform ABBA summary exits 0", code == 0, out)
        expect("cross-platform table includes both platforms", "`ubuntu-x86_64`" in out and "`macos-aarch64`" in out, out)
        expect("CSV and JSON outputs written", os.path.isfile(csv_out) and os.path.isfile(json_out))

        # 2. Controlled A/B + A/A across platforms.
        root_ctl = tempfile.mkdtemp(prefix="summarize-matrix-ctl-")
        roots.append(root_ctl)
        make_leg(root_ctl, "ubuntu-x86_64", "Linux", "x86_64", "EPYC", "h" * 12, "b" * 12, control=True)
        make_leg(root_ctl, "windows-aarch64", "Windows", "arm64", "Snapdragon", "h" * 12, "b" * 12, control=True)
        code, out = run_cli(["--artifacts-dir", root_ctl])
        expect("controlled matrix summary renders A/A noise and moved verdict", code == 0 and "**moved**" in out and "A/A |change|" in out, out)

        # 3. Missing expected platform fails strictly, succeeds with --allow-partial.
        code, out = run_cli(
            [
                "--artifacts-dir",
                root,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "windows-x86_64",
            ]
        )
        expect("missing expected platform fails without --allow-partial", code == 1 and "windows-x86_64" in out, out)
        code, out = run_cli(
            [
                "--artifacts-dir",
                root,
                "--expect",
                "ubuntu-x86_64",
                "macos-aarch64",
                "windows-x86_64",
                "--allow-partial",
            ]
        )
        expect("missing expected platform renders MISSING with --allow-partial", code == 0 and "**MISSING**" in out, out)

        # 4. Mismatched head SHAs fail.
        root_sha = tempfile.mkdtemp(prefix="summarize-matrix-sha-")
        roots.append(root_sha)
        make_leg(root_sha, "ubuntu-x86_64", "Linux", "x86_64", "EPYC", "a" * 12, "b" * 12)
        make_leg(root_sha, "macos-aarch64", "macOS", "arm64", "Apple M1", "c" * 12, "b" * 12)
        code, out = run_cli(["--artifacts-dir", root_sha])
        expect("inconsistent head SHAs fail", code == 1 and "inconsistent head commits" in out, out)

        # 5. Corrupt estimates.json fails.
        root_bad = tempfile.mkdtemp(prefix="summarize-matrix-bad-")
        roots.append(root_bad)
        make_leg(root_bad, "ubuntu-x86_64", "Linux", "x86_64", "EPYC", "h" * 12, "b" * 12, broken=True)
        code, out = run_cli(["--artifacts-dir", root_bad])
        expect("corrupt estimates.json fails", code == 1 and "cannot read" in out, out)
    finally:
        for r in roots:
            shutil.rmtree(r, ignore_errors=True)

    print("selftest:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--artifacts-dir")
    parser.add_argument("--expect", nargs="*", default=[])
    parser.add_argument("--allow-partial", action="store_true")
    parser.add_argument("--csv")
    parser.add_argument("--json-out")
    args = parser.parse_args()

    if args.selftest:
        return selftest()
    if not args.artifacts_dir:
        parser.error("--artifacts-dir is required")

    try:
        markdown, payload, csv_rows = summarize_matrix(
            args.artifacts_dir,
            expected=args.expect,
            allow_partial=args.allow_partial,
        )
    except MatrixError as err:
        die(str(err))

    if args.csv:
        out_dir = os.path.dirname(os.path.abspath(args.csv))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        with open(args.csv, "w", newline="", encoding="utf-8") as handle:
            writer = csv.writer(handle)
            writer.writerow(ab_compare.CSV_HEADER)
            writer.writerows(csv_rows)

    if args.json_out:
        out_dir = os.path.dirname(os.path.abspath(args.json_out))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        with open(args.json_out, "w", encoding="utf-8") as handle:
            json.dump(payload, handle, indent=2)
            handle.write("\n")

    sys.stdout.write(markdown)
    return 0


if __name__ == "__main__":
    sys.exit(main())
