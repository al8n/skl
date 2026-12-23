"""Turns Criterion's results into tables: the places of the maps, and every time.

usage: table.py <criterion directory> <output directory>
"""

import csv
import json
import math
import pathlib
import sys

# A map that has more than one way to insert takes part with its fastest one. The maps with
# versions do other work, and so does iradix when it publishes for 64 inserts at once: they stand in
# the table of times alone.
FAMILIES = {
    "skl new": ["skl_list", "skl_list_writer"],
    "skl old": ["skl", "skl_writer"],
    "artmap": ["artmap", "artmap_inserter"],
    "arctic": ["arctic"],
    "masstree": ["masstree"],
    "ferntree": ["ferntree"],
    "scc": ["scc_treeindex"],
    "concurrent-map": ["concurrent_map"],
    "crossbeam": ["crossbeam_array", "crossbeam_boxed"],
    "arenaskiplist": ["arenaskiplist", "arenaskiplist_inserter"],
    "BTreeMap, lock": ["btreemap_rwlock"],
    "vart": ["vart"],
    "iradix 0.5.0": ["iradix_unsync", "iradix_sync"],
}
ONE_THREAD = [
    "get_hit",
    "get_miss",
    "insert_random",
    "insert_ordered",
    "range",
    "range_short",
    "scan",
    "scan_back",
]
THREADS = ["write_4_threads", "write_1_read_3_threads"]


def places(results, entries, keys, works, title):
    """For each work, the time of each map against the fastest one, and its place."""
    table = {}
    for work in works:
        row = {}
        for family, members in FAMILIES.items():
            times = [results.get((entries, keys, work, name)) for name in members]
            times = [time for time in times if time is not None]
            if times:
                row[family] = min(times)
        if row:
            table[work] = row
    if not table:
        return []

    ratios, ranks = {}, {}
    for work, row in table.items():
        best = min(row.values())
        order = sorted(row, key=row.get)
        for family, time in row.items():
            ratios.setdefault(family, {})[work] = time / best
            ranks.setdefault(family, {})[work] = order.index(family) + 1

    # A mean is only for a map that has every row of the table.
    mean = {
        family: math.exp(sum(map(math.log, of.values())) / len(of))
        for family, of in ratios.items()
        if len(of) == len(table)
    }
    lines = [
        f"\n### {title}: {entries} entries, {keys}\n",
        "| map | " + " | ".join(table) + " | geometric mean | mean place |",
        "|---|" + "---:|" * (len(table) + 2),
    ]
    for family in sorted(ratios, key=lambda family: mean.get(family, math.inf)):
        row = [
            f"{ratios[family][work]:.2f} ({ranks[family][work]})" if work in ratios[family] else "-"
            for work in table
        ]
        if family in mean:
            row += [f"{mean[family]:.2f}", f"{sum(ranks[family].values()) / len(table):.2f}"]
        else:
            row += ["-", "-"]
        lines.append(f"| {family} | " + " | ".join(row) + " |")
    return lines


def times(results, entries, keys):
    """Every time of one size and kind of keys, a row for each map."""
    here = {
        (work, name): ns
        for (of_entries, of_keys, work, name), ns in results.items()
        if (of_entries, of_keys) == (entries, keys)
    }
    works = sorted({work for work, _ in here})
    lines = [
        f"\n### Nanoseconds for one entry, the median: {entries} entries, {keys}\n",
        "| map | " + " | ".join(works) + " |",
        "|---|" + "---:|" * len(works),
    ]
    for name in sorted({name for _, name in here}):
        row = [f"{here[work, name]:.1f}" if (work, name) in here else "" for work in works]
        lines.append(f"| {name} | " + " | ".join(row) + " |")
    return lines


def main(criterion_home, out):
    out = pathlib.Path(out)
    results = {}
    for meta_path in pathlib.Path(criterion_home).rglob("new/benchmark.json"):
        meta = json.loads(meta_path.read_text())
        estimates = json.loads((meta_path.parent / "estimates.json").read_text())
        work, keys, entries = meta["group_id"].split("/")
        per_entry = estimates["median"]["point_estimate"] / meta["throughput"]["Elements"]
        results[(int(entries), keys, work, meta["function_id"])] = per_entry

    with open(out / "results.csv", "w", newline="") as sheet:
        writer = csv.writer(sheet)
        writer.writerow(["entries", "keys", "work", "map", "ns_per_entry"])
        for key in sorted(results):
            writer.writerow([*key, f"{results[key]:.2f}"])

    sizes = sorted({(entries, keys) for entries, keys, _, _ in results})
    lines = ["## Places: the time against the fastest map, and (place)"]
    for entries, keys in sizes:
        lines += places(results, entries, keys, ONE_THREAD, "One thread")
        lines += places(results, entries, keys, THREADS, "Threads")
    lines.append("\n## Times")
    for entries, keys in sizes:
        lines += times(results, entries, keys)

    printed = []
    for log in sorted(out.glob("measure-*.txt")) + sorted(out.glob("pages.txt")):
        for line in log.read_text(errors="replace").splitlines():
            if line.startswith(("memory/", "latency/")) and line not in printed:
                printed.append(line)
    lines += ["\n## Memory, and the time of every single insert\n", "```", *printed, "```"]
    failed = out / "failed.txt"
    if failed.exists():
        lines += ["\n## Failed\n", "```", failed.read_text().rstrip(), "```"]

    (out / "table.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main(*sys.argv[1:])
