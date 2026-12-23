"""Turns Criterion's results into one table: nanoseconds for one entry, a row for each work."""

import csv
import json
import pathlib
import sys

MAPS = [
    "skl",
    "skl_writer",
    "skl_dynamic",
    "skl_mvcc",
    "artmap_mvcc",
    "crossbeam_array",
    "crossbeam_boxed",
    "arenaskiplist",
    "arenaskiplist_inserter",
    "ferntree",
    "artmap",
    "artmap_inserter",
    "vart",
]


def main(criterion_home, csv_path):
    results = {}
    for meta_path in pathlib.Path(criterion_home).rglob("new/benchmark.json"):
        meta = json.loads(meta_path.read_text())
        estimates = json.loads((meta_path.parent / "estimates.json").read_text())
        work, keys, entries = meta["group_id"].split("/")
        per_entry = estimates["median"]["point_estimate"] / meta["throughput"]["Elements"]
        results[(int(entries), keys, work, meta["function_id"])] = per_entry

    with open(csv_path, "w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["entries", "keys", "work", "map", "ns_per_entry"])
        for key in sorted(results):
            writer.writerow([*key, f"{results[key]:.2f}"])

    rows = sorted({key[:3] for key in results})
    print("Nanoseconds for one entry, the median. Lower is better.\n")
    print("| entries | keys | work | " + " | ".join(MAPS) + " |")
    print("|---:|---|---|" + "---:|" * len(MAPS))
    for row in rows:
        cells = [results.get((*row, name)) for name in MAPS]
        cells = ["" if cell is None else f"{cell:.1f}" for cell in cells]
        print(f"| {row[0]} | {row[1]} | {row[2]} | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main(*sys.argv[1:])
