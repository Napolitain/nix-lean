#!/usr/bin/env python3
"""Check every sample and regenerate the read-cache benchmark table."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles

ROOT = Path(__file__).resolve().parents[1]
EDITS = {
    "unrelated": (0, 0, "config/revision"),
    "pool": (25, 0, "defaults/pool{}"),
    "shadow": (25, 0, "override/pool{}"),
    "drop-pool": (25, 256, "defaults/pool{}"),
    "rate": (100, 0, "config/rate"),
    "drop-rate": (100, 1024, "config/rate"),
}
STAGES = ("fresh", "start", "refreshBatch")
HEADER = ("sample,case_order,stage_order,edit,changed_path,invalidated_pct,terms,stage,"
          "hits,failures,snapshot_ns,elapsed_ns")
START = "<!-- read-cache-results -->"
END = "<!-- end-read-cache-results -->"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(file):
    samples = defaultdict(dict)
    samples_seen = set()
    with file.open(newline="") as src:
        reader = csv.DictReader(src)
        require(reader.fieldnames == HEADER.split(","), "wrong column order")
        for line, row in enumerate(reader, 2):
            edit, stage = row["edit"], row["stage"]
            sample, case, position = map(int, (row["sample"], row["case_order"], row["stage_order"]))
            ns, elapsed = map(int, (row["snapshot_ns"], row["elapsed_ns"]))
            require(edit in EDITS and stage in STAGES, f"unknown workload in row {line}")
            require(1 <= sample <= 24 and 1 <= case <= 6 and 1 <= position <= 3,
                    f"invalid trial index in row {line}")
            require(ns > 0 and elapsed > 0 and None not in row, f"invalid timing row {line}")
            invalid, errors, path = EDITS[edit]
            require(row["changed_path"] == path.format((sample + 1) % 4), f"wrong edit in row {line}")
            hits = {"fresh": "", "start": "0", "refreshBatch": str(1024 * (100 - invalid) // 100)}
            require((row["terms"], row["hits"], row["failures"], row["invalidated_pct"]) ==
                    ("1024", hits[stage], str(errors), str(invalid)), f"invalid observations in row {line}")
            key = (sample, case, position)
            group = samples[sample, edit]
            require(key not in samples_seen and stage not in group, f"duplicate row {line}")
            samples_seen.add(key)
            group[stage] = (case, ns, elapsed)
    require(len(samples_seen) == 432, "expected 432 observations")
    rows = ["| Edit | Snapshot | Fresh | Start | Refresh | Paired refresh / fresh |",
            "|---|---:|---:|---:|---:|---:|"]
    for edit in EDITS:
        groups = [samples[n, edit] for n in range(1, 25)]
        for group in groups:
            require(set(group) == set(STAGES) and len({v[:2] for v in group.values()}) == 1,
                    f"unpaired stages for {edit}")
        values = [[g["fresh"][1] for g in groups]]
        values.extend([g[k][2] for g in groups] for k in STAGES)
        cols = []
        for series in values:
            low, _, high = quantiles(series, n=4, method="inclusive")
            cols.append(f"{median(series)/1e6:.3f} [{low/1e6:.3f}, {high/1e6:.3f}]")
        ratios = [(g["refreshBatch"][2] + g["fresh"][1]) / (g["fresh"][2] + g["fresh"][1])
                  for g in groups]
        rows.append(f"| {edit} | " + " | ".join(cols) + f" | {median(ratios):.2f}× |")
    return "\n".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--input", type=Path, default=ROOT / "Benchmarks/results/read-cache.csv")
    args = parser.parse_args()
    report = table(args.input)
    if args.check:
        doc = (ROOT / "docs/READ-CACHE.md").read_text()
        require(doc.count(START) == doc.count(END) == 1, "missing or repeated table")
        require(doc.split(START)[1].split(END)[0].strip() == report, "read-cache table is stale")
        print("432 read-cache observations and six summary rows verified")
    else:
        print(report)


if __name__ == "__main__":
    main()
