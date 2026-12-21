#!/usr/bin/env python3
"""Compare two validated, matched Linux feature grids without inferring an exact startup cost."""
import argparse
import csv
import io
from pathlib import Path

import feature_report as r

DIR = r.DEFAULT.parent
FIELDS = ["wallMs", "cpuMs", "rssMiB", "instructions", "cycles", "branches", "branch-misses",
          "L1-dcache-loads", "L1-dcache-load-misses", "LLC-loads", "LLC-load-misses"]


def differences(small, large):
    for data in (small, large):
        r.validate(data)
    a, b = small["metadata"], large["metadata"]
    r.require((a["scale"], b["scale"]) == (1, 2) and a["suite"] == b["suite"] == "micro",
              "expected both scales of the micro suite")
    for key in ("cpu", "allowed", "machine", "topology", "perf", "events", "toolHashes", "trials",
                "nixpkgs", "settings", "harness", "versions", "builds", "binaries", "toolchain"):
        r.require(a[key] == b[key], f"{key} changed with scale")
    left, right = r.summaries(small["rows"]), r.summaries(large["rows"])
    r.require(left.keys() == right.keys(), "different engine coverage")
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["case", "engine", "measure", "unit", "units1", "units2",
                     "median1", "median2", "difference", "differencePerAdditionalUnit"])
    for case, engine in sorted(left):
        x, y = a["cases"][case], b["cases"][case]
        n, m = x["units"], y["units"]
        r.require(x["unit"] == y["unit"] and (m > n if case != "literal" else m == n == 1),
                  "ambiguous source units")
        for field in FIELDS:
            low = r.med(left, case, engine, field)
            high = r.med(right, case, engine, field)
            change = high - low
            writer.writerow([case, engine, field, x["unit"], n, m, f"{low:.6f}", f"{high:.6f}",
                             f"{change:.6f}", f"{change/(m-n):.9f}" if m > n else ""])
    return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=DIR)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = args.dir / "micro-scaling.csv"
    text = differences(r.load(args.dir / "micro-json"), r.load(args.dir / "micro-double"))
    if args.check:
        r.require(output.read_text() == text, "stale scaling table")
    else:
        output.write_text(text)
    print(f"Checked {len(text.splitlines()) - 1} cross-scale differences")


if __name__ == "__main__":
    main()
