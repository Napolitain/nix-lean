#!/usr/bin/env python3
"""Reject incomplete or inconsistent trials and reproduce the time, demand and heap tables."""
import argparse
from collections import defaultdict
import csv
import io
import json
from pathlib import Path
import random
import re
from statistics import median, quantiles

import benchmark as b
from field_measure import COMMITS, DEMAND, FLAGS, REAL, SEED, SWITCHES, jobs, source_meta, workloads
from field_profile import GROUPS, validate_census

DEFAULT = b.ROOT / "Benchmarks/results/fields"
PAGE = b.ROOT / "docs/FIELD-BENCHMARKS.md"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def number(row, field, minimum=0):
    value = int(row[field])
    require(value >= minimum and str(value) == row[field], f"invalid {field}")
    return value


def validate(meta, rows):
    cases = workloads()
    require(meta["cases"] == source_meta(cases), "fixture or expected result changed")
    require(meta["versions"] == b.VERSIONS and meta["snixSource"] == b.SNIX_REV, "wrong oracles")
    lock = json.loads((b.ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    require(all(meta["nixpkgs"][k] == lock[k] for k in ("rev", "narHash")), "different nixpkgs")
    require(meta["flags"] == FLAGS and meta["shuffleSeed"] == SEED, "different switches or order")
    for variant, rev in COMMITS.items():
        build = meta["builds"][variant]
        require(build["commit"] == rev and build["wallNs"] > 0 and build["binaryBytes"] > 0,
                f"missing release build {variant}")
        require("-O3" in build["ccFlags"] and "-DNDEBUG" in build["ccFlags"], "non-release build")
    for attr in ("cc", "ccFlags"):
        require(meta["builds"]["previous"][attr] == meta["builds"]["current"][attr], "compiler mismatch")
    for name in (*COMMITS, "nix", "lix", "snix", "retention"):
        require(re.fullmatch(r"[a-f0-9]{64}", meta["binarySha256"][name]), "missing binary hash")
    for name in REAL:
        validate_census(meta["census"][name])
        if meta["samples"]:
            for mode in COMMITS:
                p = meta["samples"][name][mode]
                require(p["samples"] >= 100 and 0 < p["main"] <= p["samples"], "missing worker")
                require(set(p["inclusive"]) == set(GROUPS) and
                        all(0 <= n <= p["samples"] for n in p["inclusive"].values()), "bad samples")
    order = list(jobs(cases))
    trials = meta["trials"]
    require(trials > 0 and len(rows) == len(order) * trials, "incomplete trial grid")
    rng = random.Random(SEED)
    rng.shuffle(order)  # discarded validation round
    it = iter(rows)
    counters = {}
    grouped = defaultdict(list)
    for trial in range(1, trials + 1):
        rng.shuffle(order)
        for phase, name, engine, runs in order:
            row = next(it)
            key = (phase, name, engine)
            require((row["phase"], row["case"], row["engine"]) == key and int(row["runs"]) == runs
                    and int(row["trial"]) == trial, f"out of order or missing {trial} {key}")
            wall = number(row, "wallNs", 1) / 1e6
            cpu = (number(row, "userUs") + number(row, "systemUs")) / 1000
            stats = dict(wallMs=wall, cpuMs=cpu, rssMiB=number(row, "rssBytes", 1) / 2**20)
            if phase == "batch":
                for stage in ("parse", "validate", "compile", "eval"):
                    stats[stage + "Ms"] = number(row, stage + "Ns") / 1e6
                require(stats["evalMs"] > 0 and sum(stats[k + "Ms"] for k in
                        ("parse", "validate", "compile", "eval")) <= wall, "invalid stage times")
                stats["evalMs"] /= runs
                if engine == "vm":
                    require(row["fold"] == row["prune"] == "True", "incorrect VM flags")
                else:
                    require(row["globalsCache"] == row["fastIntersect"] == "True", "wrong interpreter flags")
                    for col, flag in SWITCHES.items():
                        expected = "" if engine == "previous" else str(flag not in FLAGS[engine])
                        require(row[col] == expected, f"wrong {col} for {engine}")
                    demand = {k: number(row, k) for k in DEMAND}
                    require(counters.setdefault(name, demand) == demand, f"demand differed for {name}")
            else:
                require(not any(row[k] for k in b.FIELDS[b.FIELDS.index("parseNs"):]),
                        "statistics in uninstrumented run")
            grouped[key].append(stats)
    return cases, grouped, counters


def table(grouped):
    summary = {}
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["phase", "case", "engine", "metric", "n", "min", "p25", "median", "p75", "p95", "max"])
    for key, records in sorted(grouped.items()):
        for metric in records[0]:
            column = [r[metric] for r in records]
            ps = quantiles(column, n=100, method="inclusive") if len(column) > 1 else column * 99
            cells = (min(column), ps[24], median(column), ps[74], ps[94], max(column))
            writer.writerow([*key, metric, len(column), *[f"{v:.9f}" for v in cells]])
            summary[(*key, metric)] = cells
    return out.getvalue(), summary


def report(meta, cases, values, demand):
    def ms(name, mode, phase="process", metric="wallMs"):
        return values[phase, name, mode, metric][2]

    def interval(name, mode, phase, metric):
        _, low, middle, high, _, _ = values[phase, name, mode, metric]
        return f"{middle:.2f} ({low:.2f}–{high:.2f})"

    def change(a, b):
        return f"{(b / a - 1) * 100:+.1f}%"

    machine = meta["machine"]
    lines = ["# Interpreter dispatch and mapped fields", "",
             f"Measured on an {machine['cpu']} with {machine['logicalCPUs']} logical CPUs and "
             f"{machine['ramBytes'] / 2**30:.0f} GiB RAM. Each row summarizes {meta['trials']} "
             "shuffled rounds after one complete warm-up round. Times are milliseconds. "
             "All comparisons check the complete typed answer. Negative changes mean a reduction.", "",
             "## Fresh processes", "",
             "Median wall time includes launch, parsing, evaluation, serialization and shutdown. "
             "The previous and current builds show the middle 50% in parentheses. "
             "The last column compares current NixLean with upstream. Ratios above one are slower.", "",
             "| Workload | Nix | Lix | Snix | Previous | Current | Change | Current / Nix |",
             "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for name in cases:
        previous, current = [ms(name, e) for e in COMMITS]
        times = " | ".join(f"{ms(name, e):.2f}" for e in ("nix", "lix", "snix"))
        intervals = " | ".join(interval(name, e, "process", "wallMs") for e in COMMITS)
        lines.append(f"| {name} | {times} | {intervals} | {change(previous, current)} | "
                     f"{current / ms(name, 'nix'):.2f}× |")
    lines.extend(["", "## Process memory and CPU", "",
                  "Peak RSS is measured per child in MiB. CPU is user plus system time.", "",
                  "| Workload | Nix RSS | Previous RSS | Current RSS | Change | Nix CPU | Previous CPU | Current CPU |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|"])
    for name in cases:
        modes = ("nix", *COMMITS)
        rss = [ms(name, e, metric="rssMiB") for e in modes]
        memory = " | ".join(f"{v:.2f}" for v in rss)
        cpu = " | ".join(f"{ms(name, e, metric='cpuMs'):.2f}" for e in modes)
        lines.append(f"| {name} | {memory} | {change(*rss[1:])} | {cpu} |")
    lines.extend(["", "## Repeated evaluation", "",
                  "Median microseconds per evaluation from internal timers. Each process parses and checks "
                  "its input once. Each evaluation gets a fresh heap and forces the same result. Imports "
                  "are read and parsed again. Disabled switches off all three changes. Other columns "
                  "disable a single change in the current build.", "",
                  "| Workload | Previous | Disabled | No shared dispatch | No compact fields | "
                  "No linear index | Current | Change vs previous |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|"])
    for name in cases:
        times = [ms(name, e, "batch", "evalMs") * 1000 for e in
                 ("previous", "disabled", "no-sharing", "no-compact", "no-linear", "current")]
        numbers = " | ".join(f"{v:.3f}" for v in times)
        lines.append(f"| {name} | {numbers} | {change(times[0], times[-1])} |")
    lines.extend(["", "## Demand and retention", "",
                  "Every interpreter batch agreed on seven demand counters, including error-free reads and "
                  "heap size. The census is a separate pure-globals observation of the same serialized answer. "
                  "It counts references, including repeated references to shared objects. Bytes cover the main "
                  "source plus successful text reads. They do not measure retained string allocation.", "",
                  "| Case | Timed cells | Forced | Applications | Imports | Hits | Pure cells | Captures | "
                  "Frame references | Source bytes | Packed calls | Interned keys |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"])
    for name in REAL:
        d = demand[name]
        c = meta["census"][name]["current"]
        cols = [d[k] for k in ("cells", "forced", "applications", "imports", "importHits")]
        cols.extend(c[k] for k in ("heap", "captures", "frameRefs", "readBytes"))
        cols.extend([c["cells"].get("packed2", 0), c["internedKeys"]])
        lines.append(f"| {name} | " + " | ".join(f"{n:,}" for n in cols) + " |")
    if meta["samples"]:
        lines.extend(["", "## Stack samples", "",
                      "Separate two-second macOS sample runs with a requested 2 ms interval. Each column gives "
                      "the percentage of worker-thread stacks containing at least one matching symbol. "
                      "Categories overlap. Forcing includes nested parsing and map operations. Inlining and "
                      "stack truncation can hide frames. These are sampling observations, not CPU counter readings.", "",
                      "| Case | Build | Samples | Parser | Maps | RC | Force | Allocator | Filesystem |",
                      "|---|---|---:|---:|---:|---:|---:|---:|---:|"])
        for name in REAL:
            for e in COMMITS:
                p = meta["samples"][name][e]
                parts = " | ".join(f"{100 * p['inclusive'][k] / p['samples']:.1f}%" for k in GROUPS)
                lines.append(f"| {name} | {e} | {p['samples']} | {parts} |")
    lines.extend(["", "## Reproduction", "",
                  "The Hello programs demand nine metadata fields using the direct package entry. "
                  "They do not demand a derivation. The IDs workload serializes 406 definitions. "
                  "Mapped and zipped sum every result over 2,048 fields. See the [programs](../scripts/field_measure.py), "
                  "[benchmark protocol](../BENCHMARKS.md) and [optimization proofs](FIELD-INDEX.md).", "",
                  "| Release | Commit | Build wall time (s) | Binary (MiB) | Version command (ms) |",
                  "|---|---|---:|---:|---:|"])
    for e, rev in COMMITS.items():
        d = meta["builds"][e]
        lines.append(f"| {e} | [{rev[:9]}](https://github.com/Napolitain/nix-lean/commit/{rev}) | "
                     f"{d['wallNs'] / 1e9:.2f} | {d['binaryBytes'] / 2**20:.2f} | "
                     f"{ms('version', e, 'launch'):.2f} |")
    lines.extend(["", "Build costs are individual clean Lake builds in order. The OS caches were warm. "
                  "The runner makes no placement requests, does not flush caches and disables the Nix "
                  "and Lix evaluation caches. Each version command is timed separately. "
                  "The VM is measured only on the two accepted scalar cases. "
                  "For all phases, CPU times, peak RSS, stage timings, ranges, quartiles and interpolated "
                  "95th percentiles see the [CSV summary](../Benchmarks/results/fields.summary.csv). "
                  "With nine trials the upper tail is only descriptive.", "",
                  "Prepare the pinned [Snix checkout and release binary](DIFFERENTIAL.md), fetch both Git "
                  "revisions and run from the project root.", "", "~~~sh",
                  "nix develop --command python3 scripts/field_measure.py",
                  "nix develop --command python3 scripts/field_report.py --input .work/benchmarks/fields",
                  "nix develop --command python3 scripts/field_report.py --check", "~~~", "",
                  "The first two commands create a local data set. The last verifies the "
                  "[published rows](../Benchmarks/results/fields.csv), [metadata](../Benchmarks/results/fields.json) "
                  "and tables. Full source and binary digests, compiler flags, platform, CPU cache geometry "
                  "and the two heap inventories are in the metadata."])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    base = args.input
    raw = base.with_suffix(".csv")
    meta = json.loads(base.with_suffix(".json").read_text(), object_pairs_hook=b.unique_keys)
    require(b.digest(raw.read_bytes()) == meta["sha256CSV"], "sample digest mismatch")
    if base == DEFAULT:
        require(meta["trials"] == 9 and meta["samples"], "expected complete published measurements")
    with raw.open(newline="") as src:
        reader = csv.DictReader(src)
        require(reader.fieldnames == b.FIELDS, "unrecognized columns")
        rows = list(reader)
    cases, grouped, demand = validate(meta, rows)
    summary, values = table(grouped)
    text = report(meta, cases, values, demand)
    page = PAGE if base == DEFAULT else base.with_suffix(".md")
    for path, data in [(page, text), (base.with_suffix(".summary.csv"), summary)]:
        if args.check:
            require(path.read_text() == data, f"outdated {path}")
        else:
            path.write_text(data)
    print(f"Verified {len(rows)} matched trials across {len(grouped)} combinations")


if __name__ == "__main__":
    main()
