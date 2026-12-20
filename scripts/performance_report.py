#!/usr/bin/env python3
"""Check all four-way benchmark inputs, trial groups and refresh masks. Render Markdown."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import random
import re
import sys

from bench_cases import suite
from bench_report import distribution, regenerate
from benchmark import ROOT, VERSIONS, SNIX_REV, VM_FLAGS, batch_size, digest, expected_hash, plan

STAGES = ("fresh", "start", "refreshBatch")
ENGINES = ("nix", "lix", "snix", "interpreter", "vm")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def csv_rows(path):
    with path.open(newline="") as src:
        return list(csv.DictReader(src))


def verify_process(directory):
    meta = json.loads((directory / "final.json").read_text())
    cases = list(suite())
    trials = meta["trials"]
    require(not meta["smoke"] and trials >= 3, "need repeated trials")
    require(meta["versions"] == VERSIONS and meta["snixSource"] == SNIX_REV, "wrong engines")
    require(re.fullmatch("[0-9a-f]{40}", meta["sourceCommit"] or ""), "missing clean revision")
    lock = json.loads((ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    require(meta["nixpkgs"] == {k: lock[k] for k in ("rev", "narHash")}, "wrong package source")
    require(set(meta["binarySha256"]) == set(VERSIONS) and
            all(re.fullmatch("[0-9a-f]{64}", v) for v in meta["binarySha256"].values()),
            "missing executable digests")
    require(set(meta["cases"]) == {c.name for c in cases}, "workload set changed")
    for case in cases:
        row = meta["cases"][case.name]
        require(row["bytes"] == len(case.expr.encode()) and row["sha256"] == digest(case.expr.encode()) and
                row["expectedSha256"] == expected_hash(case), f"{case.name} has changed")
        require((row["vm"], row["encoded"], row["lib"], row["seed"]) ==
                (case.vm, case.encoded, case.lib, case.seed), f"{case.name} flags changed")

    raw = csv_rows(directory / "final.csv")
    wanted = []
    rng = random.Random(meta["shuffleSeed"])
    jobs = list(plan(VERSIONS, cases))
    for trial in range(1, trials + 1):
        rng.shuffle(jobs)
        for phase, engine, group in jobs:
            for case in group:
                runs = batch_size(engine, case) if phase == "batch" else 1
                wanted.append((trial, phase, case.name if case else "version", engine, runs))
    actual = [(int(r["trial"]), r["phase"], r["case"], r["engine"], int(r["runs"]))
              for r in raw]
    require(actual == wanted, "missing, extra or reordered measurements")
    for i, r in enumerate(raw):
        require(int(r["wallNs"]) > 0 and int(r["rssBytes"]) > 0, "missing wall time or memory")
        if r["case"] == "after-edit":
            prev = raw[i-1]
            require(i > 0 and prev["case"] == "before-edit" and
                    all(prev[k] == r[k] for k in ("trial", "engine", "phase")), "unpaired edit")
        if r["phase"] in ("batch", "stages"):
            engine = r["engine"]
            if engine in VM_FLAGS:
                expected = (str(engine in ("vm", "vm-no-prune")), str(engine in ("vm", "vm-no-fold")))
                require((r["fold"], r["prune"]) == expected, "VM flags")
            else:
                expected = (str(engine != "interpreter-no-globals"), str(engine != "interpreter-scan"))
                require((r["globalsCache"], r["fastIntersect"]) == expected, "interpreter flags")
    summary = directory / "final.summary.csv"
    require(regenerate(directory / "final") == summary.read_text(), "summary differs from raw data")
    return meta, {(r["phase"], r["case"], r["engine"]): r for r in csv_rows(summary)}


def verify_refresh(path):
    rows = csv_rows(path)
    require(len(rows) == 216, "expected 24 refresh rounds")
    groups, orders, symbols = defaultdict(list), defaultdict(list), defaultdict(list)
    for i, row in enumerate(rows):
        sample, case, position = i // 9 + 1, (i // 3) % 3 + 1, i % 3 + 1
        require([int(row[k]) for k in ("sample", "case_order", "stage_order")] ==
                [sample, case, position], "missing or reordered samples")
        pct, stage, key = int(row["invalidated_pct"]), row["stage"], row["edited_symbol"]
        edit = {0: "revision", 25: f"pool{(sample+1) % 4}", 100: "workerMiB"}
        require(key == edit.get(pct) and stage in STAGES, "wrong edited symbol or stage")
        require(row["terms"] == "1024" and int(row["elapsed_ns"]) > 0, "invalid refresh measurement")
        expected = {"fresh": "", "start": "0", "refreshBatch": str(1024 * (100 - pct) // 100)}
        require(row["hits"] == expected[stage], "wrong refresh hit count")
        groups[pct, stage].append(int(row["elapsed_ns"]) / 1000)
        orders[sample, pct].append(stage)
        symbols[key].append((sample, pct))
    require(len(orders) == 72 and all(len(k) == 3 and set(k) == set(STAGES) for k in orders.values()),
            "incomplete refresh stage coverage")
    for keys in symbols.values():
        counts = Counter(tuple(orders[k]) for k in set(keys))
        require(len(counts) == 6 and len(set(counts.values())) == 1, "unbalanced stage order")
    return {k: distribution(v) for k, v in groups.items()}


def interval(values):
    lo, mid, hi = map(float, values)
    return f"{mid:.2f} ({lo:.2f}–{hi:.2f})"


def report(directory):
    meta, table = verify_process(directory)
    cache = verify_refresh(directory / "incremental.csv")
    out = ["# Repeated measurements", "",
           f"The four-way run recorded {meta['samples']:,} samples across {meta['trials']} rounds.",
           "Each entry gives the median and the 25th to 75th percentiles in parentheses.",
           "A dash marks work outside the VM’s domain. All supported runs checked the same output.",
           "See [method and interpretation](../../BENCHMARKS.md), [raw samples](final.csv),",
           "[machine and toolchain](final.json) and [all summary columns](final.summary.csv).", ""]
    cases = list(suite())

    def seen(phase, case, engine, metric):
        row = table.get((phase, case, engine))
        return "—" if row is None else interval(row[metric + "_" + p] for p in ("p25", "p50", "p75"))

    def heading(title, engines):
        out.extend([f"## {title}", "", "| Workload | " + " | ".join(engines) + " |",
                    "|---|" + "---:|" * len(engines)])

    for label, metric in [("Wall time in ms", "wallMs"), ("Child CPU time in ms", "cpuMs"),
                          ("Peak resident memory in MiB", "rssMiB")]:
        heading(label, ("Nix", "Lix", "Snix", "Interpreter", "VM"))
        for case in cases:
            vals = [seen("process", case.name, e, metric) for e in ENGINES]
            out.append("| " + case.name + " | " + " | ".join(vals) + " |")
        out.append("")

    heading("Repeated execution in µs per evaluation", ("Interpreter", "VM", "No folding",
                                                         "No pruning", "No VM passes"))
    for c in cases:
        if c.vm:
            vals = [seen("batch", c.name, e, "evalUsPerRun") for e in
                    ("interpreter", "vm", "vm-no-fold", "vm-no-prune", "vm-no-opt")]
            out.append("| " + c.name + " | " + " | ".join(vals) + " |")
    out += ["", "Each VM batch reuses the already compiled program. See the summary CSV",
            "for separate parsing, validation and compilation times. A folded constant",
            "can reduce a large computation to one instruction.", ""]
    heading("Interpreter switches in µs per evaluation", ("Default", "Rebuild globals", "Scan right set"))
    for c in cases:
        if any(("batch", c.name, e) in table for e in ("interpreter-no-globals", "interpreter-scan")):
            vals = [seen("batch", c.name, e, "evalUsPerRun") for e in
                    ("interpreter", "interpreter-no-globals", "interpreter-scan")]
            out.append("| " + c.name + " | " + " | ".join(vals) + " |")
    out += ["", "A dash in the switch table means that configuration was omitted from the plan.", "",
            "## In-memory scalar refresh in µs per 1,024 queries", "",
            "Each cell covers 24 batches. [Experiment](../../docs/INCREMENTAL-BENCH.md) · "
            "[Raw samples](incremental.csv)", "",
            "| Changed dependencies | Refresh hits | Fresh | Build cache | Refresh cache |",
            "|---:|---:|---:|---:|---:|"]
    for pct in (0, 25, 100):
        hits = 1024 * (100 - pct) // 100
        out.append(f"| {pct}% | {hits} | " + " | ".join(interval(cache[pct, s]) for s in STAGES) + " |")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", type=Path, default=ROOT / "Benchmarks/results")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    md = report(args.dir)
    path = args.dir / "observations.md"
    if args.check:
        require(path.read_text() == md, "published tables differ from checked results")
        print("Checked trial groups, source inputs, edit pairs, optimization flags and refresh masks")
    else:
        path.write_text(md)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as err:
        sys.exit(f"performance report: {err}")
