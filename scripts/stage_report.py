#!/usr/bin/env python3
"""Replay and check the complete hardware grid, including workload inputs and native build controls."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import subprocess

import benchmark as b
import feature_report as r
from linux_report import csv_text, environment, require, sha, verify_sample
import stage_bench as runner
import stage_cases as s

STUDY = "820ee96"


def sources(meta, versions):
    r.check_revisions(meta, versions)
    for f in set(runner.COLLECTOR) - set(r.HARNESSES):
        accepted = {b.digest((b.ROOT / "scripts" / f).read_bytes())}
        if f == "stage_cases.py":
            # The published study predates staged imports as the default.
            accepted.add(b.digest(subprocess.check_output(
                ["git", "show", f"{STUDY}:scripts/{f}"], cwd=b.ROOT)))
        require(meta["harness"][f] in accepted, f"changed script {f}")
    for label, digest in meta["driverSources"].items():
        name, program = label.split("/")
        blob = versions[name] + ":" + s.PARSER[program]
        data = subprocess.check_output(["git", "show", blob], cwd=b.ROOT)
        require(b.digest(data) == digest, f"changed program {blob}")


def verify_diagnostics(cases, manifest, meta):
    diagnostics = meta["diagnostics"]
    require(set(diagnostics) == set(cases), "incomplete diagnostics")
    for name in cases:
        demand = None
        entry = manifest[name]
        expected = set(entry["modes"]) - {"nix", "lix"}
        require(set(diagnostics[name]) == expected, "missing or extra mode")
        for mode in expected:
            current = s.check_stats(name, mode, entry, diagnostics[name][mode])
            if current is not None:
                require(demand is None or demand == current, f"changed logical demand {name}")
                demand = current


def verify_rows(rows, manifest, trials):
    rng = random.Random(runner.SEED)
    todo = runner.schedule(manifest)
    require(len(rows) == trials * len(todo), "incomplete workload grid")
    rng.shuffle(todo)
    it = iter(rows)
    common = {"trial", "phase", "case", "engine"}
    pmu = {"counts", "runningPercent", "runtimeNs"}
    fields = {"wall": {"wallNs", "userUs", "systemUs"}, "rss": {"rssBytes"}, "core": pmu, "cache": pmu}
    rss = Counter()
    for trial in range(1, trials + 1):
        rng.shuffle(todo)
        for job in todo:
            row = next(it)
            require(type(row["trial"]) is int and row["trial"] == trial and
                    (row["phase"], row["case"], row["engine"]) == job, "wrong case, order or trial")
            phase = row["phase"]
            require(set(row) == common | fields[phase], "missing field or mixed phase")
            if phase == "wall":
                require(all(type(row[k]) is int and row[k] >= 0 for k in fields[phase]) and
                        row["wallNs"] and row["userUs"] + row["systemUs"], "bad timing field")
            elif phase == "rss":
                peak = row["rssBytes"]
                require(type(peak) is int and peak > 0 and peak % 1024 == 0, "bad peak size")
                rss[peak] += 1
            else:
                verify_sample(row)
    require(len(rss) > 1 and rss.most_common(1)[0][1] * 2 < sum(rss.values()), "suspect memory floor")


def validate(data, versions=None):
    m = data["metadata"]
    cases, manifest = s.plan(m["suite"], m["scale"])
    require(m["cases"] == manifest, "workload or mode flags differ")
    trees = set(runner.native_keys(manifest))
    bins = trees | ({"nix", "lix"} if m["suite"] == "language" else {"nix"})
    require(set(m["builds"]) == trees and set(m["binaries"]) == set(m["versions"]) == bins, "wrong engines")
    require(all(sha(t["releaseSha256"]) and type(t["size"]) is int and t["size"] > 0
                for t in m["builds"].values()), "invalid release build")
    environment(m, bins)
    require(m["orderSeed"] == runner.SEED, "different order seed")
    require(set(m["harness"]) == set(runner.COLLECTOR) and all(sha(v) for v in m["harness"].values()),
            "incomplete collector")
    aux = runner.corpus_tools(manifest)
    require("GNU" in m["timer"] and set(m["toolHashes"]) == aux | {"time", "perf"}
            and all(sha(v) for v in m["toolHashes"].values()), "missing measurement tools")
    require(set(m["driverSources"]) == aux and all(sha(v) for v in m["driverSources"].values()),
            "missing parser executable sources")
    verify_diagnostics(cases, manifest, m)
    verify_rows(data["rows"], manifest, m["trials"])
    if versions is not None:
        sources(m, versions)


def render(data, prefix, check):
    m = dict(data["metadata"])
    # The corpus runner reads a directory and has no evaluation statistics.
    if m["suite"] == "corpus":
        m["diagnostics"] = {name: {} for name in m["cases"]}
    if m["suite"] == "language":
        m["suite"] = "micro"
    groups = r.summaries(data["rows"])
    for suffix, text in ((".md", r.table(m, groups)), (".summary.csv", csv_text(groups))):
        target = prefix.with_suffix(suffix)
        if check:
            require(target.read_text() == text, f"stale {target}")
        else:
            target.write_text(text)
    return len(groups)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--revision", action="append", nargs=2, metavar=("NAME", "REV"), default=[])
    parser.add_argument("--graphs", action="append", nargs=3, metavar=("NAME", "GRAPH", "REGISTRATION"),
                        default=[])
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = r.load(args.prefix)
    m = data["metadata"]
    versions = dict(args.revision)
    require(len(versions) == len(args.revision), "duplicate revision")
    if args.check:
        require(versions, "supply every release when replaying published results")
    validate(data, versions or None)
    if args.graphs:
        from graph_provenance import check_engine
        case = m["cases"]["drv-x86_64-linux"]
        expect = {mode["program"] for mode in case["modes"].values()}
        require(len(args.graphs) == len(expect) and {k for k, _, _ in args.graphs} == expect,
                "supply each measured executable exactly once")
        for name, graph, registration in args.graphs:
            check_engine(m["binaries"][name], "x86_64-linux", Path(graph), Path(registration))
    groups = render(data, args.prefix, args.check)
    print("Verified", len(data["rows"]), "observations,", groups, "configurations and",
          len(args.graphs), "graph pairs")


if __name__ == "__main__":
    main()
