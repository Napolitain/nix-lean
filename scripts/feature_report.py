#!/usr/bin/env python3
"""Replay Linux feature comparisons from compressed per-command observations."""
import argparse
from collections import Counter, defaultdict
import gzip
import io
import json
from pathlib import Path
import random
import subprocess
import tarfile

import benchmark as b
from feature_bench import HARNESSES, SEED, examples, invocation, manifest, schedule
from linux_report import csv_text, distribution, environment, require, sha, summarize, verify_sample

DUTIES = ("applications", "cells", "expressions", "forced", "importHits", "imports", "readyReads")
PREVIOUS = "b4f00edc6479aec804cf44726b8638c409bf2f5e"
ENCODER = "a52bf2f7a90feee06d09681bc6a181f8d849a093"
TOOLS = "780c2b3c0c8cfaef7990e6393d2b25509abb0020"
DEFAULT = b.ROOT / "Benchmarks/results/micro-json"


def load(prefix):
    payload = gzip.decompress(prefix.with_suffix(".json.gz").read_bytes())
    return json.loads(payload, object_pairs_hook=b.unique_keys)


def historical_inputs(commit):
    data = subprocess.check_output(["git", "archive", commit], cwd=b.ROOT)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        files = {Path(f.name): archive.extractfile(f).read() for f in archive if f.isfile()}
    names = [Path(k) for k in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                             "Main.lean", "NixLean.lean", "flake.lock", "builtins.json")]
    names += sorted(k for k in files if k.parts[0] == "NixLean" and k.suffix == ".lean")
    names += sorted(k for k in files if k.parts[0] == "vendor")
    return b.digest(b"".join(k.as_posix().encode() + b"\0" + files[k] + b"\0" for k in names))


def check_revisions(meta, revisions):
    require(set(revisions) == set(meta["builds"]), "missing commit for native build")
    for name, commit in revisions.items():
        require(meta["builds"][name]["releaseSha256"] == historical_inputs(commit),
                f"{name} source digest mismatch")
    for file in HARNESSES:
        if file in ("feature_bench.py", "feature_cases.py", "linux_counters.py"):
            src = (b.ROOT / "scripts" / file).read_bytes()
        else:
            src = subprocess.check_output(["git", "show", f"{TOOLS}:scripts/{file}"], cwd=b.ROOT)
        require(meta["harness"][file] == b.digest(src), f"changed script {file}")


def check_diagnostics(diagnostic, variant, engine, runs):
    require(diagnostic["engine"] == engine and diagnostic["runs"] == runs, "invalid engine or repetitions")
    for key in ("parseNs", "validateNs", "compileNs", "evalNs"):
        require(type(diagnostic[key]) is int and diagnostic[key] >= 0, "missing stage observation")
    if engine == "vm":
        require(diagnostic["fold"] is (variant not in ("no-fold", "no-opt")), "wrong folding switch")
        require(diagnostic["prune"] is (variant not in ("no-prune", "no-opt")), "wrong pruning switch")
    else:
        for key in DUTIES:
            require(type(diagnostic[key]) is int and diagnostic[key] >= 0, "missing logical demand")
        for key, disabled in (("fastIntersect", "no-fast-intersect"), ("linearFields", "no-linear-fields"),
                              ("sharedOps", "no-shared-ops"), ("compactFields", "no-compact-fields"),
                              ("globalsCache", "no-globals-cache")):
            require(diagnostic[key] is (variant != disabled), "wrong interpreter optimization")


def validate(data):
    m, rows = data["metadata"], data["rows"]
    environment(m, m["binaries"])
    require("GNU" in m["timer"] and set(m["toolHashes"]) == {"perf", "time"}
            and all(sha(s) for s in m["toolHashes"].values()), "unidentified measurement tools")
    require(m["orderSeed"] == SEED and set(m["harness"]) == set(HARNESSES)
            and all(sha(d) for d in m["harness"].values()), "missing harness provenance")
    require(set(m["builds"]) in ({"current"}, {"current", "previous"}), "unexpected builds")
    require(set(m["binaries"]) - {"lix"} == {"nix", *m["builds"]}, "missing evaluator")
    for build in m["builds"].values():
        require(sha(build["releaseSha256"]) and build["size"] > 0, "missing release digest")
    require(type(m["scale"]) is int and m["scale"] in (1, 2), "unsupported scale")
    if m["suite"] in ("metadata", "hello"):
        require(m["scale"] == 1, "fixed package workloads have one scale")
    if m["suite"] == "switches":
        require("previous" not in m["builds"], "switches require a single release")
    cases, info = examples(m["suite"], m["scale"])
    require(m["cases"] == manifest(cases, info), "workload, prediction, or expected result differs")
    order = schedule(m["suite"], cases, info, "previous" in m["binaries"], "lix" in m["binaries"])
    require(len(rows) == m["trials"] * len(order), "incomplete workload grid")
    repetitions = {}
    seen = set()
    for phase, name, variant in order:
        if phase != "wall":
            continue
        _, engine, runs = invocation(m["suite"], cases[name], info[name], variant, m["binaries"])
        repetitions[name, variant] = runs
        if engine in ("nix", "lix"):
            continue
        diag = m["diagnostics"][name][variant]
        check_diagnostics(diag, variant, engine, runs)
        if engine == "interpreter":
            control = m["diagnostics"][name]["current"]
            require(all(diag[k] == control[k] for k in DUTIES), f"changed demand {name} {variant}")
        seen.add((name, variant))
    expected = {(k, v) for k, keyed in m["diagnostics"].items() for v in keyed}
    require(expected == seen, "incomplete or unexpected stage observations")
    rng = random.Random(SEED)
    rng.shuffle(order)
    it = iter(rows)
    base = {"case", "engine", "phase", "runs", "trial"}
    timing = {"wallNs", "userUs", "systemUs"}
    counters = {"counts", "runningPercent", "runtimeNs"}
    fields = {"wall": timing, "rss": {"rssBytes"}, "core": counters, "cache": counters}
    rss = Counter()
    for trial in range(1, m["trials"] + 1):
        rng.shuffle(order)
        for job in order:
            row = next(it)
            phase, name, variant = job
            require((row["phase"], row["case"], row["engine"]) == job and row["trial"] == trial,
                    "trial out of order or duplicated")
            require(type(row["trial"]) is int and type(row["runs"]) is int
                    and row["runs"] == repetitions[name, variant], "wrong run count")
            require(set(row) == base | fields[phase], "missing field or mixed measurement phases")
            if phase == "wall":
                for k in ("wallNs", "userUs", "systemUs"):
                    require(type(row[k]) is int and row[k] >= 0, f"invalid {k}")
                require(row["wallNs"] and row["userUs"] + row["systemUs"], "empty wall observation")
            elif phase == "rss":
                value = row["rssBytes"]
                require(type(value) is int and value > 0 and value % 1024 == 0, "invalid peak RSS")
                rss[value] += 1
            else:
                verify_sample(row)
    require(len(rss) > 1 and rss.most_common(1)[0][1] * 2 < sum(rss.values()), "suspect memory floor")
    return cases


def summaries(rows):
    by_metric = summarize(row for row in rows if row["phase"] != "rss")
    memory = defaultdict(list)
    for row in rows:
        if row["phase"] == "rss":
            memory[row["case"], row["engine"]].append(row["rssBytes"] / 2**20)
    for k, dist in memory.items():
        by_metric[k]["rssMiB"] = distribution(dist)
    return by_metric


def med(groups, name, engine, field):
    return groups[name, engine][field]["median"]


def table(m, groups):
    lines = ["# " + m["suite"].capitalize() + " observations on Linux", "",
             f"CPU {m['cpu']} · {m['trials']} measured rounds · {m['machine']['cpu']} · "
             f"{m['perf']} · {m['versions']['nix']}", "",
             "Times are median whole-command milliseconds. IQR gives the middle half of wall times. "
             "Memory and both PMU groups come from separate invocations. Counts are user-mode only. "
             "A measured difference alone does not establish a cause. "
             f"Scale {m['scale']} uses one discarded round.", "",
             "| Input | Engine | Runs | Wall | IQR | p95 | CPU | MiB | M instructions | IPC | L1D MPKI | LLC MPKI |",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for name, engine in sorted(groups):
        g = groups[name, engine]
        wall = g["wallMs"]
        runs = m["diagnostics"][name].get(engine, {}).get("runs", 1)
        lines.append(f"| {name} | {engine} | {runs} | {wall['median']:.3f} | "
                     f"{wall['q25']:.3f}–{wall['q75']:.3f} | {wall['p95']:.3f} | "
                     f"{g['cpuMs']['median']:.3f} | {g['rssMiB']['median']:.2f} | "
                     f"{g['instructions']['median']/1e6:.3f} | {g['ipc']['median']:.2f} | "
                     f"{g['L1-dcacheMPKI']:.2f} | {g['LLCMPKI']:.2f} |")
    if m["suite"] in ("micro", "switches"):
        lines += ["", "## Hypotheses and counts", "",
                  "Predictions are recorded with the inputs. Some concern future changes. "
                  "The metric columns show whole-command medians. A cost per operation would also "
                  "include process startup, parsing and output. Units describe the source workload.", "",
                  "| Input | Units per run | Hypothesis | Event | Engine | Count |",
                  "|---|---|---|---|---|---:|"]
        for name, entry in sorted(m["cases"].items()):
            metric, prediction = entry["metric"], entry["hypothesis"].replace("|", "&#124;")
            for case, engine in sorted(groups):
                if case != name:
                    continue
                count = med(groups, name, engine, metric)
                lines.append(f"| {name} | {entry['units']} {entry['unit']} | {prediction} | "
                             f"{metric} | {engine} | {count:,.0f} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=DEFAULT)
    parser.add_argument("--previous", default=PREVIOUS)
    parser.add_argument("--current", default=ENCODER)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-revisions", action="store_true")
    a = parser.parse_args()
    data = load(a.prefix)
    cases = validate(data)
    m, rows = data["metadata"], data["rows"]
    if a.check_revisions:
        versions = {"current": a.current}
        if "previous" in m["builds"]:
            versions["previous"] = a.previous
        check_revisions(m, versions)
    groups = summaries(rows)
    for suffix, content in [(".summary.csv", csv_text(groups)), (".md", table(m, groups))]:
        path = a.prefix.with_suffix(suffix)
        if a.check:
            require(path.read_text() == content, f"stale {path}")
        else:
            path.write_text(content)
    print(f"Verified {len(rows)} command observations, {len(cases)} workloads, {len(groups)} comparisons")


if __name__ == "__main__":
    main()
