#!/usr/bin/env python3
"""Check an affinity-pinned Linux run, replay its schedule and summarize separate PMU groups."""
import argparse
from collections import defaultdict, Counter
import csv
import io
import json
from pathlib import Path
import random
import re
from statistics import median, quantiles
import subprocess
import tarfile

import benchmark as b
from field_measure import COMMITS, source_meta, workloads
from linux_counters import BENCH, ENGINES, EVENTS, SEED, jobs
from linux_profile import PERIOD, RULES

ROOT = b.ROOT
DEFAULT = ROOT / "Benchmarks/results/linux"
HARNESS = "780c2b3c0c8cfaef7990e6393d2b25509abb0020"
PROFILED = ("literal", "closures-10000", "nixos-ids", "hello-x86_64-linux", "hello-aarch64-darwin")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)


def archive_digest(commit):
    # Reconstruct the exact input order of linux_counters.build_meta.
    tar = subprocess.check_output(["git", "archive", commit, "--", "lakefile.toml", "lean-toolchain",
                                   "Main.lean", "flake.lock", "NixLean"], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(tar), mode="r:") as archive:
        files = {f.name: archive.extractfile(f).read() for f in archive if f.isfile()}
    names = ["lakefile.toml", "lean-toolchain", "Main.lean", "flake.lock"]
    names += sorted((k for k in files if k.startswith("NixLean/") and k.endswith(".lean")), key=Path)
    return b.digest(b"".join(k.encode() + b"\0" + files[k] + b"\0" for k in names))


def check_revisions(meta, commits):
    for name, commit in commits.items():
        require(meta["builds"][name]["sources"] == archive_digest(commit), f"different source {name}")
    for path, digest in meta["harness"].items():
        if path == "linux_counters.py":
            data = (ROOT / "scripts/linux_counters.py").read_bytes()
        else:
            data = subprocess.check_output(["git", "show", f"{HARNESS}:scripts/{path}"], cwd=ROOT)
        require(b.digest(data) == digest, f"changed runner file {path}")


def environment(meta, engines):
    lock = json.loads((ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    require(all(meta["nixpkgs"][k] == lock[k] for k in ("rev", "narHash")), "different nixpkgs")
    require(meta["machine"]["os"] == "Linux" and meta["topology"]["source"] == "sysfs",
            "expected Linux with recorded topology")
    cpu = meta["cpu"]
    require(type(cpu) is int and cpu in meta["allowed"] and cpu >= 0, "invalid CPU")
    require(meta["perf"].startswith("perf version ") and meta["settings"], "missing perf settings")
    for key in ("busyBefore", "busyDuring"):
        require(str(cpu) in meta[key] and all(0 <= n <= 1 for n in meta[key].values()), "bad CPU load")
    require(meta["events"] == {k: list(v) for k, v in EVENTS.items()}, "different event groups")
    require(type(meta["trials"]) is int and meta["trials"] >= 3, "need repeated trials")
    for name in engines:
        require(sha(meta["binaries"][name]), "invalid binary identity")
        require(meta["versions"][name] == b.VERSIONS[name if name in ("nix", "lix") else "nixlean"],
                f"wrong version of {name}")
    for build in meta["builds"].values():
        require(sha(build["sources"]) and "-O3" in build["flags"] and "-DNDEBUG" in build["flags"],
                "missing release configuration")
    require(len({(v["cc"], tuple(v["flags"])) for v in meta["builds"].values()}) == 1,
            "different compilers or compiler flags")


def verify_sample(row):
    phase = row["phase"]
    if phase == "wall":
        for key in ("wallNs", "rssBytes", "userUs", "systemUs"):
            require(type(row[key]) is int and row[key] >= 0, f"invalid {key}")
        require(row["rssBytes"] and row["wallNs"] and row["userUs"] + row["systemUs"], "empty trial")
        return
    require(phase in EVENTS, "unknown event group")
    for field in ("counts", "runningPercent", "runtimeNs"):
        require(set(row[field]) == set(EVENTS[phase]), "missing or extra PMU counter")
    for event in EVENTS[phase]:
        count, enabled = row["counts"][event], row["runtimeNs"][event]
        pct = row["runningPercent"][event]
        require(type(count) is int and count >= 0, "invalid count")
        require(type(enabled) is int and enabled > 0, "missing event duration")
        require(type(pct) in (float, int) and 99.5 <= pct <= 100, "multiplexed counter")
        if event in ("cycles", "instructions", "branches", "L1-dcache-loads"):
            require(count, "empty group")
    # These are grouped events with one scheduling interval. A group can
    # pass a minimum duty threshold despite inconsistent individual fields.
    require(len(set(row["runtimeNs"].values())) == 1, "inconsistent group duration")
    require(len(set(row["runningPercent"].values())) == 1, "inconsistent group multiplexing")
    if phase == "core":
        require(row["counts"]["branch-misses"] <= row["counts"]["branches"],
                "inconsistent branch counts")


def validate(data):
    meta, rows = data["metadata"], data["rows"]
    environment(meta, ENGINES)
    require(meta["orderSeed"] == SEED, "different random seed")
    require(meta["cases"] == source_meta({k: workloads()[k] for k in BENCH}), "changed input or output")
    require(set(meta["builds"]) == set(COMMITS), "wrong builds")
    require(set(meta["harness"]) == {"linux_counters.py", "field_measure.py", "hardware.py",
                                    "benchmark.py", "bench_cases.py", "nix_oracle.py"} and
            all(sha(x) for x in meta["harness"].values()), "missing harness identity")
    order, rng = jobs(), random.Random(SEED)
    require(len(rows) == len(order) * meta["trials"], "incomplete sample grid")
    rng.shuffle(order)  # discarded validation round
    remaining = iter(rows)
    for trial in range(1, meta["trials"] + 1):
        rng.shuffle(order)
        for job in order:
            row = next(remaining)
            require(row["trial"] == trial and (row["phase"], row["case"], row["engine"]) == job,
                    "trial out of order or duplicated")
            verify_sample(row)


def validate_profile(meta, profile):
    for field in ("cpu", "nixpkgs", "perf"):
        require(meta[field] == profile[field], f"profile mismatch {field}")
    require(profile["binary"] == meta["binaries"]["current"], "profile of different executable")
    require(profile["period"] == PERIOD and profile["rounds"] >= 3, "wrong sample period or rounds")
    require(set(profile["rows"]) == set(PROFILED), "missing profile case")
    allowed = {"other", *[name for name, _ in RULES]}
    for rows in profile["rows"].values():
        require(len(rows) == profile["rounds"], "missing profile run")
        for r in rows:
            require(set(r["counts"]) <= allowed and all(type(n) is int and n >= 0
                    for n in r["counts"].values()), "invalid profile count")
            require(r["lost"] == 0 and sum(r["counts"].values()) == r["total"] and r["total"] >= 100,
                    "lost or inconsistent samples")


def distribution(values):
    q = quantiles(values, n=100, method="inclusive")
    return {"median": median(values), "q25": q[24], "q75": q[74], "p95": q[94]}


def summarize(rows, *, include_rss=False):
    groups = defaultdict(lambda: defaultdict(list))
    for row in rows:
        acc = groups[row["case"], row["engine"]]
        if row["phase"] == "wall":
            acc["wallMs"].append(row["wallNs"] / 1e6)
            acc["cpuMs"].append((row["userUs"] + row["systemUs"]) / 1000)
            if include_rss:
                acc["rssMiB"].append(row["rssBytes"] / 2**20)
        else:
            c = row["counts"]
            for name, value in c.items():
                acc[name].append(value)
            if row["phase"] == "core":
                acc["ipc"].append(c["instructions"] / c["cycles"])
                acc["branchMissPct"].append(100 * c["branch-misses"] / c["branches"])
    output = {}
    for pair, series in groups.items():
        row = {k: distribution(v) for k, v in sorted(series.items())}
        # Separate processes are used for cache and core. Do not construct fake pairs.
        for level in ("L1-dcache", "LLC"):
            row[level + "MPKI"] = 1000 * median(series[level + "-load-misses"]) / median(series["instructions"])
        output[pair] = row
    return output


def csv_text(groups):
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["case", "engine", "measure", "median", "q25", "q75", "p95", "ratioOfMedians"])
    for (name, engine), row in sorted(groups.items()):
        for metric, dist in row.items():
            if isinstance(dist, dict):
                writer.writerow([name, engine, metric, *[f"{v:.6f}" for v in dist.values()], ""])
            else:
                writer.writerow([name, engine, metric, "", "", "", "", f"{dist:.6f}"])
    return stream.getvalue()


def table(groups, profile):
    lines = ["# Linux counter tables", "",
             "Times are medians from fresh, uninstrumented processes. Times include "
             "command startup. The two PMU groups use separate processes. Counts are user-mode only. "
             "MPKI divides median cache misses by median instructions in thousands. "
             "The [full distributions](linux.summary.csv) include the 25th, 75th and 95th percentiles. "
             "Raw wait4 RSS is excluded because the original run had a launcher memory floor.", "",
             "| Workload | Engine | Wall ms | CPU ms | M cycles | M instructions | IPC | Branch miss % | L1D MPKI | LLC MPKI |",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for case in BENCH:
        for engine in ENGINES:
            r = groups[case, engine]
            vals = [r[k]["median"] / (1e6 if k in ("cycles", "instructions") else 1)
                    for k in ("wallMs", "cpuMs", "cycles", "instructions", "ipc", "branchMissPct")]
            vals.extend([r["L1-dcacheMPKI"], r["LLCMPKI"]])
            lines.append(f"| {case} | {engine} | " + " | ".join(f"{v:.2f}" for v in vals) + " |")
    lines += ["", "## Exclusive cycle samples", "", "Shares of all samples across the three profiles of "
              "the current build, in percent. Each symbol is classified once. Inlining and stripped symbols "
              "can change the category. A sample inside the allocator gives no information about its caller.", ""]
    lines += ["| Category | " + " | ".join(PROFILED) + " |", "|---|" + "---:|" * len(PROFILED)]
    counts = []
    for case in PROFILED:
        merged = Counter()
        for row in profile["rows"][case]:
            merged.update(row["counts"])
        counts.append(merged)
    for label in [k for k, _ in RULES] + ["other"]:
        lines.append(f"| {label} | " + " | ".join(f"{100 * c[label]/sum(c.values()):.2f}" for c in counts) + " |")
    lines.append("| Samples | " + " | ".join(str(sum(c.values())) for c in counts) + " |")
    return "\n".join(lines) + "\n"


def load(path):
    return json.loads(path.read_text(), object_pairs_hook=b.unique_keys)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", default=DEFAULT, type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-revisions", action="store_true", help="requires historical Git objects")
    a = parser.parse_args()
    data = load(a.prefix.with_suffix(".json"))
    profile = load(a.prefix.with_name(a.prefix.name + "-profile.json"))
    validate(data)
    validate_profile(data["metadata"], profile)
    if a.check_revisions:
        check_revisions(data["metadata"], COMMITS)
    groups = summarize(data["rows"])
    for suffix, content in [(".summary.csv", csv_text(groups)), (".md", table(groups, profile))]:
        path = a.prefix.with_suffix(suffix)
        if a.check:
            require(path.read_text() == content, f"stale {path}")
        else:
            path.write_text(content)
    print(f"Verified {len(data['rows'])} process samples and {len(PROFILED) * profile['rounds']} profiles")


if __name__ == "__main__":
    main()
