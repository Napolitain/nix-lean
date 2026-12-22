#!/usr/bin/env python3
"""Compare native releases or pass controls, with a fixed CPU and independent measurement phases."""
import argparse
from datetime import datetime, timezone
import gzip
import json
import os
from pathlib import Path
import random
import signal
import sys
import tempfile
import time

import benchmark as b
import feature_bench as fb
from hardware import topology
from linux_counters import EVENTS, busy, cpu_times, parse_perf, settings
import stage_cases as s

SEED = 502731
COLLECTOR = (*fb.HARNESSES, "stage_cases.py", "stage_bench.py", "extra_cases.py")


def schedule(manifest):
    return [(phase, name, mode) for phase in fb.PHASES
            for name, row in manifest.items() for mode in row["modes"]]


def native_keys(manifest):
    return sorted({v["program"] for entry in manifest.values() for v in entry["modes"].values()}
                  - {"nix", "lix"})


def corpus_tools(manifest):
    return {entry["program"] + "/" + name
            for name in manifest if name in s.PARSER for entry in manifest[name]["modes"].values()}


def run_phase(phase, cmd, cwd, tools, env, tmp):
    record = tmp / "measurement"
    record.unlink(missing_ok=True)
    if phase in EVENTS:
        group = "{" + ",".join(k + ":u" for k in EVENTS[phase]) + "}"
        cmd = [tools["perf"], "stat", "--no-big-num", "-x,", "-e", group, "-o", str(record), "--", *cmd]
    elif phase == "rss":
        cmd = [tools["time"], "-f", "%M", "-o", str(record), "--", *cmd]
    elif phase != "wall":
        raise ValueError(f"unknown phase {phase}")
    result, usage = b.measure(cmd, cwd, env, 240)
    if phase == "wall":
        sample = {k: usage[k] for k in ("wallNs", "userUs", "systemUs")}
    elif phase == "rss":
        sample = dict(rssBytes=1024 * int(record.read_text().strip()))
        if sample["rssBytes"] <= 0:
            raise ValueError("invalid maximum resident size")
    else:
        sample = parse_perf(record.read_text(), phase)
        if any(len(set(sample[k].values())) != 1 for k in ("runtimeNs", "runningPercent")):
            raise ValueError("unsynchronized event group")
    return result, sample


def diagnostics(cases, manifest, bins, tools, root, env, tmp):
    rows = {}
    for name in cases:
        demand = None
        rows[name] = {}
        for mode in manifest[name]["modes"]:
            if mode in ("nix", "lix"):
                continue
            cmd, engine = s.invoke(name, mode, cases, manifest, bins, tools, root, True)
            result, _ = b.measure(cmd, root if cases[name].lib else tmp, env, 240)
            s.check_output(result, name, engine, cases, manifest)
            stats = json.loads(result.err, object_pairs_hook=b.unique_keys)
            observed = s.check_stats(name, mode, manifest[name], stats)
            if observed is not None:
                if demand is not None and observed != demand:
                    raise ValueError(f"changed demand {name} {mode}")
                demand = observed
            rows[name][mode] = stats
    return rows


def hashes(files):
    return {key: fb.file_hash(path) for key, path in files.items()}


def measure(args, tmp):
    cases, manifest = s.plan(args.suite, args.scale)
    trees = {k: (args.builds / k).resolve() for k in native_keys(manifest)}
    bins = {k: b.executable(path / ".lake/build/bin/nixlean") for k, path in trees.items()}
    bins["nix"] = b.executable("nix")
    if args.suite == "language":
        bins["lix"] = b.executable(os.environ["LIX"])
    aux = {k: b.executable(trees[k.split("/")[0]] / ".lake/build/bin" / k.split("/")[1])
           for k in corpus_tools(manifest)}
    fixtures = {k: trees[k.split("/")[0]] / s.PARSER[k.split("/")[1]] for k in aux}
    tools = dict(aux, perf=b.executable(args.perf), time=b.executable(args.time))
    root, env = args.nixpkgs.resolve(), b.environment(tmp)
    allowed = sorted(os.sched_getaffinity(0))
    if args.cpu not in allowed:
        raise ValueError("CPU outside allowed set")
    before = cpu_times()
    time.sleep(2)
    activity = busy(before, cpu_times())
    os.sched_setaffinity(0, {args.cpu})
    if not fb.pinned(args.cpu):
        raise ValueError("affinity failed")
    meta = dict(dateUTC=datetime.now(timezone.utc).isoformat(), toolchain=b.toolchain(),
                machine=b.machine(), topology=topology(), trials=args.trials, orderSeed=SEED,
                cpu=args.cpu, allowed=allowed, settings=settings(args.cpu), busyBefore=activity,
                perf=b.command_line(tools["perf"], "version"), timer=b.command_line(tools["time"], "--version"),
                versions={}, events=EVENTS, builds={k: fb.release(v) for k, v in trees.items()},
                cases=manifest, suite=args.suite, scale=args.scale, toolHashes=hashes(tools),
                nixpkgs=b.check_lib(bins["nix"], root, env), binaries=hashes(bins),
                harness=hashes({k: b.ROOT / "scripts" / k for k in COLLECTOR}))
    meta["driverSources"] = hashes(fixtures)
    if "GNU" not in meta["timer"]:
        raise ValueError("specify GNU time")
    for key, path in bins.items():
        result, _ = b.measure([path, "--version"], tmp, env, 15)
        b.check(result, "launch", "nixlean" if key in trees else key, None, 1)
        meta["versions"][key] = result.out.splitlines()[0]
    meta["diagnostics"] = diagnostics(cases, manifest, bins, tools, root, env, tmp)
    order = schedule(manifest)
    rng, rows = random.Random(SEED), []
    before = cpu_times()
    meta["loadStart"] = os.getloadavg()
    print(f"CPU {args.cpu}, {len(manifest)} workloads, {len(order)} observations per round", flush=True)
    for trial in range(1 + args.trials):
        rng.shuffle(order)
        for phase, name, mode in order:
            try:
                cmd, engine = s.invoke(name, mode, cases, manifest, bins, tools, root)
                cwd = root if name not in cases or cases[name].lib else tmp
                result, fields = run_phase(phase, cmd, cwd, tools, env, tmp)
                s.check_output(result, name, engine, cases, manifest)
                if trial:
                    rows.append(dict(trial=trial, phase=phase, case=name, engine=mode, **fields))
            except Exception as error:
                raise RuntimeError(f"round {trial}, {phase} {name} {mode}: {error}") from error
        if not fb.pinned(args.cpu) or meta["settings"] != settings(args.cpu):
            raise ValueError("frequency policy or CPU affinity changed")
        print(f"verified {trial}/{args.trials}", flush=True)
    meta["loadEnd"] = os.getloadavg()
    meta["busyDuring"] = busy(before, cpu_times())
    if meta["binaries"] != hashes(bins) or meta["toolHashes"] != hashes(tools):
        raise ValueError("changed executables")
    result = json.dumps(dict(metadata=meta, rows=rows), sort_keys=True, separators=(",", ":"))
    with args.out.open("xb") as file:
        file.write(gzip.compress((result + "\n").encode(), mtime=0))
    print("verified", len(rows), "observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=s.SUITES, required=True)
    parser.add_argument("--scale", type=int, choices=(1, 2), default=1)
    parser.add_argument("--builds", type=Path, required=True)
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--perf", default="perf")
    parser.add_argument("--time", default="time")
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if sys.platform != "linux" or os.geteuid() == 0:
        parser.error("use an ordinary Linux account with user-mode PMU access")
    if not args.nixpkgs or args.trials < 3 or args.out.exists():
        parser.error("use the pinned development shell, at least three trials and an unused output path")
    signal.signal(signal.SIGALRM, b.on_timeout)
    with tempfile.TemporaryDirectory() as work:
        measure(args, Path(work).resolve())


if __name__ == "__main__":
    main()
