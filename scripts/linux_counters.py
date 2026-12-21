#!/usr/bin/env python3
"""Measure per-command Linux PMU counters and wall time in separate, randomized runs."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import shlex
import signal
import sys
import tempfile
import time

import benchmark as b
from field_measure import COMMITS, REAL, source_meta, workloads
from hardware import topology

EVENTS = {"core": ("cycles", "instructions", "branches", "branch-misses"),
          "cache": ("L1-dcache-loads", "L1-dcache-load-misses", "LLC-loads", "LLC-load-misses")}
ENGINES = (*COMMITS, "nix", "lix")
BENCH = ("literal", "closures-10000", "mapped", "zipped", "lib-modules", *REAL)
SEED = 32459


def cpu_times():
    records = {}
    for line in Path("/proc/stat").read_text().splitlines():
        name, *data = line.split()
        if name.startswith("cpu") and name[3:].isdecimal():
            user, nice, system, idle, wait, irq, softirq, steal = map(int, data[:8])
            running = user + nice + system + irq + softirq + steal
            records[int(name[3:])] = (running, running + idle + wait)
    return records


def busy(first, last):
    return {i: round((last[i][0] - first[i][0]) / (last[i][1] - first[i][1]), 5)
            for i in first.keys() & last.keys() if last[i][1] > first[i][1]}


def settings(core):
    freq = Path(f"/sys/devices/system/cpu/cpu{core}/cpufreq")
    paths = {k: freq / k for k in ("scaling_governor", "scaling_driver", "scaling_min_freq",
                                    "scaling_max_freq")}
    paths["noTurbo"] = Path("/sys/devices/system/cpu/intel_pstate/no_turbo")
    paths["perfEventParanoid"] = Path("/proc/sys/kernel/perf_event_paranoid")
    return {k: p.read_text().strip() for k, p in paths.items() if p.is_file()}


def build_meta(tree):
    trace = json.loads((tree / ".lake/build/ir/Main.c.o.export.trace").read_text())
    cmd = shlex.split(trace["log"][0]["message"])
    flags = [x for x in cmd if x.startswith(("-f", "-m", "-O", "-D", "-W")) and "/" not in x]
    if "-O3" not in flags or "-DNDEBUG" not in flags:
        raise ValueError("use an optimized release build")
    names = [tree / k for k in ("lakefile.toml", "lean-toolchain", "Main.lean", "flake.lock")]
    names += sorted((tree / "NixLean").rglob("*.lean")) + sorted((tree / "vendor").rglob("*.lean"))
    content = b"".join(str(p.relative_to(tree)).encode() + b"\0" + p.read_bytes() + b"\0" for p in names)
    return {"cc": b.command_line(cmd[1], "--version"), "flags": flags, "sources": b.digest(content)}


def parse_perf(data, phase):
    events = EVENTS[phase]
    counts, enabled, pct = {}, {}, {}
    for fields in csv.reader(data.splitlines()):
        if not fields or fields[0].startswith("#"):
            continue
        if len(fields) < 5 or not fields[2].endswith(":u"):
            raise ValueError("expected per-process user-mode samples")
        name = fields[2][:-2]
        if name in counts or name not in events or not fields[0].isdecimal():
            raise ValueError(f"unavailable or duplicate event {fields[:3]}")
        counts[name] = int(fields[0])
        enabled[name] = int(fields[3])
        pct[name] = float(fields[4])
        if not (99.5 <= pct[name] <= 100 and enabled[name] > 0):
            raise ValueError(f"counter multiplexing or empty event {name} {pct[name]}")
    if set(counts) != set(events):
        raise ValueError("missing perf event")
    return {"counts": counts, "runtimeNs": enabled, "runningPercent": pct}


def jobs():
    return [(kind, name, engine) for kind in ("wall", *EVENTS) for name in BENCH for engine in ENGINES]


def observe(job, cases, bins, perf, root, env, tmp):
    phase, name, engine = job
    case = cases[name]
    program = "interpreter" if engine in COMMITS else engine
    cmd = b.command(program, bins[engine], case, "process", 1)
    report = tmp / "counts"
    if phase in EVENTS:
        report.unlink(missing_ok=True)
        group = "{" + ",".join(k + ":u" for k in EVENTS[phase]) + "}"
        cmd = [perf, "stat", "--no-big-num", "-x,", "-e", group, "-o", str(report), "--", *cmd]
    result, timing = b.measure(cmd, root if case.lib else tmp, env, 120)
    b.check(result, "process", program, case, 1)
    sample = timing if phase == "wall" else parse_perf(report.read_text(), phase)
    return {"phase": phase, "case": name, "engine": engine, **sample}


def measure(args, tmp):
    if sys.platform != "linux" or os.geteuid() == 0:
        raise ValueError("run as a normal user on Linux with access to user-space perf events")
    allowed = sorted(os.sched_getaffinity(0))
    first = cpu_times()
    time.sleep(2)
    activity = busy(first, cpu_times())
    core = args.cpu if args.cpu is not None else min(allowed, key=lambda x: (activity[x], x))
    if core not in allowed:
        raise ValueError("requested CPU outside allowed set")
    os.sched_setaffinity(0, {core})
    if os.sched_getaffinity(0) != {core}:
        raise ValueError("affinity did not take effect")
    trees = {k: getattr(args, k).resolve() for k in COMMITS}
    bins = {k: b.executable(t / ".lake/build/bin/nixlean") for k, t in trees.items()}
    bins.update(nix=b.executable(args.nix), lix=b.executable(args.lix))
    perf = b.executable(args.perf)
    root, env = args.nixpkgs.resolve(), b.environment(tmp)
    cases = {k: c for k, c in workloads().items() if k in BENCH}
    meta = dict(dateUTC=datetime.now(timezone.utc).isoformat(), toolchain=b.toolchain(),
                machine=b.machine(), topology=topology(), trials=args.trials, orderSeed=SEED,
                cpu=core, allowed=allowed, settings=settings(core), busyBefore=activity,
                perf=b.command_line(perf, "version"), versions={}, events=EVENTS,
                builds={k: build_meta(v) for k, v in trees.items()}, cases=source_meta(cases),
                nixpkgs=b.check_lib(bins["nix"], root, env), binaries=b.hashes(bins),
                harness=b.hashes({p: b.ROOT / "scripts" / p for p in ("linux_counters.py",
                    "field_measure.py", "hardware.py", "benchmark.py", "bench_cases.py", "nix_oracle.py")}))
    for key, path in bins.items():
        name = "nixlean" if key in COMMITS else key
        result, _ = b.measure([path, "--version"], tmp, env, 10)
        b.check(result, "launch", name, None, 1)
        meta["versions"][key] = result.out.splitlines()[0]
    rng = random.Random(SEED)
    todo, rows = jobs(), []
    start = cpu_times()
    meta["loadStart"] = os.getloadavg()
    print(f"pinned to CPU {core}", flush=True)
    for trial in range(1 + args.trials):
        rng.shuffle(todo)
        for job in todo:
            try:
                sample = observe(job, cases, bins, perf, root, env, tmp)
                if trial:
                    rows.append(dict(trial=trial, **sample))
            except Exception as err:
                raise RuntimeError(f"round {trial} {job}: {err}") from err
        print(f"verified {trial}/{args.trials}", flush=True)
    meta["loadEnd"] = os.getloadavg()
    meta["busyDuring"] = busy(start, cpu_times())
    if meta["binaries"] != b.hashes(bins) or settings(core) != meta["settings"]:
        raise ValueError("executable or CPU settings changed")
    if os.sched_getaffinity(0) != {core}:
        raise ValueError("affinity changed")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"metadata": meta, "rows": rows}, sort_keys=True,
                                   separators=(",", ":")) + "\n")
    print(f"verified {len(rows)} samples", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=b.ROOT / ".work/benchmarks/linux.json")
    parser.add_argument("--previous", type=Path, required=True)
    parser.add_argument("--current", type=Path, required=True)
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--lix", default=os.environ.get("LIX"))
    parser.add_argument("--perf", default="perf")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--trials", type=int, default=9)
    args = parser.parse_args()
    if not args.nixpkgs or not args.lix or args.trials < 1:
        parser.error("use the pinned development shell and at least one measured round")
    signal.signal(signal.SIGALRM, b.on_timeout)
    with tempfile.TemporaryDirectory() as tmp:
        measure(args, Path(tmp).resolve())


if __name__ == "__main__":
    main()
