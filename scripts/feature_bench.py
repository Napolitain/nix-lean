#!/usr/bin/env python3
"""Measure public pure Nix feature, switch and Hello workloads on a single Linux CPU."""
import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import signal
import sys
import tempfile
import time

import benchmark as b
from bench_cases import Case
import feature_cases as features
from field_measure import workloads as field_cases, source_meta
from hardware import topology
from linux_counters import EVENTS, busy, build_meta, cpu_times, parse_perf, settings

SEED = 931762
PHASES = ("wall", "rss", "core", "cache")
VM_SWITCHES = {"--no-prune", "--no-fold", "--no-opt"}
META_CASES = ("lib-modules", "nixos-ids", "hello-x86_64-linux", "hello-aarch64-darwin")
# Read back from Nix's isolated store by Tests/Graph.py on the pinned input.
ROOTS = {
    "x86_64-linux": "224sbami7hh556i3wf4rli2y8jk7ws29",
    "aarch64-linux": "ag2db9fk12s5920v791m5dk8bkh2f4p8",
    "aarch64-darwin": "y6g87dbx0w3k1jjkljfrvj63vmlvh73z",
}
DRVS = tuple("drv-" + system for system in ROOTS)
HARNESSES = ("feature_bench.py", "feature_cases.py", "field_measure.py", "bench_cases.py",
             "linux_counters.py", "hardware.py", "benchmark.py", "nix_oracle.py")


def examples(suite, scale):
    if suite in ("micro", "switches"):
        cases, info = features.workloads(scale), features.metadata(scale)
        if suite == "switches":
            cases = {k: v for k, v in cases.items() if info[k]["compare"]}
    elif suite == "metadata":
        fields = field_cases()
        cases = {k: fields[k] for k in META_CASES}
        info = {k: {"feature": "library import", "readOnly": False} for k in cases}
    elif suite == "hello":
        cases = {}
        for system, key in ROOTS.items():
            name = "drv-" + system
            expr = '(import ./. { system = "' + system + '"; config = {}; overlays = []; }).hello.drvPath'
            cases[name] = Case(name, expr, f"/nix/store/{key}-hello-2.12.3.drv", 1, lib=True)
        info = {k: {"feature": "derivation path", "readOnly": True} for k in cases}
    else:
        raise ValueError(f"unknown suite {suite}")
    return cases, {k: info[k] for k in cases}


def manifest(cases, info):
    sources = source_meta(cases)
    return {k: dict(sources[k], **info[k], vm=v.vm, repeat=v.repeat) for k, v in cases.items()}


def variants(suite, case, entry, previous, lix):
    if suite == "switches":
        flags = entry["compare"]
        assert len(set(flag in VM_SWITCHES for flag in flags)) == 1
        mode = "vm" if flags[0] in VM_SWITCHES else "current"
        return [mode, *[flag[2:] for flag in flags]]
    return ((["previous"] if previous else []) + ["current", "nix"]
            + (["lix"] if lix else []) + (["vm"] if case.vm else []))


def schedule(suite, cases, info, previous=True, lix=True):
    return [(phase, case.name, variant)
            for phase in PHASES for case in cases.values()
            for variant in variants(suite, case, info[case.name], previous, lix)]


def invocation(suite, case, entry, variant, bins, diagnose=False):
    flags = ["--" + variant] if variant.startswith("no-") else []
    vm = variant == "vm" or bool(VM_SWITCHES.intersection(flags))
    engine = variant if variant in ("nix", "lix") else ("vm" if vm else "interpreter")
    exe = bins[variant if variant in bins else "current"]
    runs = 1
    if suite == "switches":
        # Identical repeat counts for the control and each disabled-pass variant.
        runs = 20000 if case.name == "literal" else (1000 if vm else min(5, case.repeat))
    cmd = b.command(engine, exe, case, "process", runs)
    if entry["readOnly"]:
        flags.append("--read-only")
    if engine in ("vm", "interpreter"):
        if runs > 1:
            flags += ["--repeat", str(runs)]
        if suite == "hello":
            flags += ["--nixpkgs-compat", "--max-cells", "5000000", "--fuel", "9000000",
                      "--max-depth", "2048"]
        if diagnose:
            flags.append("--stats")
    cmd[-2:-2] = flags
    return cmd, engine, runs


def observe(job, suite, cases, info, bins, tools, root, env, tmp):
    phase, name, variant = job
    case = cases[name]
    cmd, engine, runs = invocation(suite, case, info[name], variant, bins)
    path = tmp / "measurement"
    path.unlink(missing_ok=True)
    if phase in EVENTS:
        group = "{" + ",".join(k + ":u" for k in EVENTS[phase]) + "}"
        cmd = [tools["perf"], "stat", "--no-big-num", "-x,", "-e", group, "-o", str(path), "--", *cmd]
    elif phase == "rss":
        # A tiny dedicated parent avoids measuring the Python driver's resident pages.
        cmd = [tools["time"], "-f", "%M", "-o", str(path), "--", *cmd]
    elif phase != "wall":
        raise ValueError("unrecognized measurement")
    result, timing = b.measure(cmd, root if case.lib else tmp, env, 180)
    b.check(result, "process", engine, case, runs)
    if phase == "wall":
        sample = {k: timing[k] for k in ("wallNs", "userUs", "systemUs")}
    elif phase == "rss":
        sample = {"rssBytes": 1024 * int(path.read_text().strip())}
        if sample["rssBytes"] <= 0:
            raise ValueError("empty RSS")
    else:
        sample = parse_perf(path.read_text(), phase)
    return dict(phase=phase, case=name, engine=variant, runs=runs, **sample)


def diagnostics(suite, cases, info, bins, root, env, tmp, order):
    """Check actual pass selection, count demand and record separate internal stage readings."""
    stats = {}
    for phase, name, variant in order:
        if phase != "wall" or variant in ("nix", "lix"):
            continue
        case = cases[name]
        cmd, engine, runs = invocation(suite, case, info[name], variant, bins, True)
        result, _ = b.measure(cmd, root if case.lib else tmp, env, 180)
        b.check(result, "process", engine, case, runs)
        observation = json.loads(result.err, object_pairs_hook=b.unique_keys)
        if observation.get("runs") != runs or observation.get("engine") != engine:
            raise ValueError("engine or iteration count mismatch")
        if engine == "vm":
            expected = {"fold": variant not in ("no-fold", "no-opt"),
                        "prune": variant not in ("no-prune", "no-opt")}
        else:
            expected = {key: variant != label for key, label in [
                ("globalsCache", "no-globals-cache"), ("fastIntersect", "no-fast-intersect"),
                ("linearFields", "no-linear-fields"), ("compactFields", "no-compact-fields"),
                ("sharedOps", "no-shared-ops")]}
        if any(observation.get(k) is not v for k, v in expected.items()):
            raise ValueError(f"unexpected switch selection {name} {variant}")
        stats.setdefault(name, {})[variant] = observation
    return stats


def file_hash(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def release(tree):
    observed = build_meta(tree)
    paths = [tree / k for k in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                               "Main.lean", "NixLean.lean", "flake.lock", "builtins.json")]
    paths += sorted((tree / "NixLean").rglob("*.lean"))
    paths += sorted(p for p in (tree / "vendor").rglob("*") if p.is_file())
    content = b"".join(p.relative_to(tree).as_posix().encode() + b"\0" + p.read_bytes() + b"\0"
                       for p in paths)
    return dict(observed, releaseSha256=b.digest(content),
                size=(tree / ".lake/build/bin/nixlean").stat().st_size)


def pinned(cpu):
    return os.sched_getaffinity(0) == {cpu}


def measure(args, tmp):
    allowed = sorted(os.sched_getaffinity(0))
    if args.cpu not in allowed:
        raise ValueError("requested CPU outside allowed set")
    start = cpu_times()
    time.sleep(2)
    activity = busy(start, cpu_times())
    os.sched_setaffinity(0, {args.cpu})
    if not pinned(args.cpu):
        raise ValueError("cannot pin requested CPU")
    trees = {"current": args.current.resolve()}
    if args.previous:
        trees["previous"] = args.previous.resolve()
    bins = {name: b.executable(path / ".lake/build/bin/nixlean") for name, path in trees.items()}
    bins["nix"] = b.executable(args.nix)
    if not args.no_lix:
        bins["lix"] = b.executable(args.lix)
    tools = {"perf": b.executable(args.perf), "time": b.executable(args.time)}
    cases, info = examples(args.suite, args.scale)
    if args.case:
        if not set(args.case) <= set(cases):
            raise ValueError("unknown workload")
        cases = {k: v for k, v in cases.items() if k in args.case}
    cases_info = manifest(cases, info)
    order = schedule(args.suite, cases, info, "previous" in bins, "lix" in bins)
    root, env = args.nixpkgs.resolve(), b.environment(tmp)
    meta = dict(dateUTC=datetime.now(timezone.utc).isoformat(), toolchain=b.toolchain(),
                machine=b.machine(), topology=topology(), trials=args.trials, orderSeed=SEED,
                cpu=args.cpu, allowed=allowed, settings=settings(args.cpu), busyBefore=activity,
                perf=b.command_line(tools["perf"], "version"), timer=b.command_line(tools["time"], "--version"),
                versions={}, events=EVENTS, builds={k: release(t) for k, t in trees.items()},
                cases=cases_info, suite=args.suite, scale=args.scale, toolHashes={k: file_hash(v) for k,v in tools.items()},
                nixpkgs=b.check_lib(bins["nix"], root, env), binaries={k: file_hash(v) for k,v in bins.items()},
                harness={k: file_hash(b.ROOT / "scripts" / k) for k in HARNESSES})
    if "GNU" not in meta["timer"]:
        raise ValueError("an external GNU time executable is required")
    for key, path in bins.items():
        name = "nixlean" if key in trees else key
        result, _ = b.measure([path, "--version"], tmp, env, 10)
        b.check(result, "launch", name, None, 1)
        meta["versions"][key] = result.out.splitlines()[0]
    meta["diagnostics"] = diagnostics(args.suite, cases, info, bins, root, env, tmp, order)
    rng, rows = random.Random(SEED), []
    before = cpu_times()
    meta["loadStart"] = os.getloadavg()
    print(f"CPU {args.cpu} {len(cases)} cases, {len(order)} observations per round", flush=True)
    for trial in range(1 + args.trials):
        rng.shuffle(order)
        for job in order:
            try:
                sample = observe(job, args.suite, cases, info, bins, tools, root, env, tmp)
                if trial:
                    rows.append(dict(trial=trial, **sample))
            except Exception as err:
                raise RuntimeError(f"round {trial} {job}: {err}") from err
        if not pinned(args.cpu) or meta["settings"] != settings(args.cpu):
            raise ValueError("CPU settings or affinity changed")
        print(f"verified {trial}/{args.trials}", flush=True)
    meta["loadEnd"] = os.getloadavg()
    meta["busyDuring"] = busy(before, cpu_times())
    if meta["binaries"] != {k: file_hash(v) for k, v in bins.items()}:
        raise ValueError("executables changed")
    payload = json.dumps({"metadata": meta, "rows": rows}, sort_keys=True, separators=(",", ":"))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(gzip.compress((payload + "\n").encode(), mtime=0))
    print(f"saved {len(rows)} samples", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new .json.gz output")
    parser.add_argument("--suite", choices=["micro", "switches", "metadata", "hello"], required=True)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--current", type=Path, required=True)
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--lix", default=os.environ.get("LIX"))
    parser.add_argument("--no-lix", action="store_true")
    parser.add_argument("--perf", default="perf")
    parser.add_argument("--time", default="time", help="path to GNU time")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--trials", type=int, default=7)
    parser.add_argument("--scale", type=int, choices=[1, 2], default=1)
    parser.add_argument("--case", action="append", help="optional subset for initial checks")
    args = parser.parse_args()
    if sys.platform != "linux" or os.geteuid() == 0:
        parser.error("use an ordinary Linux account")
    if not args.nixpkgs or not (args.lix or args.no_lix) or args.trials < 1:
        parser.error("use the pinned development shell and at least one measured round")
    if args.suite == "switches" and args.previous:
        parser.error("switches compares variants of a single executable")
    if args.suite in ("metadata", "hello") and args.scale != 1:
        parser.error("real workloads have a single scale")
    if args.out.exists():
        parser.error("refusing to overwrite an existing report")
    signal.signal(signal.SIGALRM, b.on_timeout)
    with tempfile.TemporaryDirectory() as tmp:
        measure(args, Path(tmp).resolve())


if __name__ == "__main__":
    main()
