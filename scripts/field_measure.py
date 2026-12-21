#!/usr/bin/env python3
"""Compare two immutable revisions of NixLean and isolate three interpreter changes."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import shlex
import signal
import subprocess
import sys
import tempfile

import benchmark as b
from bench_cases import Case, suite
from field_profile import capture, census
from hardware import topology

COMMITS = {"previous": "1f2d4965389c57f93d362dc8ab9cace17c32561d",
           "current": "b4f00edc6479aec804cf44726b8638c409bf2f5e"}
SWITCHES = {"sharedOps": "--no-shared-ops", "compactFields": "--no-compact-fields",
            "linearFields": "--no-linear-fields"}
FLAGS = {"current": [], "disabled": list(SWITCHES.values()),
         "no-sharing": [SWITCHES["sharedOps"]], "no-compact": [SWITCHES["compactFields"]],
         "no-linear": [SWITCHES["linearFields"]]}
EXTERNAL = ("nix", "lix", "snix")
REAL = ("nixos-ids", "hello-x86_64-linux", "hello-aarch64-darwin")
BATCH = ("previous", *FLAGS)
DEMAND = "expressions forced readyReads applications cells imports importHits".split()
SEED = 1731


def workloads():
    chosen = {"literal", "functions", "closures-10000", "thunks", "map-filter", "lib-modules", *REAL}
    cases = {c.name: c for c in suite() if c.name in chosen}
    # Demand all delayed calls, including both arguments in each zipped group.
    data = """let xs = builtins.listToAttrs
      (builtins.genList (n: { name = "k" + toString n; value = n; }) 2048);
      sum = s: builtins.foldl' (x: y: x + y) 0 (builtins.attrValues s);
    in sum """
    for name, expr, expected in (
        ("mapped", "(builtins.mapAttrs (_: x: x + 1) xs)", sum(range(1, 2049))),
        ("zipped", "(builtins.zipAttrsWith (_: vs: builtins.head vs + builtins.elemAt vs 1)"
                   " [ xs xs ])", 2 * sum(range(2048))),
    ):
        cases[name] = Case(name, data + expr, expected, 3)
    if len(cases) != len(chosen) + 2:
        raise ValueError("missing benchmark case")
    return cases


def jobs(cases):
    for name in (*COMMITS, *EXTERNAL):
        yield ("launch", "version", name, 1)
    for case in cases.values():
        for name in ("previous", "disabled", "current", *EXTERNAL):
            yield ("process", case.name, name, 1)
        for name in BATCH:
            yield ("batch", case.name, name, b.batch_size("interpreter", case))
        if case.vm:
            yield ("process", case.name, "vm", 1)
            yield ("batch", case.name, "vm", b.batch_size("vm", case))


def source_meta(cases):
    return {k: {"exprSha256": b.digest(c.expr.encode()), "expectedSha256": b.expected_hash(c),
                "bytes": len(c.expr.encode()), "encoded": c.encoded, "lib": c.lib}
            for k, c in cases.items()}


def build(directory, rev):
    directory.mkdir()
    with tempfile.TemporaryFile() as tar:
        subprocess.run(["git", "-C", b.ROOT, "archive", rev], stdout=tar, check=True)
        tar.seek(0)
        subprocess.run(["tar", "-xf", "-"], cwd=directory, stdin=tar, check=True)
    _, times = b.measure(["lake", "build", "nixlean"], directory, os.environ.copy(), 900)
    target = directory / ".lake/build/bin/nixlean"
    trace = json.loads((directory / ".lake/build/ir/Main.c.o.export.trace").read_text())
    cmd = shlex.split(trace["log"][0]["message"])
    flags = [x for x in cmd if x.startswith(("-f", "-m", "-O", "-D", "-W")) and "/" not in x]
    if "-O3" not in flags or "-DNDEBUG" not in flags:
        raise RuntimeError("expected the Lake release configuration")
    return target, dict(commit=rev, binaryBytes=target.stat().st_size, ccFlags=flags,
                        cc=b.command_line(cmd[1], "--version"), **times)


def observe(job, bins, cases, root, tmp, env):
    phase, name, variant, runs = job
    case = cases.get(name)
    engine = variant if variant in EXTERNAL or variant == "vm" else "interpreter"
    if phase == "launch" and engine == "interpreter":
        engine = "nixlean"
    cmd = b.command(engine, bins.get(variant, bins["current"]), case, phase, runs)
    if phase != "launch":
        cmd[2:2] = FLAGS.get(variant, ())
    result, timing = b.measure(cmd, root if case and case.lib else tmp, env, 90)
    stats = b.check(result, phase, engine, case, runs)
    if phase == "batch" and variant in FLAGS:
        for key, switch in SWITCHES.items():
            if stats[key] != (switch not in FLAGS[variant]):
                raise ValueError(f"{variant} gave the wrong {key}")
    return dict(phase=phase, case=name, engine=variant, runs=runs, **timing, **stats)


def tools():
    return b.script_hashes() | b.hashes({k: b.ROOT / "scripts" / k for k in
                                         ("field_measure.py", "field_profile.py", "hardware.py")})


def save(prefix, meta, rows):
    prefix.parent.mkdir(parents=True, exist_ok=True)
    raw = prefix.with_suffix(".csv")
    with raw.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=b.FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    meta["sha256CSV"] = b.digest(raw.read_bytes())
    prefix.with_suffix(".json").write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n")


def measure(args, tmp):
    env = b.environment(tmp)
    cases = workloads()
    root = args.nixpkgs.resolve()
    bins = {k: b.executable(getattr(args, k)) for k in EXTERNAL}
    meta = dict(dateUTC=datetime.now(timezone.utc).isoformat(), toolchain=b.toolchain(),
                machine=b.machine(), topology=topology(), trials=args.trials, shuffleSeed=SEED, cases=source_meta(cases),
                versions=b.VERSIONS, builds={}, flags=FLAGS, scripts=tools(), census={}, samples={},
                nixpkgs=b.check_lib(bins["nix"], root, env), snixSource=b.check_snix(args.snix_source),
                cache="Fresh process per cell. One complete warm-up round, no OS cache flush or "
                      "CPU isolation. Nix and Lix eval caches disabled, dummy store, offline. "
                      "Each batch reuses parsed input with a fresh heap per run.")
    meta["toolchain"].pop("lakeCCFlags", None)  # Actual flags per executable are below.
    for variant, rev in COMMITS.items():
        print(f"building {variant} at {rev[:9]}", flush=True)
        bins[variant], meta["builds"][variant] = build(tmp / variant, rev)
    if meta["builds"]["previous"]["ccFlags"] != meta["builds"]["current"]["ccFlags"]:
        raise ValueError("different compiler flags")
    b.measure(["lake", "build", "retention"], tmp / "current", os.environ.copy(), 300)
    bins["retention"] = bins["current"].with_name("retention")
    meta["binarySha256"] = b.hashes(bins)
    for name in REAL:
        print("heap census", name, flush=True)
        meta["census"][name] = census(bins["retention"], cases[name], root, env)
        if sys.platform == "darwin" and not args.no_sample:
            meta["samples"][name] = {}
            for variant in COMMITS:
                print("sample", name, variant, flush=True)
                meta["samples"][name][variant] = capture(bins[variant], cases[name], root, env)
    rng = random.Random(SEED)
    todo, rows, demands = list(jobs(cases)), [], {}
    meta["loadStart"] = os.getloadavg()
    for trial in range(1 + args.trials):
        rng.shuffle(todo)
        for job in todo:
            try:
                row = observe(job, bins, cases, root, tmp, env)
                if job[0] == "batch" and job[2] != "vm":
                    counters = [row[k] for k in DEMAND]
                    if demands.setdefault(job[1], counters) != counters:
                        raise ValueError(f"different demand {counters} vs {demands[job[1]]}")
                if trial:
                    rows.append(dict(trial=trial, **row))
            except Exception as exc:
                raise RuntimeError(f"round {trial}, {job}: {exc}") from exc
        print(f"verified round {trial}/{args.trials}", flush=True)
    meta["loadEnd"] = os.getloadavg()
    if meta["binarySha256"] != b.hashes(bins) or tools() != meta["scripts"]:
        raise ValueError("executable or harness changed while benchmarking")
    if meta["cases"] != source_meta(workloads()):
        raise ValueError("fixture changed while benchmarking")
    save(args.out, meta, rows)
    print(f"verified {len(rows)} samples", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=b.ROOT / ".work/benchmarks/fields")
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--lix", default=os.environ.get("LIX"))
    parser.add_argument("--snix", default=b.ROOT / ".work/snix-target/release/snix-eval")
    parser.add_argument("--snix-source", type=Path, default=b.ROOT / ".work/snix")
    parser.add_argument("--trials", type=int, default=9)
    parser.add_argument("--no-sample", action="store_true", help="omit separate macOS profiles")
    args = parser.parse_args()
    if not args.nixpkgs or not args.lix or args.trials < 1:
        parser.error("use nix develop, pinned tools and at least one measured round")
    signal.signal(signal.SIGALRM, b.on_timeout)
    with tempfile.TemporaryDirectory() as tmp:
        measure(args, Path(tmp).resolve())


if __name__ == "__main__":
    main()
