#!/usr/bin/env python3
"""Sample cycles on fixed public programs and retain only counts for known categories."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

import benchmark as b
import feature_bench as fb
from linux_counters import settings
from linux_profile import RULES, aggregate

# Each sample contributes once to a leaf and once to a nearest recognizable
# project frame. The compiler can share a specialization across callsites.
# Its suffix alone cannot identify the caller.
PROJECT = [
    ("sha256", r"Hash_Sha256_"),
    ("store", r"NixLean_(?:Store_|Runtime_(?:derivation|plan|source|hash|fixedOutput))"),
    ("lexer", r"NixLean_(?:Lexer_|Syntax_(?:Lexer|Scan|Punctuation)_)"),
    ("parser", r"NixLean_(?:Parser_|parseWith|Syntax_|parse_|validate)"),
    ("heap", r"NixLean_(?:Heap_|Runtime_(?:alloc|getCell|putCell|ready|initialCell|delay))"),
    ("accounting", r"NixLean_Runtime_bump"),
    ("force", r"NixLean_Runtime_(?:force|runWork|deep)"),
    ("dispatch", r"NixLean_Runtime_(?:operations|sharedOperations)"),
    ("lookup", r"NixLean_Runtime_(?:lookup|Frames_|Env_|resolveSlot|select)"),
    ("application", r"NixLean_Runtime_(?:apply|bindArg|appMany)"),
    ("bindings", r"NixLean_Runtime_(?:bindings|insert|merge|internName|newAttrs|symbolOrder)"),
    ("operators", r"NixLean_Runtime_(?:binary|equal|less|compare|numeric)"),
    ("evaluation", r"NixLean_Runtime_eval"),
    ("otherRuntime", r"NixLean_Runtime_"),
    ("otherProject", r"NixLean_"),
]
LEAF = [RULES[0], ("allocation", RULES[1][1] + r"|^lean_free_object|^mi_(?:find_page|page_)"),
        *RULES[2:6], *PROJECT, *RULES[-2:]]
CASES = (
    ("micro", "closures-10000"),
    ("micro", "map-filter"),
    ("metadata", "nixos-ids"),
    ("metadata", "hello-x86_64-linux"),
    ("hello", "drv-x86_64-linux"),
)
STACK = 4096


def period(suite, name):
    return 2100001 if suite == "hello" or name.startswith("hello-") else 510001


def classify(symbol, rules):
    # For example, a shared DTreeMap.get? may have a Store.reachable
    # suffix even in a program which never creates a store plan.
    head = symbol.split("___at___", 1)[0]
    return next((key for key, pattern in rules if re.search(pattern, head)), "unknown")


def stacks(text, report):
    # Use the per-event header as a separator. A missing unwind may have
    # no frames, so counting groups of nonempty lines can lose samples.
    counts = Counter()
    header = re.compile(r"^[ \t]*(\S+)[ \t]+\d+[ \t]+\d+\.\d+:[ \t]*$", re.M)
    blocks = header.split(text)
    if blocks[0].strip() or len(blocks) == 1:
        raise ValueError("unrecognized perf event header")
    for comm, block in zip(blocks[1::2], blocks[2::2]):
        frames = []
        for line in block.strip().splitlines():
            match = re.fullmatch(r"\s*[0-9A-Fa-f]+\s+(.+)", line)
            if not match:
                raise ValueError("unrecognized stack frame")
            frames.append(match[1].strip())
        leaf = classify(frames[0], LEAF) if frames else "unknown"
        owners = (classify(x, PROJECT) for x in frames)
        owner = next((name for name in owners if name != "unknown"), "unknown")
        if comm != "nixlean":
            owner = "helper"
        counts[leaf + "/" + owner] += 1
    summary = aggregate(report)
    if sum(counts.values()) != summary["total"]:
        raise ValueError(f"event count {sum(counts.values())} differs from report {summary['total']}")
    return dict(total=summary["total"], lost=summary["lost"], joint=counts)


def data(suite, name):
    cases, info = fb.examples(suite, 1)
    return cases[name], info[name]


def collect(suite, name, perf, binary, root, tmp, env):
    case, info = data(suite, name)
    cmd, engine, runs = fb.invocation(suite, case, info, "current", {"current": binary})
    path = tmp / "cycles.data"
    cmd = [perf, "record", "-q", "--no-buildid-cache", "--no-buildid", "-e", "cycles:u",
           "-c", str(period(suite, name)), "--call-graph", f"dwarf,{STACK}",
           "--user-callchains", "-o", str(path), "--", *cmd]
    result, _ = b.measure(cmd, root if case.lib else tmp, env, 180)
    b.check(result, "process", engine, case, runs)

    def decode(sub, *flags):
        return subprocess.check_output([perf, sub, "-i", str(path), *flags], text=True,
                                       timeout=120, env=env)

    script = decode("script", "-F", "time,comm,pid,ip,sym", "--no-inline")
    report = decode("report", "--stdio", "--no-children", "--call-graph", "none", "--sort=symbol",
                    "--fields=overhead,sample,symbol", "--percent-limit", "0", "-t", "|")
    path.unlink()
    return stacks(script, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--current", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--perf", default="perf")
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    args = parser.parse_args()
    if sys.platform != "linux" or os.geteuid() == 0 or args.rounds < 1:
        parser.error("non-root Linux user and at least one round required")
    if args.out.exists() or not args.nixpkgs:
        parser.error("use the pinned development shell and a new output file")
    signal.signal(signal.SIGALRM, b.on_timeout)
    os.sched_setaffinity(0, {args.cpu})
    if not fb.pinned(args.cpu):
        raise ValueError("CPU affinity mismatch")
    root, perf = args.nixpkgs.resolve(), b.executable(args.perf)
    tree = args.current.resolve()
    binary = b.executable(tree / ".lake/build/bin/nixlean")
    output = dict(binary=fb.file_hash(binary), cpu=args.cpu, settings=settings(args.cpu),
                  build=fb.release(tree), machine=b.machine(), stack=STACK, rounds=args.rounds,
                  perf=b.command_line(perf, "version"), perfSha256=fb.file_hash(perf), rows={},
                  harness={k: fb.file_hash(b.ROOT / "scripts" / k)
                           for k in (*fb.HARNESSES, "linux_profile.py", "feature_profile.py")})
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work).resolve()
        env = b.environment(tmp)
        output["nixpkgs"] = b.check_lib(b.executable("nix"), root, env)
        for suite, name in CASES:
            case, info = data(suite, name)
            rows = [collect(suite, name, perf, binary, root, tmp, env) for _ in range(args.rounds)]
            output["rows"][name] = dict(case=fb.manifest({name: case}, {name: info})[name],
                                        period=period(suite, name), samples=rows)
            if not fb.pinned(args.cpu) or output["settings"] != settings(args.cpu):
                raise ValueError("CPU affinity or settings changed")
            print(name, sum(r["total"] for r in rows), flush=True)
    if output["binary"] != fb.file_hash(binary):
        raise ValueError("executable changed")
    with args.out.open("x") as out:
        json.dump(output, out, sort_keys=True, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()
