#!/usr/bin/env python3
"""Aggregate user-mode cycle samples for individual Lean processes. No system-wide tracing."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile

import benchmark as b
from field_measure import workloads

RULES = [
    ("referenceCounting", r"lean_(?:dec|inc)_ref|lean::lean_del|lean_dec_slow|lean_mark_"),
    ("allocation", r"mi_(?:malloc|free|realloc)|lean_alloc|lean_copy_expand|mi_heap|^_mi_"),
    ("array", r"lean_(?:array|sarray|byte_array)_"),
    ("maps", r"(?:TreeMap|HashMap|HashSet|TreeSet)_"),
    ("strings", r"(?i)(?:lean_string|__memcmp|__memmove|__memcpy|lean_utf8|String_(?:append|next|get))"),
    ("apply", r"lean_apply_"),
    ("lexer", r"NixLean_Lexer_"),
    ("parser", r"NixLean_(?:Parser_|parseWith)"),
    ("evaluator", r"NixLean_Runtime_"),
    ("compilerStartup", r"(?:^|_)Lean_(?:Parser|Syntax|Elab|Persistent|PrettyPrinter|Meta|Data_Trie)|^initialize_Lean_"),
    ("loader", r"^_dl_|^do_lookup|^dl_main"),
]
PERIOD = 150001


def aggregate(output):
    counts = Counter()
    seen = 0
    lost = re.search(r"^# Total Lost Samples: (\d+)", output, re.M)
    if not lost or int(lost[1]):
        raise ValueError("lost data or unrecognized perf report")
    for line in output.splitlines():
        if line.startswith("#") or not line.strip():
            continue
        row = line.split("|")
        if len(row) < 3 or not row[0].strip().endswith("%"):
            raise ValueError("unrecognized report line")
        n = int(row[1])
        seen += n
        symbol = row[2].strip().removeprefix("[.] ")
        label = next((name for name, regex in RULES if re.search(regex, symbol)), "other")
        counts[label] += n
    if seen < 100:
        raise ValueError("too few samples")
    return dict(counts=counts, total=seen, lost=int(lost[1]))


def collect(perf, cmd, case, engine, root, env, tmp):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "cycles.data"
        profiled = [perf, "record", "-q", "--no-buildid-cache", "--no-buildid", "-e", "cycles:u",
                    "-c", str(PERIOD), "-o", str(path), "--", *cmd]
        result, _ = b.measure(profiled, root if case.lib else tmp, env, 120)
        b.check(result, "process", engine, case, 1)
        report = [perf, "report", "-i", str(path), "--stdio", "--no-children", "--sort=symbol",
                  "--fields=overhead,sample,symbol", "--percent-limit", "0", "-t", "|"]
        return aggregate(subprocess.check_output(report, env=env, text=True, timeout=60))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--perf", default="perf")
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    if os.geteuid() == 0 or args.rounds < 1:
        parser.error("non-root Linux user and at least one round required")
    signal.signal(signal.SIGALRM, b.on_timeout)
    os.sched_setaffinity(0, {args.cpu})
    if os.sched_getaffinity(0) != {args.cpu}:
        raise ValueError("CPU affinity mismatch")
    root, binary, perf = args.nixpkgs.resolve(), b.executable(args.binary), b.executable(args.perf)
    output = dict(binary=b.digest(Path(binary).read_bytes()), cpu=args.cpu, period=PERIOD, rows={},
                  perf=b.command_line(perf, "version"), rounds=args.rounds)
    with tempfile.TemporaryDirectory() as tmp:
        env = b.environment(tmp)
        output["nixpkgs"] = b.check_lib(b.executable("nix"), root, env)
        for case in workloads().values():
            if case.name not in ("literal", "closures-10000", "nixos-ids", "hello-x86_64-linux",
                                 "hello-aarch64-darwin"):
                continue
            cmd = b.command("interpreter", binary, case, "process", 1)
            rows = [collect(perf, cmd, case, "interpreter", root, env, tmp) for _ in range(args.rounds)]
            output["rows"][case.name] = rows
            print(case.name, sum(r["total"] for r in rows), flush=True)
    if output["binary"] != b.digest(Path(binary).read_bytes()):
        raise RuntimeError("executable changed")
    args.out.write_text(json.dumps(output, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
