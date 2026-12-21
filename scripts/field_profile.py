"""Summarize the worker thread of macOS sample(1) without retaining paths or addresses."""

from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

import benchmark as b

# A category is inclusive. A sample can contain both a force and a map lookup.
GROUPS = {
    "parser": r"NixLean_(?:Parser|Lexer|parseWithSymbols|parseTokens)",
    "maps": r"(?:TreeMap|HashMap|HashSet|TreeSet)_",
    "rc": r"(?:lean_(?:dec|inc)_ref|lean::lean_del|lean_dec_slow)",
    "force": r"NixLean_Runtime_(?:force|runWork)(?:_|$)",
    "allocator": r"(?:mi_(?:malloc|free|realloc)|lean_alloc|lean_copy_expand)",
    "filesystem": r"^(?:lstat|stat|_?open|_?read|__open|__getdirentries|realpath|_?fstat)",
}
FRAME = re.compile(r"^([ +!:|]+)(\d+) (.+?)  \(in ")
THREAD = re.compile(r"^    (\d+) Thread_\d+")
MASKS = {k: re.compile(v) for k, v in GROUPS.items()}


def summarize(path):
    # The parent waits on pthread_join and the event loop on kevent. Only
    # the worker thread entering _lean_main executes the measured program.
    threads = []
    stack = []
    with Path(path).open(errors="strict") as source:
        for line in source:
            if line.startswith("Total number in stack"):
                break
            thread = THREAD.match(line)
            if thread:
                total = int(thread[1])
                hits = Counter()
                stack = []
                threads.append((total, hits))
                continue
            frame = FRAME.match(line)
            if not threads or not frame:
                continue
            depth, weight, symbol = len(frame[1]), int(frame[2]), frame[3]
            while stack and stack[-1][0] >= depth:
                stack.pop()
            inherited = stack[-1][1] if stack else frozenset()
            groups = {name for name, rx in MASKS.items() if rx.search(symbol)}
            if symbol == "_lean_main":
                groups.add("main")
            # Sample prints inclusive weights. Count only the outermost hit
            # per category, even when a recursive function occurs many times.
            for group in groups - inherited:
                hits[group] += weight
            stack.append((depth, inherited | groups))
    found = [(total, counts) for total, counts in threads if counts["main"]]
    if len(found) != 1:
        raise ValueError(f"expected one _lean_main worker, found {len(found)}")
    total, hits = found[0]
    if total < 100 or any(count > total for count in hits.values()):
        raise ValueError(f"insufficient sample or invalid profile counts {total}, {hits}")
    return dict(samples=total, inclusive={k: hits[k] for k in GROUPS}, main=hits["main"])


def capture(binary, case, cwd, env):
    runs = 160 if case.name == "nixos-ids" else 14
    cmd = b.command("interpreter", binary, case, "batch", runs)
    with tempfile.TemporaryDirectory() as tmp:
        report = Path(tmp) / "sample.txt"
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
            try:
                time.sleep(0.35)
                subprocess.run(["/usr/bin/sample", str(proc.pid), "2", "2", "-file", report],
                               check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                               timeout=30)
                out, err = proc.communicate(timeout=90)
            finally:
                if proc.poll() is None:
                    proc.kill()
        if proc.returncode:
            raise RuntimeError(f"profiled process exited {proc.returncode}")
        b.check(b.Process(0, out, err), "batch", "interpreter", case, runs)
        return dict(runs=runs, seconds=2, intervalMs=2, **summarize(report))


def census(binary, case, cwd, env):
    results = {}
    for mode in ("reference", "current"):
        cmd = [binary, *(["--reference"] if mode == "reference" else []), case.expr]
        result, _ = b.measure(cmd, cwd, env, 90)
        record = json.loads(result.out, object_pairs_hook=b.unique_keys)
        b.check(b.Process(0, record.pop("result"), ""), "process", "interpreter", case, 1)
        record["readBytes"] = int(re.fullmatch(r"readBytes=(\d+)\s*", result.err)[1])
        results[mode] = record
    validate_census(results)
    return results


def validate_census(results):
    comparable = []
    for mode in ("reference", "current"):
        data = results[mode]
        cells = Counter(data["cells"])
        if sum(cells.values()) != data["heap"]:
            raise ValueError("unaccounted heap cells")
        if mode == "reference" and (data["internedKeys"] or cells["packed2"]):
            raise ValueError("reference contains compact fields")
        cells["call2"] += cells.pop("packed2", 0)
        comparable.append({k: v for k, v in data.items() if k != "internedKeys"} | {"cells": cells})
    if comparable[0] != comparable[1]:
        raise ValueError("disagreement on logical heap contents")
