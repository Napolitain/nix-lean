#!/usr/bin/env python3
"""Compare typed observations from a pinned, independently run Nix oracle."""
import argparse
from collections import Counter
from dataclasses import asdict
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from nix_fuzz import generate, minimize
from nix_oracle import Engine, FIXTURES, ROOT, NIX_VERSION, normalized, run, sandbox, snapshot, unique_keys


CORPORA = {
    "core": "corpus.jsonl",
    "extended": "corpus.extended.jsonl",
    "regressions": "corpus.regressions.jsonl",
    "primitives": "corpus.primitives.jsonl",
    "nixpkgs": "corpus.nixpkgs.jsonl",
}


def comparable(observation):
    return "failure" not in observation and observation.get("error") not in ("unsupported", "resource")


def read_cases(name):
    seen = set()
    for line in (ROOT / "Tests" / name).read_text(encoding="utf-8").splitlines():
        case = json.loads(line, object_pairs_hook=unique_keys)
        expected = case["expect"]
        if (case["id"] in seen or not isinstance(case["expr"], str)
                or ("value" in expected) == ("error" in expected)
                or expected["exit"] != int("error" in expected) or "failure" in expected):
            raise ValueError(f"malformed or duplicate case {case['id']}")
        seen.add(case["id"])
        yield case


def verify_tree(nix, root, expected_hash):
    cmd = sandbox(nix.binary, root, "nix") + [
        "--extra-experimental-features", "nix-command", "--store", "dummy://", "--offline",
        "hash", "path", "--type", "sha256", "--sri", str(root),
    ]
    proc = run(cmd, root, 120)
    if proc.exit or proc.failure or proc.out.strip() != expected_hash:
        raise ValueError(f"source hash mismatch for {root}. Expected {expected_hash}, got {proc}")


def verify_nixpkgs(nix, root):
    lock = json.loads((ROOT / "flake.lock").read_text())
    locked = lock["nodes"]["nixpkgs"]["locked"]
    if root.parent != Path("/nix/store") or not (root / "lib" / "default.nix").is_file():
        raise ValueError("--nixpkgs needs the pinned source tree in /nix/store")
    verify_tree(nix, root, locked["narHash"])
    return locked["rev"]


def cases(args):
    if args.replay:
        repro = json.loads(args.replay.read_text(encoding="utf-8"))
        if repro["suite"] == "nixpkgs" and not args.nixpkgs:
            raise ValueError("this reproduction requires --nixpkgs")
        yield repro["suite"], repro["case"]
        return
    for suite, filename in CORPORA.items():
        enabled = suite == "core" or getattr(args, suite)
        if args.only is not None:
            enabled = args.only == suite
        if enabled:
            for case in read_cases(filename):
                yield suite, case
    if args.only in (None, "generated"):
        for case in generate(args.seed, args.fuzz):
            yield "generated", case


def engines(args):
    comparisons = []
    if not args.oracle_only:
        if not args.vm_only:
            comparisons.append(Engine("interpreter", args.binary, args.timeout))
        if args.vm or args.vm_only or args.passes:
            comparisons += [Engine(name, args.binary, args.timeout)
                            for name in ("vm", "vm-no-opt")]
        if args.passes:
            comparisons += [Engine(name, args.binary, args.timeout)
                            for name in ("vm-no-fold", "vm-no-prune")]
    if args.lix:
        comparisons.append(Engine("lix", args.lix, args.timeout))
    if args.snix:
        comparisons.append(Engine("snix", args.snix, args.timeout))
    return comparisons


def difference(left, right):
    def shape(observation):
        return (observation["exit"], observation.get("failure"), observation.get("error"),
                type(observation.get("value")).__name__)

    return (shape(left), shape(right), left.get("trace") != right.get("trace"),
            normalized(left.get("value")) != normalized(right.get("value")))


def shrink(oracle, candidate, case, left, right, budget):
    signature = difference(left, right)

    def reproduces(expr):
        ref, _ = oracle.eval(expr)
        if not comparable(ref) or difference(ref, right)[0] != signature[0]:
            return False
        actual, _ = candidate.eval(expr)
        return ("failure" not in actual and normalized(ref) != normalized(actual)
                and difference(ref, actual) == signature)

    return minimize(case["expr"], reproduces, budget)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
                    encoding="utf-8")


class Report:
    def __init__(self, args, oracle):
        self.args = args
        self.oracle = oracle
        self.failed = False
        self.directory = None
        self.metadata = {"nix": oracle.version, "seed": args.seed, "fuzz": args.fuzz,
                         "timeout_seconds": args.timeout, "sandbox": sys.platform}
        self.suites = {}
        self.failures = []

    def count(self, suite, engine, actual):
        stats = self.suites.setdefault(suite, {}).setdefault(engine, Counter())
        stats["total"] += 1
        kind = actual.get("failure", "values" if "value" in actual else "errors")
        if actual.get("error") in ("unsupported", "resource"):
            kind = actual["error"]
        stats[kind] += 1
        return stats

    def record(self, suite, case, engine, actual, proc, expected, ref_proc=None):
        stats = self.count(suite, engine.name, actual)
        if comparable(actual) and (expected is None or normalized(actual) == normalized(expected)):
            stats["observed" if expected is None else "matched"] += 1
            return
        stats["mismatches"] += 1
        if engine.name not in ("lix", "snix") or (engine.name == "lix" and self.args.strict_lix):
            self.failed = True
        if "failure" in actual:
            self.failed = True
        print(f"{suite}/{engine.name} {case['id']}  expected {expected}  got {actual}",
              file=sys.stderr, flush=True)
        if self.directory is None:
            self.args.failures.mkdir(parents=True, exist_ok=True)
            self.directory = Path(tempfile.mkdtemp(prefix="run-", dir=self.args.failures))
        entry = {"metadata": self.metadata, "suite": suite, "engine": engine.name, "case": case,
                 "expected": expected, "actual": actual, "process": asdict(proc)}
        if ref_proc is not None:
            entry["reference_process"] = asdict(ref_proc)
        index = len(self.failures)
        path = self.directory / f"{index:04d}-{engine.name}.json"
        self.failures.append({"suite": suite, "case": case["id"], "engine": engine.name,
                              "expected": expected, "actual": actual})
        write_json(path, entry)
        if (suite == "generated" and self.args.minimize and not case.get("impure")
                and not engine.upstream and "failure" not in actual):
            short = shrink(self.oracle, engine, case, expected, actual, self.args.minimize)
            if short != case["expr"]:
                entry["reduced"] = short
                write_json(path, entry)

    def finish(self):
        for suite, stats in self.suites.items():
            for engine, row in stats.items():
                print(f"{suite}/{engine} " + " ".join(f"{k}={v}" for k, v in row.items()))
        if self.directory:
            print(f"Mismatch inputs, observations and diagnostics saved in {self.directory}",
                  file=sys.stderr)
        if self.args.report:
            write_json(self.args.report, {"metadata": self.metadata, "suites": self.suites,
                                          "mismatches": self.failures, "passed": not self.failed})
        return int(self.failed)


def main(args):
    # Lake may relink the executable during a long run. A private copy makes
    # every observation refer to the same binary and the reported digest.
    if args.oracle_only:
        return evaluate(args)
    with snapshot(args.binary) as path:
        args.binary = path
        return evaluate(args)


def evaluate(args):
    oracle = Engine("nix", args.nix, args.timeout)
    comparisons = engines(args)
    report = Report(args, oracle)
    print(f"Oracle {oracle.version}, sandbox {sys.platform}", flush=True)
    if args.nixpkgs:
        args.nixpkgs = args.nixpkgs.resolve()
        report.metadata["nixpkgs"] = verify_nixpkgs(oracle, args.nixpkgs)
    if any(not e.upstream for e in comparisons):
        report.metadata["nixlean_sha256"] = hashlib.sha256(Path(args.binary).read_bytes()).hexdigest()
    for engine in comparisons:
        if engine.name == "snix":
            report.metadata["snix_sha256"] = hashlib.sha256(Path(engine.binary).read_bytes()).hexdigest()
        if engine.version:
            report.metadata[engine.name] = engine.version
            print(f"Secondary {engine.version}", flush=True)
        actual, proc = engine.eval("1 + 2")
        if normalized(actual) != normalized({"exit": 0, "value": 3}):
            raise RuntimeError(f"{engine.name} preflight failed: {proc}")
    selected = 0
    for suite, case in cases(args):
        if not re.fullmatch(r"[a-zA-Z0-9._-]+", case["id"]):
            raise ValueError("invalid test identifier")
        if args.case and not any(case["id"].startswith(prefix) for prefix in args.case):
            continue
        if args.vm_only and not case.get("vm"):
            continue
        selected += 1
        if selected == 1 or selected % 100 == 0:
            print(f"Case {selected} ({suite}, {case['id']})", flush=True)
        cwd = args.nixpkgs if suite == "nixpkgs" else FIXTURES
        params = case["expr"], cwd, case.get("impure", False)
        reference, ref_proc = oracle.eval(*params)
        report.record(suite, case, oracle, reference, ref_proc, case.get("expect"))
        if not comparable(reference):
            continue
        for engine in comparisons:
            if engine.name == "snix":
                reason = ("impure" if case.get("impure") else "error" if "error" in reference
                          else "trace" if "trace" in reference else None)
                if reason:
                    stats = report.suites[suite].setdefault("snix", Counter())
                    stats["skipped_" + reason] += 1
                    continue
            if engine.name.startswith("vm") and not case.get("vm"):
                continue
            actual, proc = engine.eval(*params)
            report.record(suite, case, engine, actual, proc, reference, ref_proc)
    if not report.suites:
        raise ValueError("no test cases selected")
    return report.finish()


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=ROOT / ".lake/build/bin/nixlean", type=Path)
    parser.add_argument("--nix", default="nix", help=f"upstream Nix {NIX_VERSION} executable")
    parser.add_argument("--lix", metavar="PATH", help="compare Lix as a secondary oracle")
    parser.add_argument("--snix", metavar="PATH", help="compare snix-eval on pure trace-free values")
    parser.add_argument("--strict-lix", action="store_true", help="fail also on Lix semantic drift")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--oracle-only", action="store_true", help="skip NixLean, audit the oracle")
    group.add_argument("--vm", action="store_true", help="also check VM with and without optimization")
    group.add_argument("--vm-only", action="store_true", help="only check VM-tagged cases on the VM")
    parser.add_argument("--passes", action="store_true", help="also disable each VM pass separately")
    parser.add_argument("--nixpkgs", type=Path, help="include real lib tests from pinned source path")
    parser.add_argument("--extended", action="store_true", help="add builtin and edge cases")
    parser.add_argument("--regressions", action="store_true", help="add discovered discrepancies")
    parser.add_argument("--primitives", action="store_true", help="add version, list, set and file tests")
    parser.add_argument("--only", choices=[*CORPORA, "generated"],
                        help="select one suite")
    parser.add_argument("--case", action="append", metavar="PREFIX", help="filter by test ID prefix")
    parser.add_argument("--replay", type=Path, help="rerun a saved JSON discrepancy")
    parser.add_argument("--fuzz", type=int, default=0, metavar="N", help="add N generated tests")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--timeout", type=float, default=4, help="wall seconds per process")
    parser.add_argument("--minimize", type=int, default=16, help="max reduction trials per generated mismatch")
    parser.add_argument("--failures", type=Path, default=ROOT / ".work/differential")
    parser.add_argument("--report", type=Path, help="write JSON counts, versions and all mismatches")
    args = parser.parse_args()
    if args.timeout <= 0 or not math.isfinite(args.timeout) or args.fuzz < 0 or args.minimize < 0:
        parser.error("timeout must be positive and counts non-negative")
    if args.oracle_only and args.passes:
        parser.error("--passes requires NixLean")
    if args.only == "nixpkgs" and not args.nixpkgs:
        parser.error("--only nixpkgs requires --nixpkgs")
    if args.strict_lix and not args.lix:
        parser.error("--strict-lix requires --lix")
    return args


if __name__ == "__main__":
    try:
        sys.exit(main(parse_args()))
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"differential: {exc}")
