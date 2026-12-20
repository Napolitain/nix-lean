"""Differential checks for six pure builtins, using fixed and closed inputs."""

import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized, snapshot


VERSIONS = (
    "", ".", "--.", "0", "00", "1", "001", "1.", "1.0", "1.0.0", "1.pre", "1pre1",
    "1pre12", "1pre3", "1---02..", "1a", "1a2", "1.1", "1-rc.2", "1+build5",
    "pre", "pre1", "prepre", "PRE", "a", "a01", "a1", "a_1", "a.UTF8", "a-é",
    "é", "β", "⓪", "１２", "a９2", "2.3.1", "2.3a", "2.3pre10", "2024-06-02",
    "2147483647", "2147483648", "2147483649", "02147483648", "9999999999",
    "9223372036854775808", "0000000000000000000000000001", "9" * 100,
)
PACKAGES = (
    "", "-", "--", "-1", "-alpha", "pkg-", "pkg--", "pkg-A-", "pkg-1-", "a-X-Y-0.1",
    "nix-2.35.6", "abc-v2beta3", "foo-_a", "foo-.", "foo- ", "foo-+", "ö-ø", "ö-a-1",
    "gtk+-3.24.43", "lisp-a-b-2024.01-pre", "a-1-2-3", "a-Ａ-2", "東京-３.0",
)
INTS = (
    "(-9223372036854775807 - 1)", "(-9223372036854775807)", "(-4294967296)",
    "(-2147483648)", "(-255)", "(-2)", "(-1)", "0", "1", "2", "255", "2147483647",
    "2147483648", "4294967295", "4294967296", "6148914691236517205", "9223372036854775807",
)
BITS = ("bitAnd", "bitOr", "bitXor")


def values():
    versions = [json.dumps(s, ensure_ascii=False) for s in VERSIONS]
    for a, b in product(versions, repeat=2):
        yield f"builtins.compareVersions {a} {b}"
    for v in versions:
        yield f"builtins.splitVersion {v}"
    for package in PACKAGES:
        yield f"builtins.parseDrvName {json.dumps(package, ensure_ascii=False)}"
    for op, a, b in product(BITS, INTS, INTS):
        yield f"builtins.{op} {a} {b}"
    yield '__compareVersions "1pre" "1"'
    yield '__splitVersion "1pre2"'
    yield '__parseDrvName "a-b-0"'
    for op in BITS:
        yield f"__{op} (-1) 3"


def demand():
    for op in (*BITS, "compareVersions"):
        arg = '"a"' if op == "compareVersions" else "0"
        yield f'builtins.{op} true (abort "second")'
        yield f'builtins.{op} (throw "first") (abort "second")'
        yield f'builtins.{op} {arg} (throw "second")'
        yield f'builtins.{op} {arg} 1.5'
        yield f'builtins.{op} (builtins.trace "left" {arg}) (builtins.trace "right" {arg})'
        yield f'builtins.seq (builtins.{op} (throw "unused")) 42'
    for op in ("splitVersion", "parseDrvName"):
        yield f'builtins.{op} 42'
        yield f'builtins.{op} (abort "argument")'
        yield f'builtins.{op} {{ outPath = "1.0"; }}'


def compare_group(engines, cases, single=False):
    expr = cases[0] if single else "[ " + " ".join(f"({s})" for s in cases) + " ]"
    observations = [engine.eval(expr)[0] for engine in engines]
    if single:
        left, right = observations
        if "failure" not in left and normalized(left) == normalized(right):
            return left.get("error", "value")
        raise RuntimeError(f"{expr} produced {observations!r}")
    for outcome in observations:
        if set(outcome) != {"exit", "value"} or outcome["exit"] or len(outcome["value"]) != len(cases):
            raise RuntimeError(f"batch starting at {cases[0]} failed: {outcome!r}")
    for source, expected, actual in zip(cases, *(o["value"] for o in observations)):
        if normalized(expected) != normalized(actual):
            raise RuntimeError(f"{source} expected {expected!r}, got {actual!r}")
    return "value"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    cases = list(values())
    with snapshot(args.binary) as path:
        engines = [Engine("nix", args.nix, 4), Engine("interpreter", path, 4)]
        print(f"{engines[0].version} interpreter sha256={hashlib.sha256(path.read_bytes()).hexdigest()}")
        for i in range(0, len(cases), 250):
            compare_group(engines, cases[i:i + 250])
        counts = Counter(compare_group(engines, [source], single=True) for source in demand())
        print(f"{len(cases)} value comparisons and {sum(counts.values())} demand probes passed")
        print(f"Demand observations: {dict(counts)}")


if __name__ == "__main__":
    main()
