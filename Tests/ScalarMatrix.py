"""Audit scalar lowering against pinned Nix with a finite operand matrix."""

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized, snapshot


def cases():
    atoms = ['(-1)', '0', 'true', 'false', 'null', '"é"', '(throw "x")', '(abort "y")']
    ops = ['+', '-', '*', '/', '==', '!=', '<', '>', '<=', '>=', '&&', '||', '->']
    for op, lhs, rhs in itertools.product(ops, atoms, atoms):
        yield f'{lhs} {op} {rhs}'
    for a in atoms:
        yield f'-{a}'
        yield f'!{a}'
        yield f'assert {a}; 42'
        yield f'if {a} then throw "x" else abort "y"'
        yield f'let x = {a}; y = x; z = y; in if false then z else 42'
        yield f'let x = {a}; in (x: x) x'
        yield f'let outer = {a}; inner = (outer: 42) outer; in inner'
    for a, b in itertools.product(atoms, atoms):
        yield f'let x = y; y = {a}; in (y: x) {b}'
        yield f'let a = {a}; b = {b}; in (x: (a: x) b) a'
        yield f'let x = {a}; in (x: x) (if true then {b} else x)'
    yield from [
        'let null = false; in if null then "A" else "B"',
        'let false = true; true = 0 == 0; in false',
        'let true = null; null = 1; in true',
        'let builtins = 3; in builtins',
        'let a = b; b = c; c = d; d = 42; in a',
        'let a = b; b = let c=42; in c; c = a; in a',
        'let __curPos = 3; in 42',
        'let __lessThan = 1; in 2 == 2',
        'let throw = 3; in builtins.throw "y"',
        'let abort = 3; in builtins.abort "y"',
        'let __sub = "shadowed"; in 2 + 2',
        'let x = throw "x"; y = x; in y + (abort "e")',
        'let x = throw "x"; y = x; in y <= (abort "e")',
        'let x = 1 / 0; in if true || x then 1 else x',
        'let x = 1 + 9223372036854775807; in if false && x then x else 1',
        '(-9223372036854775807 - 1) / (-1)',
        '((-9223372036854775807 - 1) / 3) * 3',
        '(-9223372036854775807 - 1) - 1',
        '"é" < "è"', '"à" < "🫠"', '"é" < "é"', '"\\r" < "\\t"',
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--engine", default="vm",
                        choices=["vm", "vm-no-opt", "vm-no-fold", "vm-no-prune", "interpreter"])
    parser.add_argument("--case", type=int, help="run a single one-based case number")
    expressions = list(cases())
    args = parser.parse_args()
    if args.case is not None and not 1 <= args.case <= len(expressions):
        parser.error(f"--case must be in 1..{len(expressions)}")
    oracle = Engine("nix", args.nix, 3)
    counts = Counter()
    failures = []
    with snapshot(args.binary) as path:
        target = Engine(args.engine, path, 3)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print(f"{oracle.version} {args.engine} sha256={digest}", flush=True)
        for index, source in enumerate(expressions, 1):
            if args.case is not None and index != args.case:
                continue
            expected, _ = oracle.eval(source)
            actual, _ = target.eval(source)
            counts[expected.get("error", expected.get("failure", "value"))] += 1
            if "failure" in expected or normalized(expected) != normalized(actual):
                record = {"case": index, "expr": source, "expected": expected, "actual": actual}
                print(json.dumps(record, ensure_ascii=False), file=sys.stderr, flush=True)
                failures.append(record)
            if args.case is None and index % 100 == 0:
                print(f"{index}/{len(expressions)} mismatches={len(failures)}", flush=True)
    total = sum(counts.values())
    print(json.dumps({"total": total, "mismatches": len(failures), "observations": counts}))
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
