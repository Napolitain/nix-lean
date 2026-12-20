"""Probe preallocated symbol order via direct aliases to functions inside lists."""

import argparse
import hashlib
from itertools import combinations, product
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized, snapshot


def identifiers():
    source = r'''
import NixLean.Syntax.Symbols
open NixLean.Parser
#eval IO.println (String.intercalate "\n" ((initialSymbols.toList.mergeSort (·.2 ≤ ·.2)).map Prod.fst))
'''
    lines = subprocess.check_output(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source, text=True
    ).splitlines()
    # These three static symbols cannot appear as Nix variables.
    result = [name for name in lines if name not in ("", "or", "<with>")]
    if not result or any(not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_'-]*", name) for name in result):
        raise ValueError(f"unexpected symbol table output {lines!r}")
    return result


def probe(engines, pairs):
    # The lexical first occurrence of b is earlier. It can reuse a's
    # address only if a already has a lower symbol number.
    cases = []
    for a, b in pairs:
        # Recursive __overrides has separate upstream semantics outside
        # our subset. The pattern probe still tests its symbol position.
        if "__overrides" not in (a, b):
            cases.append(f"(let {b} = {a}; {a} = x: x; in [{a}] == [{b}])")
        cases.append(f"(let touch = {{ {b} = 0; }}; in "
                     f"({{ {b} ? {a}, {a} }}: [{a}] == [{b}]) {{ {a} = x: x; }})")
    expr = "[ " + " ".join(cases) + " ]"
    for engine in engines:
        result, _ = engine.eval(expr)
        values = result.get("value")
        if result.get("exit") != 0 or not isinstance(values, list) or len(values) != len(cases):
            raise RuntimeError(f"{engine.name} failed to return all probes: {result}")
        for value, case in zip(values, cases):
            if value is not True:
                raise RuntimeError(f"{engine.name} returned {value} for {case}")


def grouped_aliases(names):
    """Acyclic direct aliases with one group of 2–4 names or two disjoint pairs."""
    def acyclic(edges):
        for name in edges:
            seen = set()
            while name in edges:
                if name in seen:
                    return False
                seen.add(name)
                name = edges[name]
        return True

    for size in range(2, len(names)):
        for roots in combinations(names, size):
            aliases = [x for x in names if x not in roots]
            partitions = [(roots,)]
            if size == 4:
                partitions.extend((pair, tuple(x for x in roots if x not in pair))
                                  for pair in combinations(roots, 2) if roots[0] in pair)
            for targets in product(names, repeat=len(aliases)):
                edges = dict(zip(aliases, targets))
                if not acyclic(edges):
                    continue
                tests = " ".join(f"([{x}] == [{y}])" for x, y in edges.items())
                for groups in partitions:
                    defs = "".join(f"{x} = {y};" for x, y in edges.items())
                    for group in groups:
                        source = "".join(f"{x} = k: k;" for x in group)
                        defs += f'inherit ({{{source}}}) {" ".join(group)};'
                    yield f"(let {defs} in [ {tests} ])"
                    yield f"(rec {{ {defs} probes = [ {tests} ]; }}.probes)"


def probe_groups(engines):
    names = [f"Slot{i}" for i in range(5)]
    # Set a known symbol order independently of the textual binding order.
    head = "let pin = {" + "".join(f"{x}=0;" for x in names) + "}; in [ "
    cases = list(grouped_aliases(names))
    for i in range(0, len(cases), 150):
        batch = cases[i:i + 150]
        source = head + " ".join(batch) + " ]"
        outputs = []
        for engine in engines:
            result, _ = engine.eval(source)
            values = result.get("value")
            if result.get("exit") != 0 or not isinstance(values, list) or len(values) != len(batch):
                raise RuntimeError(f"{engine.name} failed to return all probes: {result}")
            outputs.append(values)
        for case, expected, actual in zip(batch, *outputs):
            if normalized(actual) != normalized(expected):
                raise RuntimeError(f"{head}{case} ] expected {expected}, got {actual}")
    print(f"{len(cases)} grouped inherit probes passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--all-pairs", action="store_true", help="check every pair instead of adjacent pairs")
    args = parser.parse_args()
    names = identifiers()
    pairs = list(combinations(names, 2)) if args.all_pairs else list(zip(names, names[1:]))
    with snapshot(args.binary) as path:
        engines = [Engine("nix", args.nix, 4), Engine("interpreter", path, 4)]
        print(f"{engines[0].version} interpreter sha256={hashlib.sha256(path.read_bytes()).hexdigest()}")
        # Intern the fresh name first, before any potential occurrence of
        # a missing preallocated name in the probe file itself.
        probe(engines, [(name, "freshAliasForComparison") for name in names])
        for i in range(0, len(pairs), 300):
            probe(engines, pairs[i:i + 300])
        print(f"{len(names)} preallocated identifiers and {len(pairs)} ordered pairs passed")
        probe_groups(engines)


if __name__ == "__main__":
    main()
