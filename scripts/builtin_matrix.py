#!/usr/bin/env python3
"""Check builtin coverage, bindings, arities and executable examples."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

from differential import read_cases
from nix_oracle import (
    Engine, FIXTURES, NIX_VERSION, Process, ROOT, normalized, observe, run, sandbox, snapshot, unique_keys,
)

# Keep the initial user-requested set independent of the evolving catalogue.
INITIAL = frozenset("""
    map filter foldl' head tail length elem elemAt concatLists genList
    listToAttrs attrNames attrValues hasAttr getAttr removeAttrs mapAttrs intersectAttrs
    isAttrs isList isString isFunction isInt typeOf toString toJSON fromJSON seq deepSeq
    tryEval throw abort trace import readFile pathExists
""".split())
CONSTANTS = {
    "builtins": "set", "true": "bool", "false": "bool", "null": "null", "nixPath": "list",
    "nixVersion": "string", "langVersion": "int", "storeDir": "string",
}
# Nix 2.35.6 omits these entries from __dump-language. See docs/BUILTINS.md.
UNDOCUMENTED = {"appendContext": 2, "derivation": 1, "derivationStrict": 1, "fetchMercurial": 1}
SOURCES = ("corpus.jsonl", "corpus.extended.jsonl", "corpus.regressions.jsonl",
           "corpus.primitives.jsonl", "builtin-examples.jsonl")
FIELDS = {"name", "global", "arity", "status", "initial", "scope", "tests"}
STATUSES = ("implemented", "limited", "unavailable")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalogue():
    text = (ROOT / "NixLean/Builtins.lean").read_text(encoding="utf-8")
    body = text.partition("def catalogue : List Entry := [")[2].partition("]")[0]
    entries = {}
    pattern = re.compile(r'''⟨"([\w']+)",\s*"([\w']+)",\s*(?:some (\d+)|none)⟩,?''')
    for line in body.splitlines():
        if not line.strip():
            continue
        match = pattern.fullmatch(line.strip())
        require(match, f"unrecognized catalogue declaration: {line}")
        name, binding, arity = match.groups()
        require(name not in entries, f"duplicate catalogue entry: {name}")
        entries[name] = (binding, int(arity) if arity is not None else None)
    require(entries, "cannot read Lean catalogue")
    require(len({v[0] for v in entries.values()}) == len(entries), "duplicate global name")
    return entries


def alternate(row, expr):
    """Swap a reference and trace its use to detect an unforced example."""
    qualified = "builtins." + row["name"]
    binding = row["global"]
    for token, other in ((qualified, binding), (binding, qualified)):
        pattern = r"(?<![\w'.-])" + re.escape(token) + r"(?![\w'-])"
        replacement = f'(builtins.trace "matrix.{row["name"]}" {other})'
        updated, count = re.subn(pattern, replacement, expr, count=1)
        if count:
            return updated
    raise ValueError(f"{row['name']} is absent from linked expression: {expr}")


def load():
    matrix = json.loads((ROOT / "builtins.json").read_text(encoding="utf-8"),
                        object_pairs_hook=unique_keys)
    target = {"version": NIX_VERSION, "pure": True, "features": ["nix-command", "flakes"]}
    require(matrix["schema"] == 1 and matrix["target"] == target, "unexpected schema or target")
    rows = matrix["builtins"]
    registry = catalogue()
    require([r["name"] for r in rows] == sorted(registry),
            "matrix names must match the complete Lean catalogue in alphabetical order")
    require(INITIAL <= registry.keys(), "an initial priority is absent from the catalogue")

    examples = {}
    for filename in SOURCES:
        for case in read_cases(filename):
            key = case["id"]
            require(key not in examples, f"duplicate case ID: {key}")
            examples[key] = case

    for row in rows:
        name, status, tests = row["name"], row["status"], row["tests"]
        require(set(row) == FIELDS and status in STATUSES, f"{name}: invalid fields or status")
        require(isinstance(row["scope"], str) and row["scope"].strip(), f"{name}: missing scope")
        require(row["initial"] is (name in INITIAL), f"{name}: initial priority drift")
        require(type(row["arity"]) is int and row["arity"] >= 0, f"{name}: invalid arity")
        require((name in CONSTANTS) == (row["arity"] == 0), f"{name}: constant/operation mismatch")
        native_arity = None if status == "unavailable" else row["arity"]
        require(registry[name] == (row["global"], native_arity),
                f"{name}: global name or registration differs from Lean {registry[name]}")
        require(isinstance(tests, list) and tests and len(tests) == len(set(tests)),
                f"{name}: need distinct executable test IDs")
        if status == "unavailable":
            require(tests == ["unavailable." + name], f"{name}: missing direct rejection probe")
            continue
        for key in tests:
            require(key in examples, f"{name}: unknown case ID {key}")
            alternate(row, examples[key]["expr"])
        first = examples[tests[0]]["expect"]
        if name in ("abort", "throw"):
            require(first.get("error") == name, f"{name}: need a direct error case")
        else:
            require("value" in first, f"{name}: first example must have an observed value")
    return rows, examples


class Native:
    """The build check uses only trusted repository cases and the compiled Lean CLI."""
    name = "interpreter"

    def __init__(self, binary):
        self.binary = str(binary)

    def eval(self, expr, impure=False, *, read_only=False):
        command = [self.binary, "eval", "--engine", "interpreter", "--json", "--expr", expr]
        if impure:
            command.insert(2, "--impure")
        if read_only:
            command.insert(2, "--read-only")
        # The offline package check runs fixed repository inputs inside
        # Nix's build sandbox. It cannot invoke Darwin's host process monitor.
        # The --oracle and fuzzing paths always use the isolated Engine.
        child = subprocess.run(command, cwd=FIXTURES, stdin=subprocess.DEVNULL,
                               capture_output=True, text=True, timeout=10)
        proc = Process(child.returncode, child.stdout, child.stderr)
        return observe(proc, False), proc


def expect(engine, key, expr, expected, impure=False, read_only=False):
    outcome, proc = engine.eval(expr, impure=impure, read_only=read_only)
    require(normalized(outcome) == normalized(expected),
            f"{engine.name} {key}: expected {expected}, got {outcome}\n{proc.err[:500]}")
    return proc


def check_oracle_arities(nix, rows):
    # This command describes additional experimental and impure operations.
    # Check only the names exposed by the live pure inventory below.
    cmd = sandbox(nix.binary, FIXTURES, "nix") + ["__dump-language"]
    proc = run(cmd, FIXTURES, 10)
    require(proc.exit == 0 and not proc.failure, f"cannot read Nix builtin metadata: {proc.err}")
    docs = json.loads(proc.out, object_pairs_hook=unique_keys)
    for row in rows:
        name = row["name"]
        if name in docs:
            arity = len(docs[name].get("args", []))
        else:
            arity = UNDOCUMENTED.get(name)
        require(arity == row["arity"], f"{name}: upstream arity is {arity}")


def check_registry(engine, rows):
    expect(engine, "inventory", "builtins.attrNames builtins",
           {"exit": 0, "value": [row["name"] for row in rows]})
    probes, kinds, delayed = [], [], []
    for row in rows:
        name = row["name"]
        for ref in ("builtins." + name, row["global"]):
            if engine.name == "interpreter" and row["status"] == "unavailable":
                delayed.append(ref)
                proc = expect(engine, f"unavailable.{name} ({ref})", ref,
                              {"exit": 2, "error": "unsupported"})
                require(not proc.out and "builtins." + name in proc.err,
                        f"{ref}: rejection must name the builtin and leave stdout empty")
                continue
            # Any strict prefix of a saturated call should still be a function.
            # Do not call unavailable Nix operations with a full argument list.
            for count in range(max(1, row["arity"])):
                probes.append(f"(builtins.typeOf ({ref}{' null' * count}))")
                kinds.append(CONSTANTS.get(name, "lambda"))
    expect(engine, "binding types and partial applications", "[ " + " ".join(probes) + " ]",
           {"exit": 0, "value": kinds})
    if delayed:
        expect(engine, "unforced unavailable names", "builtins.length [ " + " ".join(delayed) + " ]",
               {"exit": 0, "value": len(delayed)})


def check_examples(engine, rows, cases):
    run_ids = set()
    aliases = 0
    for row in rows:
        if row["status"] == "unavailable":
            continue
        for index, key in enumerate(row["tests"]):
            case = cases[key]
            source, expected, impure = case["expr"], case["expect"], case.get("impure", False)
            read_only = case.get("readOnly", False)
            require(type(read_only) is bool, f"{key}: malformed read-only flag")
            if key not in run_ids:
                expect(engine, key, source, expected, impure, read_only)
                run_ids.add(key)
            if index == 0:
                traced = dict(expected, trace=["matrix." + row["name"], *expected.get("trace", [])])
                expect(engine, key + " alias", alternate(row, source), traced, impure, read_only)
                aliases += 1
    print(f"{engine.name}: inventory, {len(run_ids)} examples and {aliases} alternate bindings passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="run the native interpreter checks")
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--oracle", action="store_true", help="also check against sandboxed upstream Nix")
    parser.add_argument("--nix", default="nix", help="pinned upstream executable")
    args = parser.parse_args()
    rows, cases = load()
    for title, subset in (("all", rows), ("initial", [r for r in rows if r["initial"]])):
        counts = Counter(row["status"] for row in subset)
        print(f"{title} {len(subset)} " + " ".join(f"{key}={counts[key]}" for key in STATUSES))
    if args.check or args.oracle:
        with snapshot(args.binary) as binary:
            native = Engine("interpreter", binary, 5) if args.oracle else Native(binary)
            check_registry(native, rows)
            check_examples(native, rows, cases)
    if args.oracle:
        nix = Engine("nix", args.nix, 5)
        check_oracle_arities(nix, rows)
        check_registry(nix, rows)
        check_examples(nix, rows, cases)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, RuntimeError) as exc:
        sys.exit(f"builtin matrix: {exc}")
