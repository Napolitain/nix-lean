"""Check the heap census against complete answers on deterministic public inputs."""
import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import benchmark as b
from bench_cases import Case, suite
from feature_bench import examples
from nix_oracle import FIXTURES, ROOT, executable, run, sandbox, snapshot, unique_keys
from source_oracle import source_sandbox


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def validate(census):
    heap, cells, graph = census["heap"], census["cells"], census["reachability"]
    stages = [graph[k] for k in ("fromValue", "withGlobals", "withImports", "withRedirects")]
    reached, outside = stages[-1], graph["outsideCells"]
    require(stages == sorted(stages) and stages[0] >= 0, "non-monotone root counts")
    require(sum(cells.values()) == heap and reached + sum(outside.values()) == heap,
            "address partition does not cover the heap")
    require(sum(outside.values()) == graph["outside"], "incorrect outside total")
    require(all(0 < v <= cells[k] for k, v in outside.items()), "bad outside tag count")
    width, blocks, occupied = (graph[k] for k in ("blockWidth", "blocks", "occupiedBlocks"))
    require(width == 64 and blocks == (heap + width - 1) // width, "bad block size")
    require(0 <= occupied <= min(reached, blocks) and reached <= occupied * width,
            "inconsistent occupied block count")
    require((graph["runs"] == 0) == (reached == 0) and
            0 <= graph["runs"] <= min(reached, heap - reached + 1), "invalid run count")


def probe(binary, case, cwd, *, kind=None, package=False):
    flags = ["--reachability"]
    if package:
        command = source_sandbox(binary, cwd)
        flags += ["--read-only", "--nixpkgs-compat"]
    else:
        command = sandbox(str(binary), cwd, "interpreter")
    if kind:
        flags.append("--whnf")
    proc = run([*command, *flags, case.expr], cwd, 180)
    require(not proc.failure and proc.exit == 0,
            f"{case.name} failed with {proc.failure or proc.exit} {proc.err[:300]}")
    census = json.loads(proc.out, object_pairs_hook=unique_keys)
    validate(census)
    if kind:
        require(census["observation"] == "whnf" and census["kind"] == kind and
                "result" not in census, "WHNF must expose a kind only")
        outcome = {"kind": kind}
    else:
        require(census["observation"] == "json" and "kind" not in census, "bad JSON observation")
        b.check(replace(proc, out=census["result"]), "process", "interpreter", case, 1)
        outcome = {"expectedSha256": b.expected_hash(case)}
    print(f"checked {case.name} {census['observation']}", file=sys.stderr, flush=True)
    return dict(outcome, exprSha256=b.digest(case.expr.encode()),
                **{k: census[k] for k in ("observation", "heap", "cells", "reachability")})


def study(binary, root, full):
    cases = {c.name: c for c in suite()}
    rows = {k: probe(binary, cases[k], FIXTURES) for k in ("closures-10000", "map-filter")}
    lazy = Case("mapped-list", "map (n: n + 1) (builtins.genList (n: n) 1024)", list(range(1, 1025)), 1)
    rows["mapped-list-whnf"] = probe(binary, lazy, FIXTURES, kind="list")
    rows["mapped-list-json"] = probe(binary, lazy, FIXTURES)
    before, after = (rows["mapped-list-" + k]["reachability"] for k in ("whnf", "json"))
    require(before["fromValue"] > after["fromValue"] == 1024, "forcing should replace pending calls")
    closure = Case("closure", 'let dormant = throw "unused"; in x: x + dormant', None, 1)
    rows["closure"] = probe(binary, closure, FIXTURES, kind="lambda")
    require(rows["closure"]["reachability"]["fromValue"] > 0, "lost closure capture")
    if root is not None:
        for name, case in examples("metadata", 1)[0].items():
            rows[name] = probe(binary, case, root)
        # Observe the same nested set before builtins.toJSON drops the references.
        ids = cases["nixos-ids"]
        require(ids.expr.endswith("builtins.toJSON result.config.ids"), "ids workload changed")
        raw = replace(ids, name="ids-set", expr=ids.expr.replace("builtins.toJSON ", ""), encoded=False)
        rows["ids-set-whnf"] = probe(binary, raw, root, kind="set")
        rows["ids-set-json"] = probe(binary, raw, root)
        require(rows["ids-set-json"]["reachability"]["fromValue"] > 0 ==
                rows["nixos-ids"]["reachability"]["fromValue"], "string and set roots confused")
        if full:
            drv = examples("hello", 1)[0]["drv-x86_64-linux"]
            rows[drv.name] = probe(binary, drv, root, package=True)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/retention")
    parser.add_argument("--nixpkgs", type=Path, help="pinned source tree for the module and metadata checks")
    parser.add_argument("--full", action="store_true", help="also observe the read-only x86_64-linux Hello path")
    args = parser.parse_args()
    if args.full and args.nixpkgs is None:
        parser.error("--full requires --nixpkgs")
    root, source = None, None
    if args.nixpkgs:
        root = args.nixpkgs.resolve()
        with tempfile.TemporaryDirectory() as tmp:
            source = b.check_lib(executable("nix"), root, b.environment(tmp))
    with snapshot(args.binary) as binary:
        rows = study(binary, root, args.full)
    print(json.dumps({"nixpkgs": source, "rows": rows}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
