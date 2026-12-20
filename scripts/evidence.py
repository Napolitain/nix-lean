#!/usr/bin/env python3
"""Publish local comparison counts without program values, traces or raw diagnostics."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

from differential import CORPORA, difference, read_cases, write_json
from nix_fuzz import generate
from nix_oracle import ROOT, NIX_VERSION, unique_keys
from upstream_sweep import NIX_LANG, SNIX_TESTS, observation_kind

VM = ("vm", "vm-no-opt", "vm-no-fold", "vm-no-prune")
EXTERNAL = {"nix-lang": NIX_LANG, "snix/nix_tests": SNIX_TESTS, "snix/snix_tests": SNIX_TESTS}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)


def hashes():
    paths = [ROOT / "Tests" / path for path in CORPORA.values()]
    paths += [ROOT / x for x in ("scripts/nix_fuzz.py", "scripts/differential.py", "scripts/nix_oracle.py",
                                   "scripts/upstream_sweep.py", "Tests/Contexts.py", "Tests/Sharing.py")]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def redact(row):
    ref, got = row["expected"], row["actual"]
    _, _, trace, value = difference(ref, got)
    return {"suite": row["suite"], "case": row["case"], "engine": row["engine"],
            "nix": observation_kind(ref), "actual": observation_kind(got),
            "different_trace": trace, "different_value": value}


def inspect_comparison(data):
    meta = data["metadata"]
    require(data["passed"], "main harness did not pass")
    require(meta["nix"] == f"nix (Nix) {NIX_VERSION}", "wrong Nix version")
    require(meta["nixpkgs"] == read(ROOT / "flake.lock")["nodes"]["nixpkgs"]["locked"]["rev"],
            "wrong nixpkgs revision")
    require(hashes() == data["sha256"], "corpus or generator changed")
    cases = {s: list(read_cases(path)) for s, path in CORPORA.items()}
    cases["generated"] = list(generate(meta["seed"], meta["fuzz"]))
    require(meta["fuzz"] > 0 and set(cases) == set(data["suites"]), "incomplete suite selection")
    require(re.fullmatch("[0-9a-f]{64}", meta["nixlean_sha256"]), "missing digest")
    ids = {s: {c["id"] for c in seq} for s, seq in cases.items()}
    discrepancies = Counter()
    seen = set()
    for row in data["mismatches"]:
        s, engine, case = row["suite"], row["engine"], row["case"]
        require(engine in ("lix", "snix") and case in ids[s], "unexpected mismatch")
        require((s, engine, case) not in seen, "duplicate mismatch")
        seen.add((s, engine, case))
        discrepancies[s, engine] += 1
    totals = {}
    for s, engines in data["suites"].items():
        n = len(cases[s])
        eligible = sum(1 for c in cases[s] if c.get("vm"))
        required = {"nix", "interpreter", "snix", "lix"}
        if eligible:
            required.update(VM)
        require(set(engines) == required, f"{s} engine selection")
        for engine, row in engines.items():
            skip = sum(row.get("skipped_" + kind, 0) for kind in ("impure", "error", "trace"))
            count = eligible if engine in VM else n
            key = "observed" if (s, engine) == ("generated", "nix") else "matched"
            require(skip == 0 or engine == "snix", "invalid skip")
            require(row.get("total", 0) + skip == count, f"{s}/{engine} denominator")
            require(row.get("mismatches", 0) == discrepancies[s, engine], "mismatch count")
            require(row.get(key, 0) + discrepancies[s, engine] + skip == count,
                    f"{s}/{engine} outcomes")
            require(sum(row.get(k, 0) for k in ("values", "errors", "unsupported", "resource"))
                    == row.get("total", 0), f"{s}/{engine} classification")
            totals.setdefault(engine, Counter()).update(row)
        for k in ("values", "errors"):
            require(engines["interpreter"].get(k) == engines["nix"].get(k), f"{s} {k}")
    for engine, row in totals.items():
        print(f"{engine}: {row['matched']} matched, {row['observed']} live observations, "
              f"{row['mismatches']} differences, {row['total']} attempted")


def inspect(data, ctx, external, sharing):
    inspect_comparison(data)
    for k in ("nixlean_sha256", "sandbox", "nix"):
        require(ctx["metadata"][k] == external[k] == data["metadata"][k] == sharing["metadata"][k], f"inconsistent {k}")
    counts = sharing["counts"]
    require(counts["cases"] == counts["matched"] == sum(x["matched"] for x in sharing["groups"].values())
            and not sharing["differences"], "sharing failures")
    counts = ctx["counts"]
    require(counts["primary"] == counts["matched"] == sum(ctx["oracle_outcomes"].values())
            and not counts["failures"] and not ctx["failures"], "context failures")
    require(set(external["suites"]) == set(EXTERNAL), "missing external suites")
    for s, suite in external["suites"].items():
        require(suite["narHash"] == EXTERNAL[s], f"{s} source")
        files = suite["files"]
        require(len(set(row["file"] for row in files)) == len(files), f"{s} duplicate")
        require(Counter(row["status"] for row in files) == suite["counts"], f"{s} outcomes")
        require(Counter(row["feature"] for row in files if "feature" in row)
                == suite["unsupported_features"], f"{s} features")
        for row in files:
            require(not Path(row["file"]).is_absolute() and ".." not in Path(row["file"]).parts,
                    "external path is not relative")
            require(set(row) <= {"file", "status", "nix", "interpreter", "feature"},
                    "unexpected raw fixture data")
        print(f"{s}: {len(files)} fixture records checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "docs/results")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", nargs=4, type=Path, metavar=("MAIN", "CONTEXTS", "SWEEP", "SHARING"))
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs = [args.out / x for x in ("comparison.json", "contexts.json", "upstream.json", "sharing.json")]
    data, ctx, external, sharing = map(read, args.export or outputs)
    if args.export:
        data["mismatches"] = [redact(row) for row in data["mismatches"]]
        data["sha256"] = hashes()
    inspect(data, ctx, external, sharing)
    if args.export:
        args.out.mkdir(parents=True, exist_ok=True)
        for path, obj in zip(outputs, [data, ctx, external, sharing]):
            write_json(path, obj)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as err:
        sys.exit(f"evidence: {err}")
