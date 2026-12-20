#!/usr/bin/env python3
"""Measure pinned external fixture files without vendoring sources or running test scripts."""
import argparse
from collections import Counter
import hashlib
import math
from pathlib import Path
import re
import subprocess
import sys

from differential import verify_tree, write_json
from nix_oracle import Engine, ROOT, nixlean_messages, normalized, run, sandbox, snapshot

NIX_LANG = "sha256-zy3nFndFDX1VcE0kF2rsbRNxHgtIAfgFFhLP2+1NgE4="
SNIX_TESTS = "sha256-9rOvZnjG+/j8kO28qrV89n8liRhdSZ2MHju6lixXDW4="


def sources(args, oracle):
    if args.nix_source:
        root = (args.nix_source / "tests/functional/lang").resolve(strict=True)
        verify_tree(oracle, root, NIX_LANG)
        yield "nix-lang", root, NIX_LANG
    if args.snix_source:
        root = (args.snix_source / "snix/eval/src/tests").resolve(strict=True)
        verify_tree(oracle, root, SNIX_TESTS)
        for directory in ("snix_tests", "nix_tests"):
            yield "snix/" + directory, root / directory, SNIX_TESTS


def selection(path):
    if not path.name.startswith(("eval-okay-", "eval-fail-", "identity-", "parse-")):
        return "skip-fixture"
    for suffix in (".flags", ".exp-disabled", ".postprocess", ".exp.xml"):
        if path.with_suffix(suffix).exists():
            return "skip-" + suffix[1:]
    try:
        path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return "skip-non-utf8"
    return "parse" if path.name.startswith("parse-") else "eval"


def parse(engine, root, path):
    command = sandbox(engine.binary, root, engine.name)
    if engine.name == "nix":
        # Nix selects the legacy command by argv[0]. The sandbox still only
        # allows execution of the pinned evaluator at the symlink's target.
        legacy = Path(engine.binary).with_name("nix-instantiate")
        if legacy.resolve() != Path(engine.binary):
            raise ValueError("nix-instantiate must point to the pinned nix executable")
        command[-1] = str(legacy)
        command += ["--store", "dummy://", "--parse", str(path)]
    else:
        command += ["parse", str(path)]
    proc = run(command, root, engine.timeout)
    if engine.name != "nix" and not proc.failure and proc.exit in (2, 3):
        error = nixlean_messages(proc.err)[1]
        if error in ("resource", "unsupported"):
            return error, proc
    if proc.failure or proc.exit not in (0, 1):
        return proc.failure or "unexpected-exit", proc
    return "accept" if proc.exit == 0 else "reject", proc


def observation_kind(obs):
    if "failure" in obs:
        return obs["failure"]
    if "error" in obs:
        return obs["error"]
    return "value"


def unsupported_feature(stderr):
    """Keep local paths and raw diagnostic text out of the public report."""
    diagnostic = stderr.partition("error[unsupported]: ")[2].split("\n", 1)[0]
    builtin = re.fullmatch(r"builtins\.([a-zA-Z0-9_']+) is not implemented", diagnostic)
    if builtin:
        return "builtins." + builtin[1]
    known = {
        "recursive __overrides": "__overrides",
        "coercing a path here requires a Nix store copy": "store-copy",
        "Nix search paths": "lookup-path",
        "experimental pipe operators": "pipe-operator",
        "home-relative paths": "home-path",
    }
    return known.get(diagnostic, "other")


def eval_status(path, reference, actual):
    # A CLI serialization error on an eval-okay fixture does not establish
    # a matching language error. Some files return functions or cycles.
    if "failure" in reference or reference.get("error") in ("resource", "unsupported"):
        return "reference-" + observation_kind(reference)
    if path.name.startswith("eval-fail-"):
        if "value" in reference:
            return "reference-unexpected-value"
    elif "error" in reference:
        if reference["error"] == "serialization":
            return "reference-non-json"
        return "reference-unexpected-error"
    if "failure" in actual:
        return "candidate-" + actual["failure"]
    if actual.get("error") in ("unsupported", "resource"):
        return "candidate-" + actual["error"]
    if normalized(reference) != normalized(actual):
        return "different"
    return "matched-value" if "value" in reference else "matched-error"


def measure(oracle, interpreter, root, path, details):
    name = str(path.relative_to(root))
    mode = selection(path)
    if mode.startswith("skip-"):
        return {"file": name, "status": mode}
    if mode == "parse":
        ref, ref_proc = parse(oracle, root, path)
        got, proc = parse(interpreter, root, path)
        if ref not in ("accept", "reject"):
            status = "parse-reference-" + ref
        elif got not in ("accept", "reject"):
            status = "parse-candidate-" + got
        else:
            status = "parse-" + (ref if ref == got else "different")
        ref_kind, got_kind = ref, got
    else:
        ref, ref_proc = oracle.eval(str(path), root, impure=True, from_file=True)
        got, proc = interpreter.eval(str(path), root, impure=True, from_file=True)
        status = eval_status(path, ref, got)
        ref_kind, got_kind = observation_kind(ref), observation_kind(got)
    if details and status not in ("matched-value", "matched-error", "parse-accept", "parse-reject"):
        print(f"{name} {status} {str(ref)[:300]} => {str(got)[:300]}", file=sys.stderr)
        print(ref_proc.err[-500:], proc.err[:300], file=sys.stderr, flush=True)
    result = {"file": name, "status": status, "nix": ref_kind, "interpreter": got_kind}
    if got_kind == "unsupported":
        result["feature"] = unsupported_feature(proc.err)
    return result


def sweep(args, binary):
    oracle = Engine("nix", args.nix, args.timeout)
    interpreter = Engine("interpreter", binary, args.timeout)
    report = {"nix": oracle.version, "sandbox": sys.platform, "timeout_seconds": args.timeout,
              "nixlean_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(), "suites": {}}
    for engine in (oracle, interpreter):
        observation, proc = engine.eval("1 + 2")
        if normalized(observation) != normalized({"exit": 0, "value": 3}):
            raise RuntimeError(f"{engine.name} preflight failed: {proc}")
    failed = False
    for suite, root, digest in sources(args, oracle):
        results = []
        print(f"Reading {suite}", flush=True)
        for path in sorted(root.rglob("*.nix")):
            if args.case and not any(path.name.startswith(prefix) for prefix in args.case):
                continue
            results.append(measure(oracle, interpreter, root, path, args.details))
        if not results:
            continue
        counts = Counter(entry["status"] for entry in results)
        unsupported = Counter(entry["feature"] for entry in results if "feature" in entry)
        report["suites"][suite] = {"narHash": digest, "counts": counts, "files": results,
                                   "unsupported_features": dict(unsupported.most_common())}
        print(suite, f"files={len(results)}", " ".join(f"{k}={v}" for k, v in sorted(counts.items())),
              flush=True)
        if args.strict and any(not k.startswith(("skip-", "matched-", "parse-accept", "parse-reject"))
                               for k in counts):
            failed = True
    if not report["suites"]:
        raise ValueError("no test files selected")
    if args.report:
        write_json(args.report, report)
    return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=ROOT / ".lake/build/bin/nixlean", type=Path)
    parser.add_argument("--nix", default="nix", help="pinned upstream executable")
    parser.add_argument("--nix-source", type=Path, help="Nix 2.35.6 source root")
    parser.add_argument("--snix-source", type=Path, help="Snix a05e4a25 checkout root")
    parser.add_argument("--report", type=Path, help="write per-file status and category counts")
    parser.add_argument("--case", action="append", metavar="PREFIX", help="filter by filename prefix")
    parser.add_argument("--timeout", type=float, default=4, help="wall seconds per process")
    parser.add_argument("--details", action="store_true", help="print local diagnostic excerpts")
    parser.add_argument("--strict", action="store_true", help="fail on any unmatched attempted case")
    args = parser.parse_args()
    if not args.nix_source and not args.snix_source:
        parser.error("select --nix-source and/or --snix-source")
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("timeout must be positive")
    with snapshot(args.binary) as binary:
        return sweep(args, binary)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"upstream sweep failed: {exc}")
