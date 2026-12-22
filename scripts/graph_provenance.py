"""Join a Linux Hello process grid or cycle profile to independent graph evidence."""
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess

import benchmark as b
import feature_bench as fb
import feature_report as features
from linux_report import require, sha
import profile_report as profiles

SYSTEMS = ("x86_64-linux", "aarch64-linux", "aarch64-darwin")
# SHA-256 of compact, sorted JSON containing nix, nixpkgs and the three Hello records.
FROZEN = {
    "graph": "88590f6bd4c9b3e9dbf88b028899e22856145275c1d894bdf94305d67a349429",
    "registration": "36c8caf2ae53bba97a8557a87f704e6421376a0542d5ca3edc0b3a141c1e0f68",
}


def read(path):
    raw = Path(path).read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    return json.loads(raw, object_pairs_hook=b.unique_keys)


def canonical(obj):
    # JSON comparison preserves integer/boolean/float distinctions.
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def hello(data):
    cases = {k: v for k, v in data["cases"].items() if k.startswith("hello.")}
    require(set(cases) == {"hello." + s for s in SYSTEMS}, "expected all three Hello graphs")
    return dict(nix=data["nix"], nixpkgs=data["nixpkgs"], cases=cases)


def revision_id(revision):
    require(isinstance(revision, str) and re.fullmatch("[0-9a-f]{7,40}", revision),
            "expected a local Git commit hash")
    return revision


def inventory(kind, path, binary):
    frozen = hello(read(b.ROOT / "docs" / "results" / (kind + ".json")))
    require(b.digest(canonical(frozen)) == FROZEN[kind], f"changed canonical {kind} input")
    data = read(path)
    require(data["sandbox"] == "linux", f"{kind} requires a Linux run")
    require(data["nixleanSHA256"] == binary, f"{kind} executable digest mismatch")
    actual = hello(data)
    require(actual["nix"] == frozen["nix"] == b.VERSIONS["nix"], "different upstream Nix")
    lock = read(b.ROOT / "flake.lock")["nodes"]["nixpkgs"]["locked"]
    require(actual["nixpkgs"] == frozen["nixpkgs"] == {k: lock[k] for k in ("rev", "narHash")},
            "different locked package input")
    for label, baseline in frozen["cases"].items():
        require(canonical(actual["cases"][label]) == canonical(baseline),
                f"{kind} inventory differs for {label}")
    return actual["cases"]


def check_engine(binary, systems, graph, registration, *, release_hash=None, revision=None):
    """Check all three inventories and return the subset covered by the caller's measurements."""
    require(sha(binary), "invalid executable digest")
    names = [systems] if isinstance(systems, str) else list(systems)
    names = [s.removeprefix("drv-") for s in names]
    require(names and len(set(names)) == len(names) and set(names) <= set(SYSTEMS),
            "empty, duplicate or unrecognized target")
    if release_hash is not None or revision is not None:
        require(sha(release_hash) and release_hash == features.historical_inputs(revision_id(revision)),
                "release digest differs from revision")
    ref = inventory("graph", graph, binary)
    added = inventory("registration", registration, binary)
    cases, _ = fb.examples("hello", 1)
    require(set(cases) == {"drv-" + s for s in SYSTEMS}, "missing Hello expression")
    for system in SYSTEMS:
        label = "hello." + system
        shared = {k: added[label][k] for k in ref[label]}
        require(canonical(shared) == canonical(ref[label]), "graph and read-back disagree")
        require(ref[label]["root"] == cases["drv-" + system].expected, "wrong expected drvPath")
    return {s: added["hello." + s] for s in names}


def measurements(report, revisions):
    if "metadata" in report:
        meta = report["metadata"]
        require(meta["suite"] == "hello", "expected a full Hello process run")
        features.validate(report)
        features.check_revisions(meta, revisions)
        binaries = {name: meta["binaries"][name] for name in meta["builds"]}
        return binaries, meta["cases"]
    require(set(revisions) == {"current"}, "profile needs one current binding")
    profiles.check_profile(report, revisions["current"])
    drvs = {key: value["case"] for key, value in report["rows"].items() if key.startswith("drv-")}
    return {"current": report["binary"]}, drvs


def bind(binaries, cases, paths):
    require(set(binaries) == set(paths), "each native binary needs its own evidence")
    require(cases and all(k.startswith("drv-") for k in cases), "missing derivation observation")
    result = {}
    for key, binary in binaries.items():
        selected = check_engine(binary, cases, *paths[key])
        for system, graph in selected.items():
            case = cases["drv-" + system]
            expr = '(import ./. { system = "' + system + '"; config = {}; overlays = []; }).hello.drvPath'
            require(case["exprSha256"] == b.digest(expr.encode()), "unexpected package expression")
            require(case["expectedSha256"] == b.digest(b.normalized(graph["root"]).encode()),
                    "wrong result digest")
            require(case["readOnly"] is True and case["lib"] is True and
                    case["encoded"] is False and case["vm"] is False, "wrong observation mode")
        result[key] = selected
    return result


def verify(report, bindings):
    paths, revisions = {}, {}
    for engine, revision, graph, registration in bindings:
        require(engine not in paths, "duplicate engine binding")
        paths[engine] = (graph, registration)
        revisions[engine] = revision_id(revision)
    binaries, cases = measurements(report, revisions)
    return bind(binaries, cases, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, required=True, help="raw profile or full Hello .json[.gz]")
    parser.add_argument("--bind", nargs=4, action="append", required=True,
                        metavar=("ENGINE", "COMMIT", "GRAPH", "REGISTRATION"))
    args = parser.parse_args()
    try:
        results = verify(read(args.report), args.bind)
    except (ValueError, KeyError, TypeError, OSError, EOFError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print("All three target inventories match per executable. Measured derivation targets follow.")
    for engine, selected in results.items():
        for system, record in selected.items():
            print(engine, system, record["root"], record["canonicalGraphSHA256"])


if __name__ == "__main__":
    main()
