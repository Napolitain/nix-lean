"""Register public NixLean plans using only Nix in disposable local stores."""
import argparse
import base64
from contextlib import closing, contextmanager
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import sys
from typing import NamedTuple
from urllib.parse import quote

from Graph import (Engine, FIXTURES, OPTIONS, ROOT, STORE, compare, executable, execute, hello,
                   internal_file, isolated_local, native, registered, require, snapshot,
                   summary, synthetic, temporary_root, unique_keys, upstream, verify_source)


@contextmanager
def scratch():
    root = None
    try:
        with temporary_root() as root:
            yield root
    finally:
        if root is not None:
            require(not os.path.lexists(root), "temporary store survived cleanup")


def local(nix, root, args, *, cwd=FIXTURES, payload=None, plain=False):
    """The target store and only writable directory are the same fresh root."""
    command = isolated_local(nix, cwd, root)
    command += ["--extra-experimental-features", "nix-command flakes", "--offline",
                "--store", "local?root=" + quote(str(root))]
    for key, setting in OPTIONS:
        command += ["--option", key, setting]
    return execute(command + args, cwd, "Nix " + " ".join(args[:2]), root,
                   input_bytes=payload, plain=plain)


def parse(text):
    """Decode the string, list and tuple fragment emitted by Store.ATerm."""
    decoder = json.JSONDecoder(strict=False)

    def one(offset, depth):
        require(depth <= 4 and offset < len(text), "unexpected ATerm structure")
        ch = text[offset]
        if ch == '"':
            return decoder.raw_decode(text, offset)
        require(ch in "([", "unexpected ATerm token")
        close = ")" if ch == "(" else "]"
        offset += 1
        items = []
        if not text.startswith(close, offset):
            while True:
                item, offset = one(offset, depth + 1)
                items.append(item)
                if text.startswith(close, offset):
                    break
                require(text.startswith(",", offset), "invalid ATerm separator")
                offset += 1
        return items, offset + 1

    require(text.startswith("Derive("), "unsupported derivation format")
    values, end = one(len("Derive"), 0)
    require(end == len(text) and len(values) == 7, "unexpected derivation fields")
    return values


def basename(path):
    require(STORE.fullmatch(path), "invalid logical store path")
    return path.removeprefix("/nix/store/")


def document(path, node):
    """Construct Nix derivation JSON v4 solely from this NixLean plan."""
    require(path.endswith(".drv"), "expected a derivation name")
    name = basename(path)[33:-4]
    outputs, inputs, sources, system, builder, args, variables = parse(node["aterm"])
    require({k: p for k, p, _, _ in outputs} == node["outputs"], "inconsistent output paths")
    require(sorted({p for p, _ in inputs} | set(sources)) == node["references"],
            "inconsistent direct references")
    drvs = unique_keys([(basename(p), {"outputs": names, "dynamicOutputs": {}}) for p, names in inputs])
    result = {
        "name": name, "version": 4, "system": system, "builder": builder, "args": args,
        "inputs": {"drvs": drvs, "srcs": [basename(p) for p in sources]},
        "env": unique_keys(variables), "outputs": {},
    }
    if "__json" in result["env"]:
        result["structuredAttrs"] = json.loads(result["env"].pop("__json"), object_pairs_hook=unique_keys)
    for key, out, tag, digest in outputs:
        require(key not in result["outputs"] and result["env"][key] == out, "invalid output")
        if not tag and not digest:
            entry = {"path": basename(out)}
        else:
            algo = tag.removeprefix("r:")
            require(algo in ("md5", "sha1", "sha256", "sha512"), "unsupported fixed-output digest")
            sri = algo + "-" + base64.b64encode(bytes.fromhex(digest)).decode("ascii")
            entry = {"hash": sri, "method": "nar" if tag.startswith("r:") else "flat"}
        result["outputs"][key] = entry
    return result


def register(nix, root, graph):
    nodes = graph["nodes"]
    deps = {p: [ref for ref in node["references"] if ref in nodes] for p, node in nodes.items()}
    for path in TopologicalSorter(deps).static_order():
        payload = json.dumps(document(path, nodes[path]), ensure_ascii=False).encode()
        out = local(nix, root, ["derivation", "add"], payload=payload, plain=True)
        require(out.splitlines() == [path], "Nix computed a different derivation path")
    actual, count = registered(root, graph["root"])
    require(count == len(nodes), "unexpected registered derivation count")
    compare(graph, actual)
    shown = local(nix, root, ["derivation", "show", "--recursive", graph["root"]])
    expected = {basename(p): document(p, n) for p, n in nodes.items()}
    # Keep integer, float and boolean distinctions in structured attributes.
    expected = {"version": 4, "derivations": expected}
    require(json.dumps(shown, sort_keys=True) == json.dumps(expected, sort_keys=True),
            "derivation JSON read-back mismatch")
    local(nix, root, ["store", "verify", "--all"], plain=True)


class Metadata(NamedTuple):
    digest: str
    size: int
    content_address: str
    references: set


def inventory(root):
    """Read only a settled, bounded store database. Keep exact source metadata."""
    db = internal_file(root, "nix/var/nix/db/db.sqlite")
    for suffix in ("-wal", "-journal"):
        file = Path(str(db) + suffix)
        require(not file.exists() or file.stat().st_size == 0, "unsettled Nix store database")
    with closing(sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True)) as conn:
        conn.execute("PRAGMA query_only=ON")
        conn.execute("PRAGMA temp_store=MEMORY")
        require(conn.execute("select count(*) from ValidPaths").fetchone()[0] <= 2048,
                "unexpected path count")
        rows = {}
        for path, digest, size, ca, deriver in conn.execute(
                "select path, hash, narSize, ca, deriver from ValidPaths"):
            require(STORE.fullmatch(path) and ca and size > 0 and not deriver,
                    "expected a content-addressed store object without a deriver")
            rows[path] = Metadata(digest, size, ca, set())
        require(sum(row.size for row in rows.values()) <= 16 * 1024**2, "store NAR limit")
        for path, ref in conn.execute(
                "select a.path, b.path from Refs r join ValidPaths a on a.id = r.referrer "
                "join ValidPaths b on b.id = r.reference"):
            rows[path].references.add(ref)
        return rows


def reject_changed_input(nix, root, graph):
    """Keep the original output path and change one argument of the single fixture."""
    path = graph["root"]
    change = document(path, graph["nodes"][path])
    change["args"].append("different")
    before = inventory(root)
    try:
        local(nix, root, ["derivation", "add"], payload=json.dumps(change).encode(), plain=True)
    except ValueError as error:
        require(str(error) == "Nix derivation add exited 1", "unexpected rejection status")
    else:
        raise ValueError("Nix accepted a changed input with a stale output path")
    require(inventory(root) == before, "rejected addition changed the valid paths")


def seed(nix, source, target, graph):
    """Copy only authenticated source objects, never upstream derivations."""
    nodes = graph["nodes"]
    paths = {ref for node in nodes.values() for ref in node["references"] if ref not in nodes}
    available = inventory(source)
    sources = {}
    todo = list(paths)
    while todo:
        path = todo.pop()
        if path in sources:
            continue
        require(not path.endswith(".drv") and path in available, "unavailable or derived source")
        sources[path] = available[path]
        todo.extend(sources[path].references)
    require(len(sources) <= 512 and sum(row.size for row in sources.values()) <= 4 * 1024**2,
            "source copy limit")
    require(not any(target.iterdir()), "destination must start empty")
    if sources:
        # The source process has exited. The copy child can read the original
        # through its read-only input mount and can write only the new store.
        local(nix, target, [
            "copy", "--extra-experimental-features", "read-only-local-store",
            "--from", "local?root=" + quote(str(source)) + "&read-only=true",
            "--to", "local?root=" + quote(str(target)), *sorted(paths),
        ], cwd=source, plain=True)
        require(inventory(target) == sources, "unexpected seeded paths or metadata")
        require(not any((target / "nix/store").glob("*.drv")), "derivation present before registration")
    return sources


def check_case(binary, nix, label, cwd, expr, count=None):
    include = ("-I", "nixpkgs=" + str(cwd)) if count is None else ()
    plan = native(binary, cwd, expr, include, profile=count is None, explicit=True)
    stats = summary(plan, len(plan["nodes"]))
    require(stats["derivations"] <= 1024 and stats["atermBytes"] <= 8 * 1024**2, "plan limit")
    require(count is None or stats["derivations"] == count, "unexpected synthetic graph size")
    require(upstream(nix, cwd, expr, include) == plan["root"], "read-only upstream root mismatch")

    with scratch() as target:
        with scratch() as source:
            start = upstream(nix, cwd, expr, include, source)
            expected, _ = registered(source, start)
            compare(expected, plan)
            sources = seed(nix, source, target, plan)
        # The independent oracle has been deleted before the first add.
        register(nix, target, plan)
        if label == "single":
            reject_changed_input(nix, target, plan)
        rows = inventory(target)
        require(rows.keys() == sources.keys() | plan["nodes"].keys(), "unexpected registered paths")
        require(all(rows[path] == metadata for path, metadata in sources.items()), "source changed")
        stats["sourceClosure"] = len(sources)
        stats["sourceNarBytes"] = sum(row.size for row in sources.values())
        stats["registeredNarBytes"] = sum(row.size for row in rows.values())
    print(label, json.dumps(stats, sort_keys=True), flush=True)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix", help="pinned Nix executable")
    parser.add_argument("--nixpkgs", type=Path, help="also check public GNU Hello from the locked source")
    parser.add_argument("--report", type=Path, help="write counts and graph fingerprints after both stores close")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 6)
    cases = {}
    report = {"nix": nix.version, "sandbox": sys.platform, "cases": cases}
    with snapshot(args.binary) as path:
        binary = executable(path)
        report["nixleanSHA256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        print(nix.version, sys.platform, report["nixleanSHA256"], flush=True)
        for label, expr, count in synthetic():
            cases[label] = check_case(binary, nix.binary, label, FIXTURES, expr, count)
        if args.nixpkgs:
            cwd = args.nixpkgs.resolve(strict=True)
            report["nixpkgs"] = verify_source(nix.binary, cwd)
            print("nixpkgs", json.dumps(report["nixpkgs"], sort_keys=True), flush=True)
            for system in ("aarch64-linux", "x86_64-linux", "aarch64-darwin"):
                label = "hello." + system
                cases[label] = check_case(binary, nix.binary, label, cwd, hello(system))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"{len(cases)} graphs registered, verified and removed")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, sqlite3.Error) as exc:
        sys.exit(f"registration: {exc}")
