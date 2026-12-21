"""Compare read-only NixLean graphs against disposable upstream Nix stores."""
import argparse
from collections import defaultdict
from contextlib import closing, contextmanager
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import sqlite3
import stat
import subprocess
import sys
import tempfile
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, FIXTURES, ROOT, executable, run, sandbox, snapshot, unique_keys, wait
from source_oracle import source_sandbox

TIMEOUT = 90
LIMIT = 64 * 1024 * 1024
STORE = re.compile(r"/nix/store/[0123456789abcdfghijklmnpqrsvwxyz]{32}-[A-Za-z0-9+._?=-]{1,211}")
OPTIONS = (
    ("allow-import-from-derivation", "false"), ("substituters", ""), ("builders", ""),
    ("max-jobs", "0"), ("build-users-group", ""), ("auto-optimise-store", "false"),
    ("use-sqlite-wal", "false"), ("gc-reserved-space", "0"),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


@contextmanager
def temporary_root():
    # Keep the canonical path short and independent of TMPDIR and user config.
    parent = Path("/tmp").resolve(strict=True)
    require(shutil.disk_usage(parent).free >= 2 * 1024**3, "less than 2 GiB scratch space available")
    with tempfile.TemporaryDirectory(prefix="nixlean-graph-", dir=parent) as tmp:
        root = Path(tmp)
        info = root.lstat()
        require(root.parent == parent and stat.S_ISDIR(info.st_mode) and info.st_uid == os.getuid()
                and stat.S_IMODE(info.st_mode) == 0o700 and not any(root.iterdir()),
                "expected a private, empty scratch directory")
        yield root


def isolated_local(nix, cwd, root):
    """Only upstream Nix gets a writable mount, always a fresh empty directory."""
    command = sandbox(nix, cwd, "nix")
    if sys.platform == "darwin":
        i = command.index("-p")
        command[i + 1] += """
(deny file-write*)
(allow file-write* file-read* (subpath (param "PRIVATE")))
(allow file-read-metadata (path-ancestors (param "PRIVATE")))
"""
        command[i:i] = ["-D", "PRIVATE=" + str(root)]
    elif sys.platform.startswith("linux"):
        i = command.index("--chdir")
        command[i:i] = ["--bind", str(root), str(root), "--remount-ro", "/tmp", "--remount-ro", "/"]
    else:
        raise ValueError("no local store sandbox available")
    return command


def limit_child():
    # The complete graph and SQLite files can exceed the normal 1 MiB JSON cap.
    limits = [(resource.RLIMIT_CORE, 0), (resource.RLIMIT_CPU, math.ceil(TIMEOUT) + 1),
              (resource.RLIMIT_FSIZE, LIMIT), (resource.RLIMIT_NOFILE, 256)]
    if sys.platform.startswith("linux"):
        limits += [(resource.RLIMIT_DATA, 1024**3), (resource.RLIMIT_AS, 2 * 1024**3)]
    for kind, requested in limits:
        _, ceiling = resource.getrlimit(kind)
        n = requested if ceiling == resource.RLIM_INFINITY else min(requested, ceiling)
        resource.setrlimit(kind, (n, n))


def execute(command, cwd, label, root=None):
    """No ambient settings. A read-only process never sees the private store."""
    home = root if root else FIXTURES
    env = dict(HOME=str(home), TMPDIR=str(home), USER="nixlean", LOGNAME="nixlean",
               NIX_STATE_DIR=str(home / "nix/var/nix"), NIX_CONF_DIR=str(home),
               NIX_USER_CONF_FILES="/dev/null", NIX_PATH="", PATH="/usr/bin:/bin",
               LC_ALL="C", TZ="UTC", NO_COLOR="1")
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        with subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=stdout, stderr=stderr, start_new_session=True,
                              preexec_fn=limit_child) as proc:
            try:
                code, failure = wait(proc, TIMEOUT)
            except BaseException:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                raise
            require(not failure, f"{label} failed with {failure}")
            require(stdout.tell() < LIMIT and stderr.tell() < LIMIT, f"{label} output limit")
            if code:
                stderr.seek(0)
                data = stderr.read(4096).decode("utf-8", "replace")
                category = re.search(r"error\[([a-z-]+)\]", data)
                reason = " " + category[1] if category else ""
                raise ValueError(f"{label} exited {code}{reason}")
            stderr.seek(0)
            require(b"unknown setting" not in stderr.read(), f"{label} did not recognize an isolation option")
            stdout.seek(0)
            return json.loads(stdout.read().decode("utf-8"), object_pairs_hook=unique_keys)


def upstream(nix, cwd, expr, include, root=None):
    if root is None:
        cmd = sandbox(nix, cwd, "nix")
        store = "dummy://"
    else:
        cmd = isolated_local(nix, cwd, root)
        store = "local?root=" + quote(str(root))
    cmd += ["--extra-experimental-features", "nix-command flakes", "--offline", "--store", store]
    for key, setting in OPTIONS:
        cmd += ["--option", key, setting]
    cmd += ["eval", "--impure", "--no-eval-cache", "--json"]
    if root is None:
        cmd += ["--read-only"]
    cmd += [*include, "--expr", "(" + expr + ").drvPath"]
    path = execute(cmd, cwd, "Nix local" if root else "Nix read-only", root)
    require(isinstance(path, str) and STORE.fullmatch(path) and path.endswith(".drv"),
            "Nix did not return a derivation name")
    return path


def internal_file(root, relative):
    file = root / relative
    require(file.resolve(strict=True) == file and file.is_file(), "unexpected scratch object")
    require(file.stat().st_size <= LIMIT, "oversize scratch object")
    return file


def registered(root, start):
    """Nix has exited. Use only its settled database and the physical .drv files."""
    db = internal_file(root, "nix/var/nix/db/db.sqlite")
    for suffix in ("-wal", "-journal"):
        file = Path(str(db) + suffix)
        require(not file.exists() or file.stat().st_size == 0, "unsettled Nix store database")
    with closing(sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True)) as conn:
        conn.execute("PRAGMA query_only=ON")
        conn.execute("PRAGMA temp_store=MEMORY")
        require(conn.execute("PRAGMA quick_check").fetchall() == [("ok",)], "upstream database integrity failure")
        require(not conn.execute("PRAGMA foreign_key_check").fetchall(), "dangling upstream references")
        paths = dict(conn.execute("select id, path from ValidPaths"))
        require(all(STORE.fullmatch(p) for p in paths.values()), "invalid registered path")
        refs = defaultdict(list)
        for a, b in conn.execute("select referrer, reference from Refs"):
            refs[paths[a]].append(paths[b])
        outputs = defaultdict(dict)
        for drv, name, path in conn.execute("select drv, id, path from DerivationOutputs"):
            require(STORE.fullmatch(path), "invalid registered output")
            outputs[paths[drv]][name] = path

    nodes = {}
    todo = [start]
    while todo:
        path = todo.pop()
        if path in nodes:
            continue
        require(path in outputs, "missing registered derivation outputs")
        drv = internal_file(root, path.removeprefix("/"))
        data = drv.read_bytes()
        require(data.startswith(b"Derive("), "unexpected upstream derivation encoding")
        direct = sorted(refs[path])
        nodes[path] = {"aterm": data.decode("utf-8"), "references": direct, "outputs": outputs[path]}
        todo.extend(p for p in direct if p.endswith(".drv"))
    return {"root": start, "nodes": nodes}, len(outputs)


def oracle(nix, cwd, expr, include=()):
    read_only = upstream(nix, cwd, expr, include)
    with temporary_root() as root:
        start = upstream(nix, cwd, expr, include, root)
        require(start == read_only, "read-only Nix and private local Nix disagree on the root")
        return registered(root, start)


def verify_source(nix, root):
    require(root.parent == Path("/nix/store") and (root / "lib/default.nix").is_file(),
            "expected the pinned nixpkgs source")
    pin = json.loads((ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    cmd = sandbox(nix, root, "nix") + ["--extra-experimental-features", "nix-command flakes",
                                     "--store", "dummy://", "--offline", "hash", "path",
                                     "--type", "sha256", "--sri", str(root)]
    proc = run(cmd, root, 180)
    require(not proc.failure and not proc.exit and proc.out.strip() == pin["narHash"],
            "nixpkgs NAR verification failed")
    return {"rev": pin["rev"], "narHash": pin["narHash"]}


def hello(system):
    return ('(import <nixpkgs> { system = "' + system + '"; config = {}; overlays = []; }).hello')


def drv(name, attrs=""):
    return ('(derivation { name = "' + name + '"; system = "x86_64-linux"; '
            'builder = "not-invoked"; ' + attrs + ' })')


def synthetic():
    # The count is the reachable number of derivations. The oracle also
    # verifies which extra, forced derivations were outside that closure.
    yield "single", drv("single"), 1
    yield "escaped", drv("escaped", r'args = [ "\n" "\\" "\r" "\t" "\"" "雪" ];'), 1
    yield "structured", drv("structured", '__structuredAttrs = true; config = { a = [ 1 true null ]; };'), 1
    yield "sources", drv("sources", "src = ./lib; args = [ ./text.txt ./text.txt ];"), 1
    yield "text", ('let a = builtins.toFile "a" "opaque"; b = builtins.toFile "b" a; in '
                   + drv("text", "args = [ a b a ];")), 1
    p = drv("producer", 'outputs = [ "lib" "out" "doc" ];')
    q = drv("middle", 'args = [ p.doc p.lib p.lib ]; outputs = [ "out" "bin" ];')
    chain = "let p = " + p + "; q = " + q + "; in "
    yield "diamond", chain + drv("diamond", 'args = [ p.lib q.bin p.doc ]; buildInput = q.out;'), 3
    yield "opaque", chain + drv("opaque", 'v = builtins.unsafeDiscardOutputDependency q.drvPath;'), 3
    yield "both", chain + drv("both", 'v = builtins.unsafeDiscardOutputDependency p.drvPath; src = p.lib;'), 2
    yield "orphan", chain + "builtins.seq q.drvPath " + drv("root", "src = p.out;"), 2
    sha = 'outputHash = "sha256-AE6ck/uonbL4TvPTw9lPUDHb6t/9ZmXCqT03R7BfMxE=";'
    first = drv("fixed", sha)
    second = drv("fixed", sha + 'args = [ "other" ];')
    archive = drv("archive", sha + 'outputHashMode = "recursive";')
    yield "fixed", ("let a = " + first + "; b = " + second + "; c = " + archive + "; in "
                    + drv("fixed-consumer", "args = [ a.outPath b.outPath c.outPath ];")), 4


def native(binary, cwd, expr, include=(), profile=False, explicit=False):
    cmd = source_sandbox(binary, cwd) + ["graph", "--root", str(cwd)]
    if profile:
        cmd += ["--nixpkgs-compat", "--impure", "--max-cells", "5000000",
                "--fuel", "9000000", "--max-depth", "2048"]
    if explicit:
        cmd += ["--read-only"]
    return execute(cmd + [*include, "--expr", expr], cwd, "NixLean")


def compare(expected, actual):
    require(isinstance(actual, dict) and actual.keys() == expected.keys(), "unexpected graph schema")
    require(actual["root"] == expected["root"], "root path mismatch")
    nodes = actual["nodes"]
    require(isinstance(nodes, dict) and nodes.keys() == expected["nodes"].keys(),
            "reachable derivation set differs")
    for path, target in expected["nodes"].items():
        node = nodes[path]
        require(isinstance(node, dict) and node.keys() == target.keys(), "unexpected node schema")
        require(isinstance(node["aterm"], str) and node["aterm"].encode() == target["aterm"].encode(),
                f"derivation bytes differ for {path}")
        require(node["references"] == target["references"], f"direct references differ for {path}")
        require(node["outputs"] == target["outputs"], f"output names or paths differ for {path}")


def summary(graph, total):
    nodes = graph["nodes"]
    direct = [ref for node in nodes.values() for ref in node["references"]]
    data = json.dumps(graph, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
    return {
        "root": graph["root"],
        "derivations": len(nodes),
        "otherRegisteredDerivations": total - len(nodes),
        "atermBytes": sum(len(n["aterm"].encode()) for n in nodes.values()),
        "outputs": sum(len(n["outputs"]) for n in nodes.values()),
        "directReferences": len(direct),
        "derivationEdges": sum(ref in nodes for ref in direct),
        "uniqueSources": len(set(direct) - nodes.keys()),
        "canonicalGraphSHA256": hashlib.sha256(data).hexdigest(),
    }


def check_rejections(binary, path):
    # This path came from a real upstream derivation in a previous temporary
    # store. Merely knowing the name cannot provide its graph in a fresh CLI.
    ref = 'builtins.appendContext "opaque" { ' + json.dumps(path) + '.path = true; }'
    for label, expr in (
        ("unknown producer", drv("unknown", "dep = " + ref + ";")),
        ("plain root string", "{ drvPath = " + json.dumps(path) + "; }"),
        ("discarded context", "{ drvPath = builtins.unsafeDiscardStringContext " + drv("single") + ".drvPath; }"),
        ("opaque context", "{ drvPath = builtins.unsafeDiscardOutputDependency " + drv("single") + ".drvPath; }"),
    ):
        cmd = sandbox(binary, FIXTURES, "interpreter") + ["graph", "--expr", expr]
        result = run(cmd, FIXTURES, 6)
        require(not result.failure and not result.out and result.exit == 2 and "error[unsupported]" in result.err,
                f"graph did not reject {label}")


def check_case(binary, nix, label, cwd, expr, count=None):
    include = ("-I", "nixpkgs=" + str(cwd)) if count is None else ()
    expected, total = oracle(nix, cwd, expr, include)
    if count is not None:
        require(len(expected["nodes"]) == count, "unexpected size of upstream synthetic graph")
        require(total == count + int(label == "orphan"), "unexpected extra registered derivations")
    # The temporary store is already gone before NixLean runs.
    compare(expected, native(binary, cwd, expr, include, count is None))
    if label == "single":
        compare(expected, native(binary, cwd, expr, explicit=True))
        check_rejections(binary, expected["root"])
    stats = summary(expected, total)
    print(label, json.dumps(stats, sort_keys=True), flush=True)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix", help="pinned Nix executable")
    parser.add_argument("--nixpkgs", type=Path, help="also check Hello on the three systems in the locked source")
    parser.add_argument("--report", type=Path, help="write counts and fingerprints, never store objects")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 6)
    checks = {}
    report = {"nix": nix.version, "sandbox": sys.platform, "cases": checks}
    with snapshot(args.binary) as path:
        binary = executable(path)
        report["nixleanSHA256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        for label, expr, count in synthetic():
            checks[label] = check_case(binary, nix.binary, label, FIXTURES, expr, count)
        if args.nixpkgs:
            pkgs = args.nixpkgs.resolve()
            report["nixpkgs"] = verify_source(nix.binary, pkgs)
            for system in ("aarch64-linux", "x86_64-linux", "aarch64-darwin"):
                label = "hello." + system
                checks[label] = check_case(binary, nix.binary, label, pkgs, hello(system))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"{len(checks)} graphs matched, including every .drv byte, direct reference and output")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, sqlite3.Error) as exc:
        sys.exit(f"graph: {exc}")
