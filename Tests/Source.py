"""Compare synthetic NAR bytes, read-only path values and Nix contexts."""
import argparse
import base64
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, FIXTURES, ROOT, limits, normalized, observe, run, sandbox, snapshot
from source_oracle import source_sandbox
from Description import nix32


TIMEOUT = 6


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def manifest(root, path):
    """Provide explicit metadata through a test-only in-memory capability."""
    relative = "/input/" + path.relative_to(root).as_posix()
    mode = path.lstat().st_mode
    node = {"path": relative, "executable": False, "bytes": [], "names": []}
    if stat.S_ISREG(mode):
        yield dict(node, kind="regular", executable=bool(mode & stat.S_IXUSR),
                   bytes=list(path.read_bytes()))
    elif stat.S_ISLNK(mode):
        yield dict(node, kind="symlink", bytes=list(os.readlink(os.fsencode(path))))
    elif stat.S_ISDIR(mode):
        # The encoder must impose its own byte order on directory names.
        names = sorted(os.listdir(path), reverse=True)
        yield dict(node, kind="directory", names=names)
        for name in names:
            yield from manifest(root, path / name)
    else:
        raise ValueError("unexpected fixture type")


def pack(nix, cwd, name):
    """nix_oracle.run decodes stdout as UTF-8. Capture binary output here."""
    command = sandbox(nix.binary, cwd, "nix") + [
        "--extra-experimental-features", "nix-command flakes", "--store", "dummy://",
        "--offline", "nar", "pack", "./" + name,
    ]
    env = {
        "HOME": str(FIXTURES), "TMPDIR": str(FIXTURES), "USER": "nixlean", "LOGNAME": "nixlean",
        "NIX_STATE_DIR": str(FIXTURES), "NIX_CONF_DIR": str(FIXTURES),
        "NIX_USER_CONF_FILES": "/dev/null", "NIX_PATH": "",
        "PATH": "/usr/bin:/bin", "LC_ALL": "C", "TZ": "UTC", "NO_COLOR": "1",
    }
    packed = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True,
                            timeout=TIMEOUT, env=env, preexec_fn=lambda: limits(TIMEOUT))
    require(packed.returncode == 0 and 0 < len(packed.stdout) < 65536, f"nar pack failed for {name}")
    return packed.stdout


def expr(name):
    return f'let s = "${{./{name}}}"; in [ s (builtins.getContext s) ]'


def cli(binary, cwd, expression, read_only=True, flags=(), timeout=TIMEOUT):
    # Expose both the permitted subtree and a sibling fixture to the sandbox.
    # Only the subtree is passed to NixLean as its read root.
    command = source_sandbox(binary, cwd.parent)
    if sys.platform.startswith("linux"):
        command[command.index("--chdir") + 1] = str(cwd)
    command += ["eval", "--root", str(cwd), "--json"]
    if read_only:
        command.append("--read-only")
    command += [*flags, "--expr", expression]
    proc = run(command, cwd, timeout)
    return observe(proc, False), proc


def cases(root):
    path = root / "payload"
    path.write_bytes(b"abc")
    for mode in (0o644, 0o655, 0o700, 0o755, 0o600):
        path.chmod(mode)
        yield "payload", oct(mode)
    for size in (*range(10), 127, 128, 255, 256, 257):
        (root / "binary").write_bytes(bytes(i % 256 for i in range(size)))
        yield "binary", str(size)
    (root / "empty").mkdir()
    yield "empty", "directory"
    link = root / "link"
    for target in ("payload", "dangling", "line\nbreak\n", "line\nbreak", "linebreak"):
        link.symlink_to(target)
        yield "link", repr(target)
        link.unlink()
    os.symlink(b"invalid-\xff", os.fsencode(link))
    yield "link", "non-UTF-8"
    tree = root / "tree"
    tree.mkdir()
    (tree / "z").write_bytes(bytes([0, 255, 0, 127, 128]))
    (tree / "nested").mkdir()
    (tree / "nested" / "empty directory").mkdir()
    (tree / "nested" / "app").write_bytes(b"abc")
    (tree / "nested" / "app").chmod(0o710)
    (tree / "a").symlink_to("nested/app")
    (tree / "λ").write_text("☃", encoding="utf-8")
    (tree / "file.drv").write_bytes(b"ordinary directory child")
    yield "tree", "mixed"
    (tree / "nested" / "app").chmod(0o610)
    yield "tree", "nested permission edit"
    (tree / "nested" / "app").write_bytes(b"abd")
    yield "tree", "nested byte edit"
    (tree / "z").unlink()
    yield "tree", "child removal"
    deep = root / "deep"
    deep.mkdir()
    for _ in range(63):
        deep = deep / "d"
        deep.mkdir()
    yield "deep", "last allowed level"
    (deep / "too-deep").mkdir()


def batch_checks(nix, binary, root):
    # Span both the argument count and string budget on the local stat API.
    tree = root / "batch"
    tree.mkdir()
    for i in range(517):
        folder = tree / str(i % 3)
        folder.mkdir(exist_ok=True)
        path = folder / (f"-field {i}\nλ " + "x" * 140)
        path.write_bytes(bytes([i % 256]))
        path.chmod([0o700, 0o644, 0o655, 0o610][i % 4])
    (tree / "dangling").symlink_to("missing")
    for expression in (expr("batch"), 'builtins.path { path = ./batch; filter = n: _: true; }'):
        want, oracle = nix.eval(expression, root, impure=True, read_only=True)
        require(not oracle.failure and want["exit"] == 0, "batched source oracle failed")
        for flags in [(), ("--no-batch-stat",), ("--no-metadata-helper",), ("--no-batch-stat", "--no-metadata-helper")]:
            obs, proc = cli(binary, root, expression, flags=flags, timeout=30)
            require(not proc.failure and obs == want, f"source modes mismatch with {flags}")
    # One query per link and per batch, on both sides of the helper's start.
    links = root / "links"
    links.mkdir()
    for i in range(24):
        (links / f"link {i}").symlink_to(f"target λ {i}" if i % 2 else "../outside")
        (links / f"run {i}").write_bytes(bytes([i]))
        (links / f"run {i}").chmod(0o755 if i % 3 else 0o644)
    each = "map (n: let p = builtins.path { path = ./links + \"/${n}\"; name = \"n\"; }; in \"${p}\") "
    each += "(builtins.genList (i: \"run ${toString i}\") 24)"
    for expression in (expr("links"), each):
        want, oracle = nix.eval(expression, root, impure=True, read_only=True)
        require(not oracle.failure and want["exit"] == 0, "link source oracle failed")
        for flags in [(), ("--no-metadata-helper",)]:
            obs, proc = cli(binary, root, expression, flags=flags, timeout=30)
            require(not proc.failure and obs == want, f"link sources mismatch with {flags}")
    for name in ("payload", "link", "tree"):
        expected = len(pack(nix, root, name))
        want, _ = nix.eval(expr(name), root, impure=True, read_only=True)
        for limit in [0, expected - 1, expected, 268435456]:
            obs, _ = cli(binary, root, expr(name), flags=("--max-nar-bytes", str(limit)))
            require(obs == (want if limit >= expected else {"exit": 3, "error": "resource"}),
                    f"archive boundary {name} {limit}")
    print("Batched modes, individual modes and 12 exact archive limit cases passed")


def negative_checks(nix, binary, root):
    (root / "file.drv").write_bytes(b"ordinary source")
    (root / ".-invalid").write_bytes(b"invalid store name")
    for name in ("missing", "file.drv", ".-invalid", "deep"):
        obs, proc = nix.eval(expr(name), root, impure=True, read_only=True)
        require(not proc.failure and obs["exit"] == 1, f"upstream accepted {name}")
    if not binary:
        return
    outside = root.parent / "outside"
    outside.mkdir()
    (outside / "payload").write_bytes(b"outside source")
    (root / "redirect").symlink_to("../outside", target_is_directory=True)
    (root / "badcase").mkdir()
    (root / "badcase" / "x~nix~case~hack~1").write_bytes(b"ambiguous")
    with (root / "oversized").open("wb") as file:
        file.truncate(16 * 1024 * 1024 + 1)
    os.mkfifo(root / "pipe")
    for name, category, code, message in (
        ("missing", "io", 1, "missing source"),
        ("file.drv", "io", 1, ".drv"),
        (".-invalid", "io", 1, "invalid store path name"),
        ("../outside/payload", "io", 1, "outside the read root"),
        ("redirect/payload", "io", 1, "symlink escapes the read root"),
        ("badcase", "unsupported", 2, "case-hack"),
        ("pipe", "unsupported", 2, "unsupported source type"),
        ("oversized", "resource", 3, "byte limit"),
        ("deep", "resource", 3, "depth limit"),
    ):
        obs, proc = cli(binary, root, expr(name))
        require(obs == {"exit": code, "error": category} and message in proc.err and not proc.out,
                f"expected source diagnostic for {name}, got {obs!r}")
    obs, _ = cli(binary, root, expr("payload"), read_only=False)
    require(obs == {"exit": 2, "error": "unsupported"}, f"missing flag gave {obs!r}")
    obs, _ = cli(binary, root, 'if true then 42 else ' + expr("missing"))
    require(obs == {"exit": 0, "value": 42}, "unused source was read")


def source_objects(root):
    (root / "content").write_bytes(b"\x00abc\n\xff")
    (root / "content").chmod(0o710)
    (root / "alias").symlink_to("content")
    (root / "broken").symlink_to("missing")
    (root / "shortcut").symlink_to("tree", target_is_directory=True)
    excluded = root / "excluded"
    excluded.mkdir()
    os.mkfifo(excluded / "pipe")
    (excluded / "kept").write_bytes(b"abc")
    with (excluded / "large").open("wb") as file:
        file.truncate(16 * 1024 * 1024 + 1)
    (excluded / "skip").mkdir()
    (excluded / "skip" / "unreachable~nix~case~hack~1").write_bytes(b"hidden")


def source_values(nix, root):
    nar = hashlib.sha256(pack(nix, root, "content")).digest()
    flat = hashlib.sha256((root / "content").read_bytes()).digest()
    empty = hashlib.sha256(pack(nix, root, "empty")).hexdigest()

    def path(fields):
        return "builtins.path { " + fields + " }"

    for fields in (
        "path = ./content;", 'path = ./content; name = "";',
        'path = ./content; name = "renamed";', 'path = ./.-invalid; name = "valid";',
        'path = ./file.drv;', 'path = ./content; name = "result.drv";',
        'path = ./alias;', 'path = ./broken/../content;', 'path = toString ./content;',
        'path = { outPath = ./content; };', 'path = { __toString = self: ./content; };',
        'path = <nix/fetchurl.nix>;', 'path = { __toString = self: <nix/fetchurl.nix>; };',
        'path = builtins.appendContext (toString ./content) (builtins.getContext "${./content}");',
        'path = ./content; filter = x: y: throw "unused";',
        'path = ./content; recursive = false; filter = x: y: throw "unused";',
        'path = ./tree; name = "source";',
        'path = ./tree; filter = { __functor = self: x: y: false; };',
        f'path = ./tree; sha256 = "{empty}"; filter = x: y: false;',
        'path = ./shortcut; filter = x: y: builtins.trace x true;',
        'path = ./excluded; filter = x: y: builtins.trace y (baseNameOf x == "kept");',
    ):
        yield path(fields)
    for method, digest in (("true", nar), ("false", flat)):
        b64 = base64.b64encode(digest).decode("ascii")
        for spelling in (digest.hex(), "sha256:" + digest.hex(), nix32(digest), b64, "sha256-" + b64):
            yield path(f'path = ./alias; recursive = {method}; sha256 = "{spelling}";')
    for predicate in (
        "true", "false", 'y != "directory"', 'y == "symlink"',
        'x == (toString ./tree + "/file.drv")', 'y == "regular" && baseNameOf x != "app"',
        'builtins.trace ((baseNameOf x) + "=" + y) true',
        'if baseNameOf x == "app" then throw "excluded subtree" else y != "directory"',
    ):
        yield path("path = ./tree; filter = x: y: " + predicate + ";")
        yield f"builtins.filterSource (x: y: {predicate}) ./tree"
    yield 'builtins.filterSource (x: y: builtins.trace x true) ./shortcut'
    yield 'builtins.filterSource (x: y: throw "unused") ./alias'
    yield 'builtins.filterSource { __functor = self: x: y: false; } ./tree'
    yield 'builtins.filterSource (x: y: builtins.trace y (baseNameOf x == "kept")) ./excluded'


def source_errors():
    # Optional raw_msg fragments pin upstream categories outside the shared
    # classifier. Never match source excerpts or other diagnostic frames.
    yield 'builtins.path {}', "missing", "missing required 'path' attribute"
    yield 'builtins.path { path = ./tree; recursive = false; }', "io", "not a regular file"
    yield 'builtins.path { path = ./content; other = throw "unused"; }', "store", "unsupported argument"
    yield 'builtins.path { path = ./content; name = "a b"; }', "store", "not a valid store path"
    yield 'builtins.path { path = ./content; sha256 = "bad"; }', "store", "wrong length"
    yield 'builtins.path { path = ./content; sha256 = ""; }', "store", "store path mismatch"
    yield ('builtins.path { path = ./tree; filter = x: y: abort "unused"; '
           'name = "bad/name"; sha256 = ""; }'), "store", "not a valid store path"
    for fields, category in (
        ('path = ./tree; filter = x: y: abort "first"; name = "bad/name";', "abort"),
        ('path = ./missing; name = "bad/name";', "io"),
        ('path = ./broken;', "io"), ('path = "relative";', "io"), ('path = null;', "type"),
        ('path = ./content; recursive = 1;', "type"),
        ('path = ./content; name = builtins.toFile "a" "body";', "type"),
        ('path = ./content; filter = false;', "type"),
        ('path = ./tree; filter = x: y: 1;', "type"),
        ('path = ./tree; filter = x: y: builtins.trace y (throw "stop");', "throw"),
        ('path = throw "path"; name = abort "name";', "abort"),
        ('path = throw "path"; filter = abort "filter";', "throw"),
        ('path = ./tree; recursive = abort "recursive"; sha256 = throw "hash";', "abort"),
        ('path = ./tree; sha256 = throw "hash"; recursive = abort "recursive";', "throw"),
    ):
        yield "builtins.path { " + fields + " }", category, None
    yield 'builtins.filterSource (throw "filter") (abort "path")', "abort", None
    yield 'builtins.filterSource (x: y: 1) ./tree', "type", None
    yield 'builtins.filterSource (x: y: throw "filter") ./tree', "throw", None
    yield 'builtins.filterSource false ./broken', "type", None


def check_builtins(nix, binary, root):
    source_objects(root)
    values = list(source_values(nix, root))
    for start in range(0, len(values), 6):
        batch = values[start:start + 6]
        source = "[ " + " ".join(
            f"(let s = {expression}; in [ s (builtins.getContext s) ])" for expression in batch) + " ]"
        oracle, _ = nix.eval(source, root, impure=True, read_only=True)
        actual, _ = cli(binary, root, source)
        require(oracle["exit"] == 0 and len(oracle.get("value", [])) == len(batch),
                f"upstream source batch failed at {start}")
        require(normalized(actual) == normalized(oracle), f"source batch disagrees at {start}")
        for path, context in oracle["value"]:
            require(context == {path: {"path": True}}, "expected opaque source context")
    errors = list(source_errors())
    for expression, category, fragment in errors:
        oracle, proc = nix.eval(expression, root, impure=True, read_only=True)
        actual, _ = cli(binary, root, expression)
        require(oracle["exit"] == 1 and not proc.failure, f"upstream accepted {expression}")
        if fragment:
            frames = [json.loads(line[5:]) for line in proc.err.splitlines() if line.startswith("@nix ")]
            messages = [ANSI.sub("", frame["raw_msg"]) for frame in frames
                        if frame.get("level") == 0 and "raw_msg" in frame]
            require(messages and fragment in messages[-1], f"wrong upstream error for {expression}")
        else:
            require(oracle.get("error") == category, f"unexpected upstream error for {expression}")
        want = {"exit": 1, "error": category}
        if "trace" in oracle:
            want["trace"] = oracle["trace"]
        require(normalized(actual) == normalized(want), f"source error disagrees for {expression}")
    for expression, read_only, category in (
        ("builtins.path { path = ./content; }", False, "unsupported"),
        ("builtins.filterSource (x: y: true) ./content", False, "unsupported"),
        ("builtins.path { path = ./redirect; }", True, "io"),
        ("builtins.filterSource (x: y: false) ../outside", True, "io"),
        ('builtins.path { path = "${./content}"; }', True, "unsupported"),
        ("builtins.path { path = ./oversized; recursive = false; }", True, "resource"),
    ):
        actual, _ = cli(binary, root, expression, read_only)
        require(actual.get("error") == category, f"source capability failure for {expression}")
    print(f"{len(values)} source builtin values and contexts, {len(errors)} errors and 6 access checks passed")


def check(nix, binary, root):
    observed, requests, expected = {}, [], []
    for name, label in cases(root):
        key = (name, label)
        entries = list(manifest(root, root / name))
        requests.append({"path": entries[0]["path"], "entries": entries})
        archive = pack(nix, root, name)
        obs, _ = nix.eval(expr(name), root, impure=True, read_only=True)
        require(obs["exit"] == 0 and "value" in obs, f"upstream failure at {key!r}")
        path, context = obs["value"]
        require(context == {path: {"path": True}}, f"wrong source context at {key!r}")
        observed[key] = path
        expected.append((key, archive, path))
        if binary:
            result, _ = cli(binary, root, expr(name))
            require(normalized(result) == normalized(obs), f"CLI difference at {key!r}: {result!r}")
    modes = [value for (name, _), value in observed.items() if name == "payload"]
    require(modes[0] == modes[1] == modes[4] != modes[2] == modes[3], "owner execute observation")
    for name, count in (("link", 6), ("tree", 4), ("binary", 15)):
        values = {value for (kind, _), value in observed.items() if kind == name}
        require(len(values) == count, f"unexpected repeated oracle path for {name}")
    negative_checks(nix, binary, root)

    # No host paths in the manifest. Each record describes an isolated virtual tree.
    lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                           "Tests/Source.lean", "--manifest"], cwd=ROOT, timeout=90,
                          input=json.dumps(requests), capture_output=True, text=True)
    if lean.returncode:
        # Lean sends elaboration errors to stdout. Only bounded diagnostics
        # from this fixed, synthetic manifest are suitable for CI logs.
        raise ValueError(f"Lean source tests exited {lean.returncode}: " + (lean.stderr or lean.stdout)[:1024])
    results = json.loads(lean.stdout)
    require(len(results) == len(expected), "manifest result count")
    for (key, archive, path), got in zip(expected, results):
        require(bytes(got["bytes"]) == archive, f"archive mismatch at {key!r}")
        require(got["path"] == path, f"source path mismatch at {key!r}")
    extra = ", CLI contexts and access checks" if binary else ""
    print(f"{nix.version}: {len(results)} exact NARs and read-only source paths{extra} passed")
    if binary:
        check_builtins(nix, binary, root)
        batch_checks(nix, binary, root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--archive-only", action="store_true", help="omit the native CLI checks")
    args = parser.parse_args()
    # The default native build omits proof-only imports of Tests/Source.lean.
    subprocess.run(["lake", "build", "NixLean.Proofs.SourceArchive"], cwd=ROOT, timeout=180, check=True)
    nix = Engine("nix", args.nix, TIMEOUT)
    with tempfile.TemporaryDirectory(prefix="nixlean-source-") as directory:
        root = Path(directory).resolve() / "input"
        root.mkdir()
        with (nullcontext(None) if args.archive_only else snapshot(args.binary)) as binary:
            check(nix, binary, root)


if __name__ == "__main__":
    main()
