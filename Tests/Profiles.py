"""Audit the CLI profiles and compare isolated entry-point observations."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, ROOT, executable, normalized, observe, run, sandbox, snapshot
from source_oracle import source_sandbox

COMPAT = "--nixpkgs-compat"
READ = "--read-only"
VERSION = "2.18-compat-nixlean-0.1.0"
RELEASE = "nixlean 0.1.0"
CORE = "b95cd173a041baf555b071de6a9df30c45ca350f9c41ab800551ba93918f238d"
BINARY = bytes(range(256)) + b"\x00\xff\xfe"
TEXT = "nixlean fixture λ雪\n".encode()
STRICT = 'builtins.derivationStrict { name = "demo"; system = "x86_64-linux"; builder = "/bin/sh"; }'
CONTEXT = 'let d = ' + STRICT + '; ctx = builtins.substring 0 0 d.out; in '
FETCH = 'let p = <nix/fetchurl.nix>; f = import p; in '
SYSTEMS = ("aarch64-linux", "x86_64-linux", "aarch64-darwin")


def value(x):
    return {"exit": 0, "value": x}


def error(category):
    return {"exit": {"unsupported": 2, "resource": 3}.get(category, 1), "error": category}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def placeholder(name):
    raw = hashlib.sha256(("nix-output:" + name).encode()).digest()
    n = int.from_bytes(raw, "little")
    alphabet = "0123456789abcdfghijklmnpqrsvwxyz"
    return "/" + "".join(alphabet[(n >> (5 * i)) & 31] for i in reversed(range(52)))


def pinned_outcome(proc):
    result = observe(proc, True)
    if proc.exit == 1 and not proc.failure and result.get("failure") == "unclassified":
        for line in proc.err.splitlines():
            if line.startswith("@nix "):
                entry = json.loads(line[5:])
                if entry.get("level") != 0:
                    continue
                raw = ANSI.sub("", entry.get("raw_msg", ""))
                if raw.startswith("unknown hash algorithm "):
                    return error("hash")
                if raw.startswith("file '") and raw.endswith("is not a regular file"):
                    return error("io")
                if raw.startswith("path '") and "is not a valid store path:" in raw:
                    return error("store")
                if raw.startswith("files created by builtins.toFile may not reference derivations"):
                    return error("context")
    return result


def checked_hello(result):
    """Make sure neither JSON encoder has collapsed the record to outPath."""
    if not isinstance(result, dict):
        return False
    drv = result.get("drv", "")
    output = result.get("output", "")
    path = r"/nix/store/[0123456789abcdfghijklmnpqrsvwxyz]{32}-hello-2\.12\.3"
    return (re.fullmatch(path + r"\.drv", drv) and re.fullmatch(path, output)
            and result.get("drvContext") == {drv: {"allOutputs": True}}
            and result.get("outputContext") == {drv: {"outputs": ["out"]}})


class Profiles:
    def __init__(self, binary, cwd, nix):
        self.binary, self.cwd, self.nix = binary, cwd, nix
        self.counts = Counter()
        self.failures = []
        self.pin = None
        self.hello = {}

    def native(self, args, cwd=None, timeout=6, metadata=False):
        cwd = cwd or self.cwd
        # The package smoke mode executes only this file's fixed local inputs.
        if metadata:
            cmd = source_sandbox(self.binary, cwd)
        else:
            cmd = sandbox(self.binary, cwd, "interpreter") if self.nix else [self.binary]
        return run(cmd + args, cwd, timeout)

    def verify(self, name, actual, expected):
        if normalized(actual) != normalized(expected):
            self.failures.append(name)
            # Keep reports free of process output, host paths and Nix source.
            print(name, "observation differs", file=sys.stderr)
        else:
            self.counts[name.split(".")[0]] += 1

    def local(self, name, expr, expected, *flags):
        proc = self.native(["eval", "--json", *flags, "--expr", expr])
        self.verify(name, observe(proc, False), expected)

    def compare(self, name, expr, expected=None, *, flags=(), include=(), files=False, cwd=None, metadata=False):
        cwd = cwd or self.cwd
        timeout = 60 if cwd != self.cwd else 6
        if self.nix:
            from benchmark import NIX_FLAGS
            cmd = sandbox(self.nix.binary, cwd, "nix") + NIX_FLAGS
            cmd += ["--show-trace", "--log-format", "internal-json", "eval", "--no-eval-cache", READ, "--json"]
            if files:
                cmd.append("--impure")
            oracle = pinned_outcome(run(cmd + [*include, "--expr", expr], cwd, timeout))
            if expected is not None and normalized(oracle) != normalized(expected):
                self.verify("oracle." + name, oracle, expected)
                return
            if expected is None and "value" not in oracle:
                self.verify("oracle." + name, oracle, "successful upstream value")
                return
            if name.startswith("derivation."):
                if not checked_hello(oracle["value"]):
                    self.verify("oracle." + name, oracle, "four Hello observations")
                    return
                system = name.split(".")[-1]
                if self.hello.setdefault(system, oracle["value"]) != oracle["value"]:
                    self.verify("oracle." + name, oracle, "same Hello paths via both imports")
                    return
            expected = oracle
        if expected is None:
            raise ValueError(f"{name} needs an oracle")
        proc = self.native(["eval", "--json", *flags, *include, "--expr", expr], cwd, timeout, metadata)
        self.verify(name, observe(proc, False), expected)

    def policy(self):
        version = self.native(["--version"])
        self.verify("policy.version", [version.exit, version.out.strip(), version.err], [0, RELEASE, ""])
        for flag in (COMPAT, READ):
            for command in (["eval", "--engine", "vm"], ["parse"], ["compile"]):
                proc = self.native([*command, flag, "--expr", "42"])
                self.verify(f"policy.{command[0]}-{flag}",
                            [proc.exit, proc.out, proc.err.splitlines()[:1]],
                            [2, "", [flag + " requires the interpreter"]])
        for flags, label in (((), "default"), ((COMPAT,), "compat"), ((READ,), "planning"),
                             ((COMPAT, READ), "both")):
            key = "policy." + label + "-"
            unsupported = error("unsupported")
            self.local(key + "version", "[ __nixVersion builtins.nixVersion ]",
                       value([VERSION, VERSION]) if COMPAT in flags else unsupported, *flags)
            self.local(key + "language", "[ builtins.langVersion __langVersion ]",
                       value([6, 6]) if COMPAT in flags else unsupported, *flags)
            self.local(key + "strict", "builtins.typeOf builtins.derivationStrict",
                       value("lambda") if READ in flags else unsupported, *flags)
            self.local(key + "pure",
                       '[ (builtins ? currentTime) (builtins ? currentSystem) (builtins.getEnv "USER") ]',
                       value([False, False, ""]), *flags)
            self.local(key + "static", "if true then 42 else __currentSystem", error("undefined"), *flags)
        for opt, limit in (("--max-nar-bytes", 268435456), ("--max-derivation-bytes", 33554432)):
            for idx, args in enumerate(([opt, "1"], [READ, opt, str(limit + 1)], [READ, opt, "-1"])):
                proc = self.native(["eval", *args, "--expr", "42"])
                self.verify(f"policy.invalid-{opt}-{idx}", [proc.exit, proc.out, opt in proc.err], [2, "", True])
            self.local("policy.bounded-" + opt, "42", value(42), READ, opt, str(limit))
        self.local("policy.drv-tiny", "(" + STRICT + ").drvPath", error("resource"),
                   READ, "--max-derivation-bytes", "24")
        self.local("policy.drv-lazy", 'if true then 42 else (' + STRICT + ").drvPath", value(42),
                   READ, "--max-derivation-bytes", "0")
        self.local("policy.reserved", "[ (builtins ? nixVersion) (builtins ? derivationStrict) "
                   "(if true then 42 else __langVersion) ]", value([True, True, 42]))
        self.local("policy.uncached", '[ __nixVersion (builtins.typeOf derivationStrict) '
                   '(builtins.compareVersions builtins.nixVersion "2.18") ]',
                   value([VERSION, "lambda", 1]), COMPAT, READ, "--no-globals-cache", "--repeat", "2")
        self.local("policy.host-only", "builtins.nixVersion", error("unsupported"), "--impure")
        self.local("policy.host-explicit", '[ (builtins ? currentTime) (builtins ? currentSystem) '
                   '(builtins.getEnv "USER") ]', value([True, True, "nixlean"]), "--impure", COMPAT, READ)
        self.local("policy.strict-force", STRICT, error("unsupported"), COMPAT)
        self.local("policy.lazy", '(derivation { name = "meta"; }).name', value("meta"))
        self.local("policy.unknown", "if true then 42 else nixVersion", error("undefined"), COMPAT)
        self.local("policy.context-file", CONTEXT + 'builtins.hashFile "sha256" d.out',
                   error("unsupported"), READ)
        self.local("policy.text-object", 'builtins.toFile "a" "txt"', error("unsupported"), COMPAT)
        for primitive in ("hashFile", "hashString"):
            self.local("policy.algorithm-" + primitive,
                       'builtins.' + primitive + ' "sha1" (throw "payload")', error("unsupported"))

    def common(self):
        self.compare("hash.binary", 'builtins.hashFile "sha256" ./binary', value(sha(BINARY)), files=True)
        self.compare("hash.missing", 'builtins.hashFile "sha256" ./absent', error("io"), files=True)
        self.compare("placeholder.out", 'placeholder "out"', value(placeholder("out")))
        self.compare("toFile.context", 'let p = builtins.toFile "a" "héllo"; in '
                     'builtins.getContext p == { ${builtins.unsafeDiscardStringContext p}.path = true; }',
                     value(True), flags=(READ,))
        self.compare("embedded.file",
                     FETCH + '[ (toString p) (builtins.hashString "sha256" (builtins.readFile p)) '
                     '(p == /fetchurl.nix) (builtins.isFunction f) ]',
                     value(["/fetchurl.nix", CORE, False, True]))
        wrapped = 'let p = { __toString = _: { __toString = _: <nix/fetchurl.nix>; }; }; in '
        self.compare("embedded.wrapped-read", wrapped + 'builtins.hashString "sha256" (builtins.readFile p)',
                     value(CORE))
        self.compare("embedded.wrapped-hash", wrapped + 'builtins.hashFile "sha256" p', value(CORE))
        self.compare("embedded.wrapped-import", wrapped + 'builtins.isFunction (import p)', value(True))
        self.compare("embedded.wrapped-stat", wrapped + '[ (builtins.pathExists p) (builtins.readFileType p) ]',
                     value([True, "regular"]))
        self.compare("embedded.override", 'import <nix/fetchurl.nix>', value({"local": True}),
                     files=True, include=("-I", "nix=" + str(self.cwd / "override")))

    def hashes(self):
        for label, payload in (("empty", ""), ("ascii", "abc"), ("multiblock", "a" * 129),
                               ("unicode", "λ雪\n😄")):
            self.compare("hash." + label, 'builtins.hashString "sha256" ' + json.dumps(payload, ensure_ascii=False),
                         value(sha(payload.encode())))
        self.compare("hash.text", '__hashFile "sha256" ./text', value(sha(TEXT)), files=True)
        self.compare("hash.path-string", 'builtins.hashFile "sha256" (toString ./text)', value(sha(TEXT)), files=True)
        self.compare("hash.dir", 'builtins.hashFile "sha256" ./override', error("io"), files=True)
        self.compare("hash.relative", 'builtins.hashFile "sha256" "text"', error("io"), files=True)
        self.compare("hash.discard", CONTEXT + 'let h = builtins.hashString "sha256" (ctx + "abc"); '
                     'in [ h (builtins.getContext h) ]', value([sha(b"abc"), {}]), flags=(READ,))
        self.compare("hash.contextless-file", 'builtins.getContext (builtins.hashFile "sha256" ./binary)',
                     value({}), files=True)
        for primitive in ("hashString", "hashFile"):
            key = "hash." + primitive
            self.compare(key + "-context", CONTEXT + 'builtins.' + primitive + ' (ctx + "sha256") (throw "late")',
                         error("type"), flags=(READ,))
            self.compare(key + "-unknown", 'builtins.' + primitive + ' "wrong" (throw "late")', error("hash"))
            self.compare(key + "-argument", 'builtins.' + primitive + ' "sha256" (throw "arg")', error("throw"))
            self.compare(key + "-type", 'builtins.' + primitive + ' "sha256" 1', error("type"))
        for label, output in (("library", "lib"), ("empty", ""), ("unicode", "λ/path")):
            expr = 'let x = builtins.placeholder ' + json.dumps(output, ensure_ascii=False) + '; '
            self.compare("placeholder." + label, expr + 'in [ x (builtins.getContext x) ]',
                         value([placeholder(output), {}]), flags=(READ,))
        self.compare("placeholder.context", CONTEXT + 'placeholder (ctx + "out")', error("type"), flags=(READ,))
        self.compare("placeholder.type", 'placeholder 1', error("type"))
        self.compare("placeholder.unused", 'if true then 42 else placeholder (throw "unused")', value(42))

    def embedded(self):
        for label, expr in (
            ("text", "builtins.readFile p"),
            ("metadata", '[ (builtins.pathExists p) (builtins.readFileType p) (builtins.typeOf p) '
             '(baseNameOf p) (toString (dirOf p)) ]'),
            ("hash", 'builtins.hashFile "sha256" p'),
            ("function-args", "builtins.functionArgs f"),
            ("find", 'builtins.findFile [] "nix/fetchurl.nix" == p'),
            ("identity", '[ (p == p) (p == toString p) (p == builtins.toPath (toString p)) '
             '(dirOf p == dirOf /fetchurl.nix) (p + "" == p) (p + "" == /fetchurl.nix) ]'),
            ("context", 'let s = "${p}"; in [ s (builtins.getContext s) ]'),
            ("absent", 'builtins.pathExists <nix/not-a-package.nix>'),
        ):
            self.compare("embedded." + label, FETCH + expr, flags=(READ,))
        for mode, extra in (("flat", ""), ("executable", "executable = true;"), ("unpack", "unpack = true;")):
            expr = FETCH + 'let d = f { url = "https://example.invalid/artifact.bin"; ' + extra
            expr += 'hash = "sha256-AE6ck/uonbL4TvPTw9lPUDHb6t/9ZmXCqT03R7BfMxE="; }; '
            expr += 'in { inherit (d) name builder system outputHashMode drvPath outPath; }'
            self.compare("embedded." + mode, expr, flags=(READ,))

    def text_objects(self):
        for label, expr in (
            ("unicode", 'builtins.toFile "a" "héllo"'),
            ("empty", '__toFile "empty" ""'),
            ("suffix", 'builtins.toFile "a.drv" "hello"'),
            ("opaque", CONTEXT + 'builtins.toFile "a" (builtins.unsafeDiscardOutputDependency d.drvPath)'),
            ("nested", 'let a = builtins.toFile "a" "a"; b = builtins.toFile "b" "b"; '
             'in builtins.toFile "both" (b + a + b)'),
        ):
            wrapped = "let p = (" + expr + "); in [ p (builtins.getContext p) ]"
            self.compare("toFile." + label, wrapped, flags=(READ,))
        for label, expr, category in (
            ("name", 'builtins.toFile "" ""', "store"),
            ("slash", 'builtins.toFile "a/b" "x"', "store"),
            ("content-type", 'builtins.toFile "a" 42', "type"),
            ("name-context", CONTEXT + 'builtins.toFile (ctx + "a") ""', "type"),
            ("output", CONTEXT + 'builtins.toFile "a" d.out', "context"),
            ("all", CONTEXT + 'builtins.toFile "a" d.drvPath', "context"),
            ("ordering", 'builtins.toFile "a/b" (throw "early")', "throw"),
        ):
            self.compare("toFile." + label, expr, error(category), flags=(READ,))

    def packages(self, root):
        from benchmark import NIX_FLAGS
        if root.parent != Path("/nix/store") or not (root / "lib/default.nix").is_file():
            raise ValueError("expected the pinned nixpkgs source in /nix/store")
        # Same NAR check as benchmark.check_lib, with the network sandbox applied.
        pin = json.loads((ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
        command = sandbox(self.nix.binary, root, "nix") + NIX_FLAGS
        check = run(command + ["hash", "path", "--type", "sha256", "--sri", str(root)], root, 180)
        if check.failure or check.exit or check.out.strip() != pin["narHash"]:
            raise ValueError("could not verify the nixpkgs NAR against flake.lock")
        self.pin = {"rev": pin["rev"], "narHash": pin["narHash"]}
        self.compare("language.dialect", "[ __langVersion builtins.langVersion ]",
                     value([6, 6]), flags=(COMPAT,))
        for entry, label in (("<nixpkgs>", "lookup"), ("./default.nix", "default")):
            include = ("-I", "nixpkgs=" + str(root)) if label == "lookup" else ()
            for system in SYSTEMS:
                expr = 'let pkgs = import ' + entry + ' { system = "' + system + '"; overlays = []; config = {}; }; '
                expr += 'h = pkgs.hello; in { inherit (h) pname version name system outputs outputName type; '
                expr += 'inherit (h.meta) description homepage; }'
                if system == SYSTEMS[0]:
                    for opts, mode in (([], "default"), ([READ], "planning")):
                        p = self.native(["eval", *opts, "--root", str(root), *include, "--json", "--expr", expr], root)
                        self.verify("policy.gate-" + label + "-" + mode,
                                    [observe(p, False), "builtins.nixVersion" in p.err], [error("unsupported"), True])
                self.compare(f"hello.{label}-{system}", expr, cwd=root, files=True,
                             flags=(COMPAT, "--root", str(root)), include=include)
                # An attrset with a literal outPath key is coerced to one string
                # during JSON generation, which would hide the drv and contexts.
                expr = 'let pkgs = import ' + entry + ' { system = "' + system + '"; overlays = []; config = {}; }; '
                expr += 'h = pkgs.hello; in { drv = h.drvPath; output = h.outPath; '
                expr += 'drvContext = builtins.getContext h.drvPath; outputContext = builtins.getContext h.outPath; }'
                flags = (COMPAT, READ, "--root", str(root), "--max-cells", "5000000",
                         "--fuel", "9000000", "--max-depth", "2048")
                if label == "lookup":
                    flags += ("--impure",)
                self.compare(f"derivation.{label}.{system}", expr, cwd=root, files=True,
                             flags=flags, include=include, metadata=True)
        expr = 'let pkgs = import <nixpkgs> { system = "x86_64-linux"; config = {}; overlays = []; }; '
        expr += 'in (pkgs.closureInfo { rootPaths = [ pkgs.hello ]; }).drvPath'
        self.compare("language.closure-info", expr, cwd=root, files=True, metadata=True,
                     flags=(COMPAT, READ, "--impure", "--root", str(root), "--max-cells", "5000000",
                            "--fuel", "9000000", "--max-depth", "2048"),
                     include=("-I", "nixpkgs=" + str(root)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    parser.add_argument("--smoke", action="store_true", help="local package checks without an upstream executable")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if not args.smoke and args.nixpkgs is None:
        parser.error("full comparisons require --nixpkgs or NIXLEAN_NIXPKGS")
    nix = None if args.smoke else Engine("nix", args.nix, 6)
    with tempfile.TemporaryDirectory(prefix="nixlean-profile-") as tmp, snapshot(args.binary) as binary:
        cwd = Path(tmp).resolve()
        (cwd / "binary").write_bytes(BINARY)
        (cwd / "text").write_bytes(TEXT)
        (cwd / "override").mkdir()
        (cwd / "override/fetchurl.nix").write_text("{ local = true; }\n")
        suite = Profiles(executable(binary), cwd, nix)
        suite.policy()
        suite.common()
        if nix:
            suite.hashes()
            suite.embedded()
            suite.text_objects()
            suite.packages(args.nixpkgs.resolve())
        report = {"mode": "smoke" if args.smoke else "full", "nix": nix.version if nix else None,
                  "nixlean_sha256": sha(binary.read_bytes()), "nixpkgs": suite.pin,
                  "checks": suite.counts, "failures": suite.failures, "oracleHello": suite.hello}
    print(normalized(report))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    return int(bool(suite.failures))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, RuntimeError, OSError) as exc:
        sys.exit(f"profiles: {exc}")
