"""Cross-check masked derivation descriptions against Nix's read-only paths."""
import argparse
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, FIXTURES, ROOT, normalized, observe, run, sandbox, snapshot
from source_oracle import source_sandbox

WIDTH = {"sha256": 32, "sha512": 64, "sha1": 20, "md5": 16}
EXTRA_ALGOS = ("sha512", "sha1", "md5")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def check_path(observed, suffix, kind, fingerprint):
    """Check a path supplied by Nix. Do not construct or install a path."""
    match = re.fullmatch(r"/nix/store/([0-9a-z]{32})-(.+)", observed)
    require(match and match[2] == suffix, f"unexpected {kind} name")
    payload = f"{kind}:sha256:{fingerprint}:/nix/store:{suffix}"
    compact = bytearray(20)
    for i, b in enumerate(hashlib.sha256(payload.encode("utf-8")).digest()):
        compact[i % 20] ^= b
    n = int.from_bytes(compact, "little")
    alphabet = "0123456789abcdfghijklmnpqrsvwxyz"
    encoded = "".join(alphabet[(n >> (5 * i)) & 31] for i in reversed(range(32)))
    require(encoded == match[1], f"{kind} fingerprint differs from pinned Nix")


def literal(text):
    # Nix's derivation format has no escaping of dollar signs or backspaces.
    substitutions = {'"': '\\"', '\\': '\\\\', '\n': '\\n', '\r': '\\r', '\t': '\\t'}
    return '"' + "".join(substitutions.get(ch, ch) for ch in text) + '"'


def serialize(value):
    if isinstance(value, list):
        return "[" + ",".join(map(serialize, value)) + "]"
    if isinstance(value, tuple):
        return "(" + ",".join(map(serialize, value)) + ")"
    return literal(value)


def aterm(d, output_paths, producers):
    env = dict(d["env"])
    outputs = []
    tag = fingerprint = ""
    if "fixedOutput" in d:
        f = d["fixedOutput"]
        tag = ("r:" if f["method"] == "nar" else "") + f["algorithm"]
        fingerprint = f["hash"]
    for name in d["outputs"]:
        env[name] = output_paths.get(name, "")
        outputs.append((name, env[name], tag, fingerprint))
    raw = (outputs, sorted(producers.items()), d["inputSrcs"],
           d["system"], d["builder"], d["args"], sorted(env.items()))
    return "Derive" + serialize(raw)


def verify(d, observed, hashes):
    require(d["schema"] == "nixlean.derivation-description.v1", "unknown schema")
    fixed = d.get("fixedOutput")
    require(d["addressing"] == ("fixed-output" if fixed else "input-addressed"), "unexpected addressing")
    require(d["outputs"] == sorted(set(observed) - {"drvPath"}), "unexpected output names")
    require(all(d["env"][k] == "" for k in d["outputs"]), "unmasked output")
    require(d["inputSrcs"] == sorted(set(d["inputSrcs"])), "noncanonical sources")
    producers = d["inputDrvs"]
    require(all(v == sorted(set(v)) and v for v in producers.values()), "noncanonical input outputs")
    require(d["references"] == sorted(set(d["inputSrcs"]) | producers.keys()), "wrong reference union")
    require(d["maskedATerm"] == aterm(d, {}, producers), "masked ATerm differs from its fields")
    if d["structuredAttrs"]:
        attrs = json.loads(d["env"]["__json"])
        require(isinstance(attrs, dict) and attrs.get("name") == d["name"], "structured attributes")
        require(set(d["env"]) == {"__json"} | set(d["outputs"]), "structured environment")

    # For input-addressed producers, Nix fingerprints the consumer's outputs
    # after substituting recursive producer hashes for derivation paths.
    modulo = {}
    for path, names in producers.items():
        key = hashes[path]
        modulo[key] = sorted(set(modulo.get(key, ())) | set(names))
    masked = aterm(d, {}, modulo) if producers else d["maskedATerm"]
    if fixed:
        require(d["outputs"] == ["out"] and fixed["method"] in ("flat", "nar"), "unexpected fixed output")
        algorithm = fixed["algorithm"]
        require(algorithm in WIDTH and len(fixed["hash"]) == 2 * WIDTH[algorithm]
                and re.fullmatch("[0-9a-f]+", fixed["hash"]), "noncanonical fixed digest")
        fp = fixed["hash"]
        method = ("r:" if fixed["method"] == "nar" else "") + algorithm
        if method == "r:sha256":
            check_path(observed["out"], d["name"], "source", fp)
        else:
            check_path(observed["out"], d["name"], "output:out", digest("fixed:out:" + method + ":" + fp + ":"))
    else:
        for name in d["outputs"]:
            suffix = d["name"] if name == "out" else d["name"] + "-" + name
            check_path(observed[name], suffix, "output:" + name, digest(masked))
    # The .drv fingerprint uses the unmasked term, actual output paths and
    # original direct references. All these paths came from the live oracle.
    full = aterm(d, observed, producers)
    kind = ":".join(["text"] + d["references"])
    check_path(observed["drvPath"], d["name"] + ".drv", kind, digest(full))
    if fixed:
        hashes[observed["drvPath"]] = digest("fixed:out:" + method + ":" + fp + ":" + observed["out"])
    else:
        hashes[observed["drvPath"]] = digest(aterm(d, observed, modulo))


BASE = '{ name = "demo"; system = "x86_64-linux"; builder = "/bin/sh"; }'


def attrs(fields):
    return "(" + BASE + " // { " + fields + " })"


def nix32(raw):
    digits = "0123456789abcdfghijklmnpqrsvwxyz"
    n = int.from_bytes(raw, "little")
    size = (len(raw) * 8 + 4) // 5
    return "".join(digits[(n >> (5 * i)) & 31] for i in reversed(range(size)))


FIXTURE = b"nixlean fixed-output fixture\n"
PAYLOAD = hashlib.sha256(FIXTURE).digest()
HEX = PAYLOAD.hex()
NIX32 = nix32(PAYLOAD)
B64 = base64.b64encode(PAYLOAD).decode("ascii")
SRI = "sha256-" + B64


def fixed_attrs(value, algorithm=None, mode=None, extra=""):
    fields = [("outputHash", value), ("outputHashAlgo", algorithm), ("outputHashMode", mode)]
    return attrs(extra + "".join(f"{key} = {json.dumps(v)}; " for key, v in fields if v is not None))


def declarations(algo):
    # These are data fixtures for Nix compatibility. No builder runs and no
    # file contents or downloads are accepted on the strength of the digest.
    raw = hashlib.new(algo, FIXTURE, usedforsecurity=False).digest()
    b64 = base64.b64encode(raw).decode("ascii")
    return raw.hex(), nix32(raw), b64, algo + "-" + b64


def fixed_cases():
    for method in (None, "flat", "recursive", "nar"):
        for label, value, hint in (
            ("sri", SRI, None),
            ("hex", HEX, "sha256"),
            ("nix32", NIX32, "sha256"),
            ("base64", B64, "sha256"),
        ):
            yield f"{method or 'default'}-{label}", fixed_attrs(value, hint, method)
    for label, raw in (("hex", HEX), ("caps", HEX.upper()), ("b64", B64), ("nix32", NIX32)):
        yield "tagged-" + label, fixed_attrs("sha256:" + raw)
    for label, value in (("unpadded", SRI.rstrip("=")), ("newline", SRI[:11] + "\n" + SRI[11:]),
                         ("padding", SRI + "extra")):
        yield "sri-" + label, fixed_attrs(value)
    yield "empty", fixed_attrs("", "sha256")
    yield "empty-nar", fixed_attrs("", "sha256", "recursive")
    yield "explicit", fixed_attrs(SRI, "sha256")
    yield "unrecognized-hint", fixed_attrs(SRI, "unknown")
    yield "empty-hint", fixed_attrs(SRI, "")
    yield "structured", fixed_attrs(SRI, mode="nar", extra="__structuredAttrs = true;")
    yield "structured-empty", fixed_attrs("", "sha256", "flat", "__structuredAttrs = true;")
    yield "structured-extra", fixed_attrs(HEX, "sha256", "recursive", "__structuredAttrs = true; x = [ 1 true ];")
    yield "null-hint", attrs(f'outputHash = "{SRI}"; outputHashAlgo = null; __ignoreNulls = true;')
    yield "coerced", attrs(f'outputHash = {{ outPath = "{SRI}"; }};')
    yield "trace", attrs('outputHash = builtins.trace "hash" "' + SRI + '"; outputHashMode = builtins.trace "mode" "flat";')
    yield "outputs", fixed_attrs(SRI, mode="recursive", extra='outputs = [ "out" ]; out = "old";')
    yield "alternate-builder", fixed_attrs(SRI, mode="flat", extra='builder = "/alternate";')
    for raw in (b"", b"demo", b"letters", bytes(range(256))):
        digest_bytes = hashlib.sha256(raw).digest()
        yield f"bits-{len(raw)}", fixed_attrs(nix32(digest_bytes), "sha256")
    for algo in EXTRA_ALGOS:
        hexd, encoded, b64, sri = declarations(algo)
        for mode in ("flat", "recursive", "nar"):
            for label, digest_text, hint in (
                ("sri", sri, None), ("hex", hexd, algo), ("nix32", encoded, algo), ("base64", b64, algo),
            ):
                yield f"{algo}-{mode}-{label}", fixed_attrs(digest_text, hint, mode)
        for label, raw in (("hex", hexd.upper()), ("b64", b64), ("nix32", encoded)):
            yield f"{algo}-tagged-{label}", fixed_attrs(algo + ":" + raw)
        yield algo + "-default", fixed_attrs(sri)
        yield algo + "-unpadded", fixed_attrs(sri.rstrip("="))
        yield algo + "-empty", fixed_attrs("", algo, "recursive")
        yield algo + "-structured", fixed_attrs(sri, algo, "nar", "__structuredAttrs = true;")


def fixed_invalid():
    for label, value, hint in (
        ("short", "abc", "sha256"),
        ("wrong-hex", "?" * 64, "sha256"),
        ("wrong-nix32", "e" * 52, "sha256"),
        ("high-bits", "2" + NIX32[1:], "sha256"),
        ("wrong-base64", "?" * 44, "sha256"),
        ("short-raw-b64", B64[:-1], "sha256"),
        ("wrong-sri", "sha256-?", None),
        ("short-sri", "sha256-abc", None),
        ("sri-hex", "sha256-" + HEX, None),
        ("sri-prefix", "SHA256-" + B64, None),
        ("unknown", "unknown:" + HEX, None),
        ("conflict", SRI, "sha1"),
        ("missing-type", HEX, None),
        ("empty-type", HEX, ""),
        ("empty", "", None),
    ):
        yield label, fixed_attrs(value, hint), "derivation"
    yield "mode", fixed_attrs(SRI, mode="bad-mode"), "derivation"
    yield "mode-before-outputs", fixed_attrs(SRI, mode="bad", extra='outputs = abort "late";'), "derivation"
    yield "outputs-first", fixed_attrs("bad", extra='outputs = [ "doc" ];'), "derivation"
    yield "many-outputs", fixed_attrs(SRI, extra='outputs = [ "out" "doc" ];'), "derivation"
    yield "hash-after-fields", fixed_attrs("bad", extra='z = throw "early";'), "throw"
    yield "missing-before-hash", fixed_attrs("bad", extra='builder = "";'), "missing"
    for field in ("outputHash", "outputHashAlgo", "outputHashMode"):
        yield "structured-" + field, attrs("__structuredAttrs = true; " + field + " = 42;"), "type"
    for algo in EXTRA_ALGOS:
        hexd, encoded, b64, sri = declarations(algo)
        for label, raw, hint in (
            ("length", hexd[:-2], algo), ("hex", "!" + hexd[1:], algo),
            ("bare", hexd, None), ("raw64", b64.rstrip("="), algo),
            ("nix32", "e" + encoded[1:], algo), ("b64", "!" + b64[1:], algo),
            ("sri", sri[:-4], None), ("conflict", sri, "sha256"), ("reverse-conflict", SRI, algo),
        ):
            yield f"{algo}-{label}", fixed_attrs(raw, hint), "derivation"
        if WIDTH[algo] * 8 % 5:
            yield algo + "-high-bits", fixed_attrs("z" + encoded[1:], algo), "derivation"


def valid():
    yield "basic", BASE
    yield "algorithm-only", attrs('outputHashAlgo = "sha256";')
    yield "mode-only", attrs('outputHashMode = "recursive";')
    yield "null-hash", attrs('outputHash = null; __ignoreNulls = true;')
    yield "expression", 'let build = n: { name = "p-${toString n}"; system = "test"; builder = "b"; }; in build (6 * 7)'
    yield "multi", attrs('outputs = [ "lib" "out" "doc" ];')
    yield "placeholder", attrs('args = [ (placeholder "out") ];')
    yield "placeholder-multi", attrs('outputs = [ "lib" "out" ]; target = "${placeholder "lib"}/bin";')
    yield "placeholder-structured", attrs('__structuredAttrs = true; target = builtins.placeholder "out";')
    yield "no-out", attrs('outputs = [ "lib" "dev" ];')
    yield "tokens", attrs('outputs = "doc out\\tlib\\ndev\\r";')
    yield "outputs-number", attrs('outputs = 42;')
    yield "outputs-mixed", attrs('outputs = [ "dev lib" "out" "" ];')
    yield "overwritten", attrs('outputs = [ "builder" "name" "system" "outputs" ];')
    yield "existing", attrs('out = "old"; outputs = [ "out" "bin" ]; bin = 1;')
    yield "ignore", attrs('__ignoreNulls = true; missing = null; outputs = null; args = null;')
    yield "keep", attrs('__ignoreNulls = false; present = null;')
    yield "flags", attrs('__structuredAttrs = false; __contentAddressed = false; __impure = false;')
    yield "args", attrs('args = [ "-c" "echo demo" 42 null true false [ 1 2 ] ];')
    yield "nested", attrs('nested = [ [ 1 2 ] [] "next" null false [ "a" [] ] ];')
    yield "args-empty", attrs('args = [];')
    yield "coercion", attrs('args = [ { outPath = "x"; } ]; payload = { __toString = self: self.x; x = "str"; };')
    yield "builder", attrs('builder = { outPath = "/test"; }; system = [ "target" ];')
    yield "unicode", attrs('args = [ "λ" "雪" ]; "𝛂" = "😀";')
    yield "strings", attrs(r'args = [ "\"" "\\" "\r" "\t" "\n" "\${x}" "$" ]; "k\tv" = "a\tb\nc\r";')
    yield "float", attrs('n = 3.125; args = [ 1.25 0.000002 ];')
    yield "empty-key", attrs('"" = "value";')
    yield "trace", attrs('z = builtins.trace "z" 1; a = builtins.trace "a" 0; name = builtins.trace "first" "demo";')
    yield "trace-controls", attrs('__ignoreNulls = builtins.trace "ignore" true; __structuredAttrs = builtins.trace "mode" false;')
    yield "force-shadow", attrs('out = builtins.trace "discarded" 42;')
    yield "memo", 'let x = builtins.trace "one" "payload"; in ' + attrs('args = [ x x ]; a = x; z = x;')
    yield "limit", attrs('name = "' + "x" * 207 + '";')
    yield "alphabet", attrs('name = "..foo-?=+_"; outputs = [ "out" "lib.test" ];')
    yield "structured", attrs('__structuredAttrs = true;')
    yield "structured-multi", attrs('__structuredAttrs = true; outputs = [ "lib" "out" ]; args = [ "x" 42 ];')
    yield "structured-null", attrs('__structuredAttrs = true; x = null; y = false; z = 1.5;')
    yield "structured-ignore", attrs('__structuredAttrs = true; __ignoreNulls = true; x = null; y.a = null;')
    yield "structured-nested", attrs('__structuredAttrs = true; x = [ { v = 1; } [ true null ] ];')
    yield "structured-escapes", attrs(r'__structuredAttrs = true; "a\tb" = "λ\n雪";')
    yield "structured-out", attrs('__structuredAttrs = true; x = { outPath = "result"; bad = throw "unused"; };')
    yield "structured-empty-name", attrs('__structuredAttrs = true; outputs = [ "" ];')
    yield "structured-collisions", attrs('__structuredAttrs = true; outputs = [ "system" "name" "out" ];')
    yield "structured-args", attrs('__structuredAttrs = true; args = [ [ 1 2 ] null true ];')


def invalid():
    yield "nonset", "false", "type"
    yield "name-missing", "{}", "missing"
    yield "name-type", attrs("name = 1;"), "type"
    yield "name-early", attrs('name = ""; args = abort "late";'), "derivation"
    yield "name-suffix", attrs('name = "bad.drv";'), "derivation"
    yield "name-late", attrs('name = "bad.drv"; args = throw "early";'), "throw"
    for label, name in (("space", "a b"), ("dot", "."), ("dash", "..-a"), ("slash", "a/b"),
                        ("long", "a" * 208), ("huge", "a" * 212), ("unicode", "λ")):
        yield "name-" + label, attrs('name = "' + name + '";'), "derivation"
    yield "system-missing", '{name="demo"; builder="b";}', "missing"
    yield "builder-missing", '{name="demo"; system="x";}', "missing"
    yield "builder-empty", attrs('builder = "";'), "missing"
    yield "system-empty", attrs('system = null;'), "missing"
    yield "args-type", attrs('args = "a";'), "type"
    yield "args-bad", attrs('args = [ "x" (x: x) ];'), "type"
    yield "args-order", attrs('args = [ (throw "early") (abort "late") ];'), "throw"
    yield "args-vs-other", attrs('z = throw "late"; args = abort "early";'), "abort"
    yield "controls", attrs('__ignoreNulls = 0;'), "type"
    yield "structured-control", attrs('__structuredAttrs = "yes";'), "type"
    yield "structured-builder", attrs('__structuredAttrs = true; builder = 1;'), "type"
    yield "structured-system", attrs('__structuredAttrs = true; system = 1;'), "type"
    yield "structured-outputs", attrs('__structuredAttrs = true; outputs = "out";'), "type"
    yield "structured-name", attrs('__structuredAttrs = true; outputs = [ 1 ];'), "type"
    yield "structured-duplicate", attrs('__structuredAttrs = true; outputs = [ "out" "out" ];'), "derivation"
    yield "duplicate", attrs('outputs = [ "doc" "doc" ];'), "derivation"
    yield "blank", attrs('outputs = "  ";'), "derivation"
    yield "none", attrs('outputs = [];'), "derivation"
    yield "reserved", attrs('outputs = [ "drvPath" ];'), "derivation"
    yield "json-output", attrs('outputs = [ "__json" ];'), "derivation"
    yield "output-name", attrs('outputs = [ "bad/name" ];'), "derivation"
    yield "output-length", attrs('outputs = [ "' + "a" * 207 + '" ];'), "derivation"
    yield "environment", attrs('z = { no = "coercion"; };'), "type"
    yield "force-shadow", attrs('out = throw "forced";'), "throw"
    yield "recursive", attrs('x = let y = y; in y;'), "recursion"
    yield "first", attrs('__ignoreNulls = abort "late"; name = throw "name";'), "throw"


def sources():
    # Both processes have access only to the fixture root and their runtime.
    yield "file", attrs("src = ./text.txt;")
    yield "args", attrs("args = [ ./text.txt ./text.txt ];")
    yield "builder", attrs("builder = ./text.txt;")
    yield "structured", attrs("__structuredAttrs = true; src = ./text.txt;")
    yield "structured-nested", attrs("__structuredAttrs = true; config.files = [ ./text.txt ./lib ];")
    yield "directory", attrs("src = ./lib;")
    yield "symlink", attrs("src = ./mirror.txt;")
    yield "dangling", attrs("src = ./dangling.txt;")
    yield "overwritten", attrs("out = ./text.txt;")
    yield "combined", attrs('files = [ ./lib ./mirror.txt ]; x = "${./text.txt}";')
    yield "fixed", fixed_attrs(SRI, mode="recursive", extra="src = ./text.txt;")


def unavailable():
    for mode in ("text", "git"):
        yield mode, attrs(f'outputHashMode = "{mode}";')
    yield "blake3", fixed_attrs("", "blake3")
    yield "blake3-sri", fixed_attrs("blake3-" + B64)
    yield "blake3-tagged", fixed_attrs("blake3:" + HEX)
    yield "long-hash", attrs('outputHash = "' + "0" * 4097 + '"; outputHashAlgo = "sha256";')
    yield "content", attrs('__contentAddressed = true;')
    yield "impure", attrs('__impure = true;')
    yield "legacy", attrs('__json = "{}";')
    yield "unsafe-platform", attrs(r'system = "a\nb";')


def strict(expr):
    return "builtins.derivationStrict (" + expr + ")"


PRODUCER = attrs('name = "producer"; outputs = [ "lib" "out" "doc" ];')
SECOND = attrs('name = "second"; args = [ p.out p.doc ]; outputs = [ "bin" "share" ];')
NESTED = 'let p = ' + strict(PRODUCER) + '; q = ' + strict(SECOND) + '; in '


def consumers(include_second=True):
    yield "second", SECOND
    yield "named", attrs('input = p.lib;')
    yield "combined", attrs('args = [ p.lib p.doc p.lib ]; payload = p.out + p.lib;')
    yield "opaque", attrs('source = builtins.unsafeDiscardOutputDependency p.drvPath;')
    yield "both", attrs('source = builtins.unsafeDiscardOutputDependency p.drvPath; input = p.out;')
    yield "dropped", attrs('ignored = builtins.unsafeDiscardStringContext p.out;')
    yield "overwritten", attrs('out = p.lib;')
    yield "builder", attrs('builder = p.lib; system = p.doc;')
    yield "structured", attrs('__structuredAttrs = true; x = { nested = [ p.out p.doc ]; };')
    yield "coercion", attrs('x = { __toString = _: p.lib; }; y = { outPath = p.doc; };')
    yield "args", attrs('args = [ (builtins.substring 0 0 p.lib) "${p.out}" ];')
    if not include_second:
        return
    yield "transitive", attrs('args = [ q.share q.bin ]; name = "third";')
    yield "diamond", attrs('args = [ p.lib q.bin p.doc ]; x = q.share;')
    yield "opaque-and-named", attrs('args = [ p.lib q.bin ]; x = builtins.unsafeDiscardOutputDependency q.drvPath;')


# Two independent producers of the same flat output. The derivations differ
# but their downstream identities coincide. The nar producer is distinct.
FIXED = ("let flat = " + strict(fixed_attrs(SRI, mode="flat")) + "; "
         "other = " + strict(fixed_attrs(SRI, mode="flat", extra='builder = "/alternate";')) + "; "
         "nar = " + strict(fixed_attrs(SRI, mode="nar")) + "; in ")


def fixed_consumers():
    yield "flat", FIXED + attrs("src = flat.out;")
    yield "alternate", FIXED + attrs("src = other.out;")
    yield "nar", FIXED + attrs("src = nar.out;")
    yield "collision", FIXED + attrs("args = [ flat.out other.out ];")
    yield "mixed", FIXED + attrs("args = [ flat.out nar.out ];")
    yield "sources", FIXED + attrs("src = flat.out; other = builtins.unsafeDiscardOutputDependency flat.drvPath;")
    yield "fixed-with-producer", NESTED + fixed_attrs(SRI, mode="nar", extra="args = [ p.lib q.bin ];")
    yield "fixed-on-fixed", FIXED + fixed_attrs(SRI, mode="flat", extra="src = nar.out;")
    for algo in EXTRA_ALGOS:
        sri = declarations(algo)[3]
        flat = strict(fixed_attrs(sri, mode="flat"))
        nar = strict(fixed_attrs(sri, mode="nar"))
        yield algo + "-consumer", f"let a = {flat}; b = {nar}; in " + attrs("args = [ a.out b.out ];")


def context_expr():
    return ('(' + NESTED + 'builtins.mapAttrs (_: v: { text = builtins.unsafeDiscardStringContext v; '
            'context = builtins.getContext v; }) p)')


def captured(producer):
    # All path spellings are obtained from this Nix session. No object is
    # inferred to exist on disk, including those named by the output strings.
    fields = []
    for key, entry in sorted(producer.items()):
        text = json.dumps(entry["text"])
        context = json.dumps(json.dumps(entry["context"]))
        fields.append(f'{key} = builtins.appendContext {text} (builtins.fromJSON {context});')
    return 'let p = { ' + ' '.join(fields) + ' }; in '


def oracle_error(outcome, proc):
    if outcome.get("error") in ("throw", "abort"):
        return outcome["error"]
    if proc.exit == 1 and not proc.failure:
        for line in proc.err.splitlines():
            if line.startswith("@nix "):
                raw = ANSI.sub("", json.loads(line[5:]).get("raw_msg", ""))
                if re.match(r"invalid derivation name:|duplicate derivation output |"
                            r"invalid derivation output name |derivation cannot have an empty set of outputs|"
                            r"derivation names are allowed to end in |path .* is not a valid store path:|"
                            r"Cannot have an environment variable named '__json'|"
                            r"empty hash requires|unknown hash algorithm|hash .* (?:does not include|should have|has wrong)|"
                            r"invalid (?:SRI|base16|nix32|Base64) hash|invalid value .* for 'outputHashMode'|"
                            r"multiple outputs are not supported in fixed-output derivations|no hash for output ", raw):
                    return "derivation"
    return outcome.get("error")


class Suite:
    def __init__(self, binary, nix, mode):
        self.binary = binary
        self.nix = Engine("nix", nix, 5)
        self.native = Engine("interpreter", binary, 5)
        self.paths = mode != "describe"
        self.evaluate = mode == "all"
        self.hashes = {}
        self.counts = Counter()
        self.failures = {}

    def describe(self, expr, paths, impure=False):
        command = source_sandbox(self.binary, FIXTURES) if impure else sandbox(self.binary, FIXTURES, "interpreter")
        command.append("describe")
        if paths:
            command.append("--paths")
        if impure:
            command.append("--impure")
        proc = run(command + ["--expr", expr], FIXTURES, 5)
        if proc.exit:
            require(not proc.out, "failed description wrote to stdout")
        return observe(proc, False)

    def evaluate_strict(self, expr, impure):
        if not impure:
            return self.native.eval(strict(expr), read_only=True)[0]
        command = source_sandbox(self.binary, FIXTURES)
        command += ["eval", "--json", "--impure", "--read-only", "--expr", strict(expr)]
        return observe(run(command, FIXTURES, 5), False)

    def check(self, name, test, *args):
        try:
            test(*args)
        except (ValueError, KeyError, TypeError) as err:
            self.failures[name] = str(err)
            print(name, err, file=sys.stderr, flush=True)

    def good(self, expr, fixed=False, impure=False):
        reference, _ = self.nix.eval(strict(expr), read_only=True, impure=impure)
        require(reference.get("exit") == 0 and "value" in reference, f"upstream failed: {reference}")
        actual = self.describe(expr, False, impure)
        require("value" in actual, f"describe failed: {actual}")
        require(actual.get("trace") == reference.get("trace"), "different forcing traces")
        d = actual["value"]
        require(("fixedOutput" in d) == fixed, "incorrect fixed-output classification")
        require(not {"aterm", "drvPath", "registered", "outputPaths"} & d.keys(), "unexpected path plan")
        verify(d, reference["value"], self.hashes)
        self.counts["descriptions"] += 1
        if fixed:
            self.counts["fixed_descriptions"] += 1
            self.counts["declared_" + d["fixedOutput"]["algorithm"]] += 1
        if impure:
            require(d["inputSrcs"], "source coercion lost the opaque dependency")
            self.counts["source_descriptions"] += 1
        if self.paths:
            paths = self.describe(expr, True, impure)
            expected = dict(d, registered=False, aterm=aterm(d, reference["value"], d["inputDrvs"]),
                            drvPath=reference["value"]["drvPath"],
                            outputPaths={k: reference["value"][k] for k in d["outputs"]})
            require(normalized(paths) == normalized(dict(reference, value=expected)),
                    f"plan differs from upstream paths or independently encoded ATerm: {paths}")
            self.counts["plans"] += 1
        if self.evaluate:
            result = self.evaluate_strict(expr, impure)
            require(normalized(result) == normalized(reference), f"derivationStrict differs: {result}")
            self.counts["strict_values"] += 1

    def bad(self, expr, category, impure=False):
        reference, proc = self.nix.eval(strict(expr), read_only=True, impure=impure)
        require(reference["exit"] == 1 and oracle_error(reference, proc) == category,
                f"expected upstream {category}, observed {reference}")
        expected = {"exit": 1, "error": category}
        if "trace" in reference:
            expected["trace"] = reference["trace"]
        require(self.describe(expr, False, impure) == expected, f"description diagnostic should be {expected}")
        if self.paths:
            require(self.describe(expr, True, impure) == expected, f"plan diagnostic should be {expected}")
        if self.evaluate:
            actual = self.evaluate_strict(expr, impure)
            require(actual == expected, f"strict diagnostic should be {expected}, got {actual}")
        self.counts["errors"] += 1

    def unsupported(self, expr):
        expected = {"exit": 2, "error": "unsupported"}
        require(self.describe(expr, False) == expected, "expected unsupported description")
        if self.paths:
            require(self.describe(expr, True) == expected, "expected unsupported plan")
        if self.evaluate:
            actual, _ = self.native.eval(strict(expr), read_only=True)
            require(actual == expected, "expected unsupported strict derivation")
        self.counts["unsupported"] += 1

    def contextual(self):
        upstream, _ = self.nix.eval(context_expr(), read_only=True)
        require("value" in upstream, "upstream context capture failed")
        if self.evaluate:
            result, _ = self.native.eval(context_expr(), read_only=True)
            require(normalized(result) == normalized(upstream), "strict context metadata differs")
            self.counts["strict_contexts"] += 1
        prelude = captured(upstream["value"])
        self.check("boundary.deep", self.unsupported, prelude + attrs("src = p.drvPath;"))
        # Captured names carry only syntax. They cannot supply a missing
        # producer hash to path planning, even when the path looks plausible.
        for name, consumer in consumers(include_second=False):
            self.check("captured." + name, self.capture, prelude, consumer)
        if self.evaluate:
            for name, expr in consumers():
                self.check("nested." + name, self.good, NESTED + expr)
            for name, expr in (
                ("lazy", NESTED + '(derivation { name="lazy"; system="test"; builder=p.lib; }).drvPath'),
                ("references", NESTED + 'builtins.getContext (p.out + q.bin + q.share + p.doc)'),
                ("wrapped-outputs", '(with derivation ' + PRODUCER + '; [ outPath drvPath doc.outPath lib.outPath ])'),
                ("wrapped-context", 'builtins.getContext (derivation ' + PRODUCER + ').lib.outPath'),
            ):
                self.check("eval." + name, self.compare, expr)

    def capture(self, prelude, consumer):
        reference, _ = self.nix.eval(strict(NESTED + consumer), read_only=True)
        actual = self.describe(prelude + consumer, False)
        d = actual["value"]
        verify(d, reference["value"], self.hashes)
        self.counts["captured_contexts"] += 1
        if self.paths and d["inputDrvs"]:
            rejected = self.describe(prelude + consumer, True)
            require(rejected == {"exit": 2, "error": "unsupported"},
                    "a captured producer path alone must not enable planning")
            self.counts["unknown_producers"] += 1

    def compare(self, expr):
        reference, _ = self.nix.eval(expr, read_only=True)
        result, _ = self.native.eval(expr, read_only=True)
        require("value" in reference and normalized(result) == normalized(reference),
                f"strict wrapper or reference metadata differs: {result}")
        self.counts["strict_observations"] += 1

    def incompatible_reference(self):
        body = attrs('v = builtins.appendContext "x" { ${key}.outputs = [ "lib" ]; };')
        expr = FIXED + "let key = builtins.unsafeDiscardStringContext flat.drvPath; in " + body
        reference, proc = self.nix.eval(strict(expr), read_only=True)
        require(oracle_error(reference, proc) == "derivation", "expected invalid fixed output")
        # A plain description preserves the reference. Resolving the known
        # producer during path calculation must then reject the wrong name.
        require("value" in self.describe(expr, False), "unresolved inputs must remain observable")
        result, _ = self.native.eval(strict(expr), read_only=True)
        expected = {"exit": 1, "error": "derivation"}
        require(self.describe(expr, True) == result == expected, "nonexistent fixed output accepted")
        self.counts["invalid_fixed_reference"] += 1

    def execute(self):
        for name, expr in valid():
            self.check("value." + name, self.good, expr)
        for name, expr, category in invalid():
            self.check("invalid." + name, self.bad, expr, category)
        for name, expr in fixed_cases():
            self.check("fixed." + name, self.good, expr, True)
        for name, expr, category in fixed_invalid():
            self.check("invalid-fixed." + name, self.bad, expr, category)
        for name, expr in sources():
            self.check("source." + name, self.good, expr, name == "fixed", True)
        for name, field in (("value", "src = ./sample;"), ("arg", "args = [ ./sample ];"),
                            ("structured", "__structuredAttrs = true; src = ./sample;")):
            self.check("missing-source." + name, self.bad, attrs(field), "io", True)
        for name, expr in unavailable():
            self.check("unsupported." + name, self.unsupported, expr)
        self.check("producer", self.good, PRODUCER)
        self.check("context", self.contextual)
        if self.evaluate:
            for name, expr in fixed_consumers():
                self.check("fixed-consumer." + name, self.good, expr, name.startswith("fixed-"))
            self.check("fixed-invalid-output", self.incompatible_reference)
            self.check("fixed-context", self.compare, FIXED + 'builtins.getContext (flat.out + nar.out)')
            self.check("fixed-observations", self.compare, FIXED +
                       '[ (flat.out == other.out) (flat.drvPath == other.drvPath) (flat.out == nar.out) ]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix", help="pinned upstream executable")
    parser.add_argument("--mode", choices=["describe", "paths", "all"], default="all")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with snapshot(args.binary) as binary:
        suite = Suite(binary, args.nix, args.mode)
        meta = {"nix": suite.nix.version, "sandbox": sys.platform, "mode": args.mode,
                "nixlean_sha256": hashlib.sha256(binary.read_bytes()).hexdigest()}
        print(normalized(meta), flush=True)
        suite.execute()
    report = {"metadata": meta, "checks": suite.counts, "failures": suite.failures}
    print(normalized(suite.counts), f"{len(suite.failures)} failures")
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return int(bool(suite.failures))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError) as exc:
        sys.exit(f"descriptions: {exc}")
