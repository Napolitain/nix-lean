"""Frozen, sandboxed comparisons for builtins.fromTOML and local reader limits."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, ROOT, normalized, observe, run, sandbox, snapshot


CARGO = """
[package]
name = "fixture"
version = "0.2.0"
edition = "2024"
authors = ["Ada Example <ada@example.invalid>"]
publish = false

[features]
default = ["std"]
std = ["dep:codec"]

[dependencies]
codec = { version = "1.2", features = ["derive"], optional = true }
neighbor = { path = "../neighbor", default-features = false }

[target.'cfg(unix)'.dependencies]
platform = "1"

[package.metadata.docs.rs]
all-features = true

[[bin]]
name = "tool"
path = "src/main.rs"
[[bin]]
name = "second"
path = "src/second.rs"
"""

LOCK = """
version = 4

[[package]]
name = "demo"
version = "1.0.0"
dependencies = [
  "codec 1.2.3",
  "neighbor",
]

[[package]]
name = "codec"
version = "1.2.3"
source = "registry+https://registry.example.invalid/index"
checksum = "f4253d7c"

[metadata]
"checksum codec 1.2.3 (registry+https://registry.example.invalid/index)" = "f4253d7c"
"""

PYPROJECT = """
[build-system]
requires = ["setuptools>=72", "wheel"]
build-backend = "setuptools.build_meta"

[project]
name = "fixture"
version = "0.1.0"
requires-python = ">=3.11"
authors = [{ name = "Renée", email = "fixture@example.invalid" }]
dependencies = [
  "codec>=1.2; python_version < '3.13'",
  "neighbor[fast]",
]

[project.optional-dependencies]
test = ["pytest>=8", "ruff"]
[project.scripts]
sample = "fixture.cli:main"

[tool.ruff.lint]
extend-select = ["I", "UP"]
[tool.pytest.ini_options]
addopts = "-q"
[tool.package.sources]
neighbor = { path = "../neighbor", editable = true }
"""


def quote(text):
    return json.dumps(text, ensure_ascii=False).replace("${", "\\${")


def parse(text):
    return "builtins.fromTOML " + quote(text)


def successes():
    documents = {
        "Cargo.toml": CARGO,
        "Cargo.lock": LOCK,
        "pyproject.toml": PYPROJECT,
        "empty": "",
        "comment": "# empty document",
        "digit-at-eof": "x = 1",
        "array-tables-at-eof": "[[x]]\na=1\n[[x]]\na=2",
        "nested-arrays-of-tables": "[[a]]\n[[a.b]]\nx=1\n[[a.b]]\nx=2\n[[a]]\n[[a.b]]\nx=3",
        "implicit-parent": "[a.b.c]\nx=1\n[a.b]\nx=2\n[a]\nx=3",
        "bom": "\ufeffname = 'fixture'",
        "empty-keys": '[""]\n""="x"',
        "quoted-keys": '"a.b" = 1\na.b = 2\n"π" = 3',
        "inline": 'x={foo.bar=1, foo.baz=2, "a.b"=[1, true, "x"]}',
        "multiline-array": "a = [\n1, # comment\n2,\n]\n",
        "strings": r'x="a\tb\nc\r\"\\\b\f\u2603\U0001F309"',
        "escaped-controls": r'x="\u0001\u001b\u007f\U0010ffff"',
        "literal": r"""x='C:\new\test'""",
        "literal-interpolation": 'x = "${literal}"',
        "crlf": 'x="""\r\nHello\r\nworld\r\n"""\r\ny=1\r\n',
        "literal-crlf": "x='''\r\nHello\r\nworld\r\n'''\r\n",
        "continuation": 'x="""\nabc\\\n  \n    def"""',
        "crlf-continuation": 'x="""a\\\r\n   b"""',
        "closing-quotes": 'x="""two quotes"""""\ny=' + "'''two quotes'''''",
        "integer-range": "x=[-9223372036854775808, 9223372036854775807, -0, +1_000]",
        "integer-bases": "x=[0x7fff_ffff_ffff_ffff, 0xDEAD_BEEF, 0o755, 0b1101_0110]",
        "normal-limits": "x=[1.7976931348623157e308,2.2250738585072014e-308,-1.2e-300]",
        "exponents": "x=[-0.0,0e+999,-0.00e-9999,1e2_0,+1.0e-2,6.626_070_15e-34]",
        "specials": "x=[inf,+inf,-inf,nan,+nan,-nan]",
        "quoted-budgets": 'x="' + "[" * 300 + "9" * 4100 + '"\n# ' + "." * 300,
    }
    for name, text in documents.items():
        yield name, parse(text)
    yield "scalar-types", 'map builtins.typeOf (builtins.fromTOML "x=[1,1.0,1e1,true]").x'
    yield "context", "builtins.getContext (" + parse('x="plain"') + ").x"
    # JSON alone renders all these values as null.
    yield "nonfinite-observations", (
        'map (x: [ (builtins.typeOf x) (x == x) (x < 0) (x > 0) (builtins.toJSON x) ]) '
        '(builtins.fromTOML "x=[inf,+inf,-inf,nan,+nan,-nan]").x')
    yield "lazy", 'if true then 42 else builtins.fromTOML "x ="'


def errors():
    for value in (
        "9223372036854775808", "-9223372036854775809", "0x8000000000000000",
        "0xFFFFFFFFFFFFFFFF", "0o1000000000000000000000", "1.7976931348623159e308",
        "-1e999", "2.225073858507201e-308", "1e-308", "5e-324", "1e-500",
        "01", "1_", "1__2", "1.", ".2", "1e", "0x", "+0x42", "NaN",
        "1979-05-27", "07:32:00", "1979-05-27T07:32:00", "1979-05-27T07:32:00Z",
        "1979-05-27 07:32:00.123-07:00", "2024-02-31", "24:00:00",
        r'"a\u0000b"', r'"\uD800"', r'"\U00110000"', r'"\x41"', r'"\e"',
        "[1,,2]", "[", "{a=1,}", "{a=1,a=2}", "{a=1,\nb=2}", "null",
    ):
        yield value, parse("x = " + value), "serialization"
    for name, text in {
        "duplicate": "x=1\nx=2",
        "quoted-duplicate": '"x"=1\nx=2',
        "key-as-table": "x=1\n[x]\n",
        "dotted-collision": "x.y=1\nx=2",
        "duplicate-table": "[x]\na=1\n[x]\nb=2",
        "inline-sealed": "x={a=1}\nx.b=2",
        "array-redefined": "x=[]\n[[x]]\ny=1",
        "array-as-table": "[[a]]\nx=1\n[a]\ny=2",
        "nested-redefinition": "[[a]]\n[a.x]\ny=1\n[a.x]\ny=2",
        "null-key": r'"a\u0000b"=1',
        "double-bom": "\ufeff\ufeffx=42",
        "bare-cr": "x=1\r",
        "missing-equals": "x 1",
        "unterminated": 'x="unterminated',
    }.items():
        yield name, parse(text), "serialization"
    yield "argument-type", "builtins.fromTOML true", "type"
    yield "argument-context", 'builtins.fromTOML (builtins.toFile "toml" "key=42")', "type"
    yield "argument-throw", 'builtins.fromTOML (throw "bad")', "throw"


def local_limits():
    def repeated(piece, n):
        return f'(builtins.concatStringsSep "" (builtins.genList (_: {quote(piece)}) {n}))'

    yield "byte-budget", "builtins.fromTOML " + repeated("a" * 1024, 4097)
    yield "bare-token", parse("x=" + "9" * 4097)
    yield "dotted-key", parse("x." * 300 + "y=1")
    yield "nested-array", parse("x=" + "[" * 300 + "1" + "]" * 300)
    yield "nested-inline", parse("x=" + "{a=" * 300 + "1" + "}" * 300)
    yield "materialization", parse("x=" + "[" * 255 + "1" + "]" * 255)
    yield "syntax-items", 'builtins.fromTOML ("x=[" + ' + repeated("1," * 1024, 257) + ' + "]")'

    yield "parse-depth", parse("x=" + "[" * 256 + "1" + "]" * 256)
    # Implicit parents need no opening delimiters or extra assignments.
    suffix = quote(".a" * 254 + "=1")
    yield "implicit-tables", ('builtins.fromTOML (builtins.concatStringsSep "\\n" '
                              f'(builtins.genList (n: toString n + {suffix}) 1033))')


def generated():
    """Exercise lexical boundaries, table histories and one-character mutations."""
    atoms = (
        "inf", "Inf", "-NaN", "+nan", "+infinity", "infinity", "0.", "true", "True", "truee",
        "0x0", "0x_00", "0o_0", "0B11", "0b_10", "0b102", "1.2e+1", "1.e+2", "1e2.3", "00.9",
        "0_1", "1_e1", "1e_1", "1e+_1", "1_2e+03", "-1e-1_0", "0e+99999", "2e-308", "-0e1", "1.0e00",
        "0x1e10", "123_4__5", "0o78", "0o755", "0x1p2", "1.2.3", "1+-2", "++0", "1e--1",
        "+", "-000", "-0x0", "-0b11", "00", "0e-1_0", ".5", "-.5", "1e+", "1e-",
        "1 2", "+ 1", "1#x", "1  #x", "1//a", "1 #foo\r", "1\r#x", "1\r\n#x", "1\r\r\n",
        "{a=1,b=2}", "{ a=1,b=2 ,}", "{a=1   }", "{a=2, #c\nb=3}", "{a=[1,\n2]}", '{a="""\na\nb"""}',
        "{\na=1}", "{a=1\n}", "{a=1,b={c=2},b.d=3}", "{a={b=1},a.c=2}",
        '"""a\\   \n b"""', '"""a\\   \n   \n b"""', '"""a\\  b"""', '"""a\\\rb"""',
        '"""a\\\r\n\r\nb"""', '"""a\r b"""', '"""a\rb"""', '"""\\\\"""', r'"\0"', r'"\uD7FF"',
        r'"\uDEAD"', r'"\uFFF0"', r'"\uFFFF"', r'"\u0080"', r'"\U00000000"', r'"\U0001F309"',
        "[]", "[1,]", "[1 2]", "[1\n2]", "[,]", "[1,#]\n2]", "[1,#\n]", "[,\n1]", "[1,,]",
        "[1,\n2,\n]", "[\n#\n]", "[1,2 #\n]", "[\n#\n,]", "[ { a = 1 },[1,2], ]", "'null'",
    )
    for atom in atoms:
        yield "x = " + atom
    for ch in ('"', "'"):
        for n in range(1, 12):
            yield "x=" + ch * n
            yield "x=" + ch * 3 + "one" + ch * n
    for key in ("a.π", "π", "a.b.", '"a"b', "3.14", "+", "a b",
                 "a #c\n", "a \t.\t b", "a..b", '""', "'''abc'''", "0", "a.3", "-", "_"):
        yield key + " = 1"
    for pair in [
        ("[a.b.c]", "[a]\nb.z=1"), ("[a.b]", "[a]\nb.z=1"),
        ("a.b=1", "[a.c]\nx=2"), ("a.b=1", "[a]\nx=2"),
        ("a.b.c=1", "[a.b]\nx=2"), ("[[a.b]]", "[a]\nb.x=1"),
        ("a.b.c=1", "[a.b.d]\nx=2"), ("a.b.c=1", "[a.d]\nx=2"),
        ("[a.b.c]", "[a.b]\nx=1\n[a]\nd=2"), ("a.b.c=1", "[[a.b.d]]\nx=2"),
        ("a={b={c=1}}", "[a.d]\nx=2"), ("[a]", "[[a.b]]\nx=2\n[a.b.d]\ny=1"),
        ("[a.b.c]", "[[a.b]]\nx=1"), ("[[a.b.c]]", "[[a.b]]\nx=1"),
        ("[a.b.c]", "[a.b]\ny=1\n[a]\nb.d=2"), ("[a.b]", "[a]\ny=2\n[a.b.c]\nx=1"),
        ("[[a]]\n[a.x]", "[[a]]\n[a.x]"), ("a = [{x=1}]", "[a.b]\nz=1")
    ]:
        yield "\n".join(pair)
    rng = random.Random(853159)
    tokens = ["[a]", "[b]", "[a.b]", "[a.b.c]", "[[a]]", "[[a.b]]", "[[a.b.c]]",
              "a=1", "b.c=2", "x=3", "a.b.c=4", "a={d=1}", "a=[1]"]
    for _ in range(100):
        yield "\n".join(rng.choices(tokens, k=rng.randint(2, 7)))
    for _ in range(60):
        expr = rng.choice(["x=[1,2,3]", "x=1.5e+4", "x={ a = ['🥝'] }", "x=[[true], [{q=3}]]",
                           'x="""q\\\nz"""', "a.b=1\n[[a.c]]\nx=[1]", 'x="A\\u1234B"'])
        i = rng.randrange(len(expr))
        replacement = rng.choice(["", "+", "_", "#", "\t", "\r", "\n", '"', "[", "]", "}", " ", ".", "a"])
        yield expr[:i] + replacement + expr[i + 1:]


def compare(nix, lean, name, expression, error=None, *, infer=False):
    oracle, process = nix.eval(expression, read_only=True)
    # Only the contextual test needs a read-only text object.
    actual, _ = lean.eval(expression, read_only=(name == "argument-context"))
    if infer and oracle["exit"] == 1:
        error = "serialization"
    if error == "serialization":
        # Nix wraps all TOML reader failures with this message. Inspect
        # only structured error frames, never arbitrary source snippets.
        frames = [json.loads(line[5:]) for line in process.err.splitlines() if line.startswith("@nix ")]
        messages = [ANSI.sub("", frame["raw_msg"]) for frame in frames
                    if frame.get("level") == 0 and "raw_msg" in frame]
        if (process.exit != 1 or process.failure or not messages
                or not messages[-1].startswith("while parsing TOML:")):
            raise ValueError(f"{name}: expected a pinned TOML error")
        oracle = {"exit": 1, "error": error}
    if error is None:
        if oracle["exit"] or "value" not in oracle:
            raise ValueError(f"{name}: unexpected upstream failure {oracle!r}")
    elif oracle != {"exit": 1, "error": error}:
        raise ValueError(f"{name}: unexpected upstream error {oracle!r}")
    if normalized(oracle) != normalized(actual):
        raise ValueError(f"{name}: expected {str(oracle)[:180]}, got {str(actual)[:180]}")
    return error


def external(nix, source):
    from differential import verify_tree
    from upstream_sweep import NIX_LANG

    root = (source / "tests/functional/lang").resolve(strict=True)
    verify_tree(nix, root, NIX_LANG)
    # The additional success fixture needs the experimental timestamp feature.
    for stem in ("eval-okay-fromTOML", "eval-fail-fromTOML-keyWithNullByte",
                 "eval-fail-fromTOML-valueWithNullByte", "eval-fail-fromTOML-overflow",
                 "eval-fail-fromTOML-underflow", "eval-fail-fromTOML-timestamps"):
        yield stem, (root / (stem + ".nix")).read_text(encoding="utf-8"), (
            None if stem.startswith("eval-okay") else "serialization")


def packages(nix, lean, root):
    """Compare complete parsed values before testing library and package consumers."""
    from differential import verify_nixpkgs

    root = root.resolve(strict=True)
    verify_nixpkgs(nix, root)
    manifests = (
        "by-name/ni/nixos-init/Cargo.toml",
        "by-name/ni/nixos-init/Cargo.lock",
        "by-name/sw/switch-to-configuration-ng/Cargo.toml",
        "by-name/sw/switch-to-configuration-ng/Cargo.lock",
        "by-name/ni/nixos-render-docs/src/pyproject.toml",
        "by-name/ni/nixos-rebuild/src/pyproject.toml",
        "build-support/node/prefetch-npm-deps/Cargo.lock",
        "build-support/rust/test/import-cargo-lock/v1/package/Cargo.lock",
        "build-support/rust/test/import-cargo-lock/git-dependency-workspace-inheritance/workspace.toml",
        "build-support/rust/test/import-cargo-lock/git-dependency-workspace-inheritance/crate.toml",
    )
    expressions = {path: "(import ./lib).importTOML ./pkgs/" + path for path in manifests}
    expressions["fromHexString"] = 'map (import ./lib).fromHexString ["FF" "0x7fffffffffffffff" "f00" "0"]'
    expressions["nixos-init"] = (
        'let pkgs = import ./default.nix {system="x86_64-linux"; config={}; overlays=[];}; '
        'in {inherit (pkgs.nixos-init) name pname version binaries;}')
    for name, expr in expressions.items():
        oracle, _ = nix.eval(expr, cwd=root, impure=True, read_only=True)
        if name == "nixos-init":
            # Only the standard package entry point needs the version profile.
            command = sandbox(lean.binary, root, "interpreter") + [
                "eval", "--json", "--nixpkgs-compat", "--root", str(root), "--expr", expr]
            actual = observe(run(command, root, lean.timeout), False)
        else:
            actual, _ = lean.eval(expr, cwd=root)
        if oracle["exit"] or "value" not in oracle or normalized(oracle) != normalized(actual):
            raise ValueError(f"{name}: expected {str(oracle)[:180]}, got {str(actual)[:180]}")
    return len(expressions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--nix-source", type=Path, help="also check the pinned upstream fixtures")
    parser.add_argument("--nixpkgs", type=Path, help="also read public manifests from the locked source")
    parser.add_argument("--generated", action="store_true", help="compare deterministic TOML mutations")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 6)
    counts = Counter()
    with snapshot(args.binary) as binary:
        lean = Engine("interpreter", binary, 6)
        for name, expression in successes():
            compare(nix, lean, name, expression)
            counts["values"] += 1
        for name, expression, category in errors():
            compare(nix, lean, name, expression, category)
            counts["errors"] += 1
        for name, expression in local_limits():
            actual, _ = lean.eval(expression)
            if actual != {"exit": 3, "error": "resource"}:
                raise ValueError(f"{name}: expected a local resource diagnostic, got {actual!r}")
            counts["limits"] += 1
        if args.nix_source:
            for name, expression, category in external(nix, args.nix_source):
                compare(nix, lean, name, expression, category)
                counts["upstream"] += 1
        if args.nixpkgs:
            counts["nixpkgs"] = packages(nix, lean, args.nixpkgs)
        if args.generated:
            for i, document in enumerate(dict.fromkeys(generated())):
                error = compare(nix, lean, f"generated {i} {document!r}", parse(document), infer=True)
                counts["generated-errors" if error else "generated-values"] += 1
    print(f"{nix.version} TOML: {dict(counts)} passed")


if __name__ == "__main__":
    main()
