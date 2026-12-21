"""Compare complete NixLean parser views with Nix 2.35.6's --parse display."""
import argparse
from collections import Counter
from dataclasses import dataclass
import itertools
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, FIXTURES, ROOT, nix_messages, nixlean_messages, run, sandbox, snapshot


@dataclass(frozen=True)
class Case:
    group: str
    label: str
    expr: str
    error: str = ""


OPS = ("->", "||", "&&", "==", "!=", "<", ">", "<=", ">=", "//", "+", "-", "*", "/", "++")
NONASSOC = ({"==", "!="}, {"<", ">", "<=", ">="})
# These serve as sensitivity checks independent of the two executables.
CONTROLS = {
    "1 + 2 * 3": "(1 + (__mul 2 3))",
    "(1 + 2) * 3": "(__mul (1 + 2) 3)",
    "1 -> 2 -> 3": "(1 -> (2 -> 3))",
    "(1 -> 2) -> 3": "((1 -> 2) -> 3)",
    "f: x: y: f x y": "(f: (x: (y: (f x y))))",
    "f: x: y: f (x y)": "(f: (x: (y: (f (x y)))))",
    'x: /a/..${x}': "(x: (/ + x))",
    'x: /a/./${x}': "(x: (/a/ + x))",
}


def operators():
    for a, b in itertools.product(OPS, repeat=2):
        bad = any(a in family and b in family for family in NONASSOC)
        key = f"{a} {b}"
        yield Case("pairs", key, f"x: y: z: x {a} y {b} z", "syntax" if bad else "")
        yield Case("left", key, f"x: y: z: (x {a} y) {b} z")
        yield Case("right", key, f"x: y: z: x {a} (y {b} z)")
    for op in OPS:
        for i, body in enumerate((f"! x {op} y", f"- x {op} y", f"x ? a {op} y",
                                  f"x {op} y ? a", f"x y {op} y.z or x")):
            yield Case("unary-selection", f"{op} {i}", "x: y: " + body)


SYNTAX = {
    "calls": (
        "f: x: y: (f x) y", "f: x: y: (f (x y)) (y x)", "(1 - 2) 3", "(-1) 2",
        "x: f: g: [ f x (f x) (g (f x)) ]", "f: x: f x.a or x.b or x.c",
        "with {}; f: g: f g or", "with {}; f: g: (f g) or", "x: ! - x + 3", "x: x ? a ? b",
        "x: x.a or 1 + x.b or 2", "x: x.a or (x.b or 2) 3",
        "f: f (if true then 1 else 2) ((x: x) 42)", "x: y: ! x ? a && y ? b",
    ),
    "bindings": (
        "x: y: { z = x; inherit y x; a = y; }", "{ a.b.c = 1; a.b.z = 2; a.x = 3; }",
        "rec { x = 1; y = x; }", "let x = y; y = z; z = x; in x", "let { body = x; x = 42; }",
        "x: let inherit x; y = x; in y", "x: { inherit (x) z a; b = x; }",
        "x: y: rec { inherit (x) z c; inherit (y) a b; }",
        'x: { ${x}.k = x; "${x}z" = 2; }', 'x: { ${"a"}.b = x; z = 2; }',
        'x: { "if" = x; "then" = x; "a.b" = x; "" = x; or = x; "λ" = x; }',
        'x: { "λ" = 42; }.${x} or x."a b"', "x: let inherit (x) b a; in [ a b ]",
        "args@{ y ? x + 1, x, ... }: [ args y x ]", "{ b, a ? b, ... }@args: args.a or a",
        "{ ... }: 1", "{ }: 1", "x: (x: x) x", "with { x = 1; }; x",
        "assert 2 > 1; if false then 4 else if true then 5 else 6",
        'if false then throw "lazy" else assert true; 42', "x: __curPos",
        "[ __currentTime __currentSystem ]",
    ),
    "strings": (
        r'"backslash \\ quote \" tab \t lf \n cr \r"', r'"literal \${x} and $!"',
        'x: "a${x}b${x}c"', 'x: "${x}"', 'x: "${x}${x}"', 'x: "${x + "a"}"',
        "x: ''\n  ${x}\n    tail\n''", "''\n  a\n    b\n''", "''literal ''${x}''",
        'x: /* a */ "${x /* b */}" # trailing comment', 'x: "λ雪${x}"',
        "https://example.invalid/path", "[ 1.0 0.001 1.25e3 1.0e-6 1234567.0 ]",
    ),
    "paths": (
        "./tree", "../tree/sub", "./tree/../other", "foo/bar", "/a/../b", "/a/./b", "~/tree/../x",
        "<nixpkgs>", "<nix/fetchurl.nix>", "x: ./tree/${x}/foo", "x: ./tree/.${x}",
        "x: ./tree/./${x}", "x: ./tree/..${x}", "x: ./tree//.${x}", "x: /${x}",
        "x: /root/${x}/../${x}.nix", "x: ~/tree/.${x}", "x: ~/tree/../${x}",
        "x: ~/tree//.${x}", "x: ./tree/${x}${x}", "x: ./tree/${x}/..${x}",
        "x: import ./tree/${x}.nix { inherit x; }", "x: ./tree + x", "x: a/b / x",
    ),
}


def boundaries():
    # Compare every adjacent pair once per spelling. '$' + '$$' and
    # '$$' + '$' give the same input. Preserve the raw CRLF in argv.
    quoted = ("a", "λ", "$", "$$", r"\n", r"\t", r"\\", r"\"", r"\$", "${x}", " \r\n  ")
    indented = ("a", "λ", "$", "$$", "''$", "'''", r"''\t", r"''\n", "${x}", "'y", " \n  ")
    for group, pieces, start, end in (
        ("quoted-boundary", quoted, 'x: "a', 'z"'),
        ("indented-boundary", indented, "x: ''\n  a", "z\n''"),
    ):
        adjacent = dict.fromkeys(a + b for a, b in itertools.product(pieces, repeat=2))
        for i, body in enumerate(adjacent):
            yield Case(group, str(i), start + body + end)
    yield Case("strings", "quoted-interpolation", '"${"a"}"')
    yield Case("strings", "quoted-dynamic", 'let ${"${"a"}"} = 42; in 1', "syntax")
    yield Case("strings", "quoted-escape", r'let ${"a\$b"} = 42; in 1')
    yield Case("strings", "quoted-tail", 'let ${"a$"} = 42; in 1')


def indented():
    # This distinction is visible even without rendering an AST. Nix
    # disallows a dynamic key in let and inherit. It folds a singleton
    # string expression in an indented literal, keeping multiple tokens.
    for i, literal in enumerate(("''a''$b''", "''a'''b''", r"''a''\nb''", "''a$''",
                                 "''a'$b''", "''a$'x''", "''a${\"b\"}''")):
        key = "${" + literal + "}"
        yield Case("indented", f"literal-{i}", literal)
        yield Case("indented", f"key-{i}", "{ " + key + " = 42; }")
        yield Case("indented", f"let-{i}", "let " + key + " = 42; in 1", "syntax")
        yield Case("indented", f"inherit-{i}", "with {}; { inherit " + key + "; }", "syntax")
    for i, literal in enumerate(("''a''", "''$''", "''${\"a\"}''", "''a$b''", "''$λ''")):
        key = "${" + literal + "}"
        yield Case("indented", f"static-{i}", "let " + key + " = 42; in 1")
    yield Case("indented", "single-interpolation", "let ${''${\"a\"}''} = 42; in a")


def corpus():
    # Nix binds free variables during --parse. Undefined names inside
    # imports and with scopes can arise later, so pin the static cases here.
    undefined = {"scope.unbound", "scope.static-dead", "scope.static-let",
                 "scope.static-lambda", "scope.static-select"}
    for line in (ROOT / "Tests/corpus.jsonl").read_text(encoding="utf-8").splitlines():
        case = json.loads(line)
        name = case["id"]
        error = ""
        if name in undefined:
            error = "undefined"
        elif case["expect"].get("error") in ("duplicate", "syntax"):
            error = case["expect"]["error"]
        yield Case("core", name, case["expr"], error)


def cases(upstream):
    yield from operators()
    yield from boundaries()
    yield from indented()
    for expr in CONTROLS:
        yield Case("controls", expr, expr)
    for group, examples in SYNTAX.items():
        for i, expr in enumerate(examples):
            yield Case(group, str(i), expr)
    yield from corpus()
    if upstream is not None:
        fixtures = sorted((upstream / "tests/functional/lang").glob("parse-okay-*.nix"))
        if len(fixtures) != 13:
            raise ValueError("expected the 13 parse-okay fixtures from Nix 2.35.6")
        for path in fixtures:
            yield Case("upstream", path.name, path.read_bytes().decode("utf-8"))


def commands(nix, binary, cwd):
    # Legacy dispatch selects nix-instantiate by argv[0]. The sandbox rule
    # authorizes only the pinned executable behind this symlink.
    legacy = Path(nix.binary).with_name("nix-instantiate")
    if legacy.resolve() != Path(nix.binary):
        raise ValueError("nix-instantiate must point to the pinned nix executable")
    oracle = sandbox(nix.binary, cwd, "nix")
    oracle[-1] = str(legacy)
    oracle += ["--store", "dummy://", "--log-format", "internal-json", "--parse", "--expr"]
    native = sandbox(str(binary), cwd, "interpreter") + ["--expr"]
    return (("nix", oracle, nix_messages), ("nixlean", native, nixlean_messages))


def label(case):
    return f"{case.group}/{case.label}"


def observe(command, batch, cwd):
    name, argv, messages = command
    # A leading space makes even a negative literal an expression argument
    # to the legacy CLI. Both parsers receive exactly the same bytes.
    proc = run(argv + [" " + case.expr for case in batch], cwd, 10)
    if proc.failure or proc.exit not in (0, 1):
        raise ValueError(f"{name}: {label(batch[0])}: {proc.failure or 'exit ' + str(proc.exit)}")
    if proc.exit:
        if len(batch) != 1 or proc.out:
            index = min(proc.out.count("\n"), len(batch) - 1)
            raise ValueError(f"{name}: {label(batch[index])}: unexpected {messages(proc.err)[1]}")
        return messages(proc.err)[1], []
    views = proc.out.split("\n")
    if len(views) != len(batch) + 1 or views[-1] or not all(views[:-1]):
        raise ValueError(f"{name}: missing or extra AST output")
    return "", views[:-1]


def compare(commands, batch, cwd):
    (err, refs), (local, views) = [observe(command, batch, cwd) for command in commands]
    if batch[0].error != err or err != local:
        raise ValueError(f"{label(batch[0])}: expected {batch[0].error or 'AST'}, "
                         f"got nix={err or 'AST'}, nixlean={local or 'AST'}")
    for case, ref, view in zip(batch, refs, views):
        if ref != view or CONTROLS.get(case.expr, ref) != ref:
            def clean(text):
                return text.replace(str(cwd), "$DIR").replace(str(FIXTURES), "$HOME")
            raise ValueError(f"{label(case)}: {case.expr!r}\n"
                             f"nix: {clean(ref)!r}\nnixlean: {clean(view)!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/parse-view")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--nix-src", type=Path, help="Nix 2.35.6 checkout for parse-okay fixtures")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 10)
    tests = list(cases(args.nix_src))
    positives = [t for t in tests if not t.error]
    negatives = [t for t in tests if t.error]
    with snapshot(args.binary) as binary, tempfile.TemporaryDirectory() as tmp:
        cwd = Path(tmp).resolve()
        pair = commands(nix, binary, cwd)
        for start in range(0, len(positives), 48):
            compare(pair, positives[start:start + 48], cwd)
        for case in negatives:
            compare(pair, [case], cwd)
    groups = dict(sorted(Counter(t.group for t in positives).items()))
    errors = dict(sorted(Counter(t.error for t in negatives).items()))
    print(f"{nix.version}: {len(positives)} exact AST displays {groups}")
    print(f"{len(negatives)} separate parser/binding rejections {errors}")


if __name__ == "__main__":
    main()
