"""Compare listToAttrs winners, error order and source positions with pinned Nix."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from nix_oracle import Engine, normalized, snapshot

L = "builtins.listToAttrs"
CASES = (
    (f"{L} []", {}),
    (f'{L} [{{name="a";}} {{name=throw "first";}}]', "throw"),
    (f'{L} [{{name="a";}} {{name="a";value=1;}}]', "missing"),
    (f'{L} [{{name="a";}} (abort "stop")]', "abort"),
    (f'{L} [{{name="a";}} {{name=1;}}]', "type"),
    (f'{L} [{{name="a";}} {{value=1;}}]', "missing"),
    (f'{L} [{{name="a";value=42;}} {{name="a";}}]', {"a": 42}),
    (f'{L} [{{name="a";value=42;}} {{name=throw "still strict";}}]', "throw"),
    (f'let pair = {{ name = "a"; value = throw "unused"; }}; in builtins.attrNames ({L} [pair pair])', ["a"]),
)
# Each file asks where an attribute of the result was defined.
FILES = tuple(f"let\n  xs = {xs};\nin map (n: builtins.unsafeGetAttrPos n ({L} xs)) [ \"a\" \"b\" ]" for xs in (
    '[\n {name="a"; value=1;}\n {name="b";\n   value=2;} ]',
    '[\n {name="a"; value=1;}\n {name="a";\n   value=2;} ]',
    '[\n {name="a"; value=abort "unforced";} ]',
    'map (n: {\n name = n;\n value = 0; }) ["b" "a"]',
    '[ (builtins.mapAttrs (_: v: v) {\n name="a"; value=1; })\n {name="a"; value=2;} ]',
    '[ ({name="a";} // {\n value=1; }) ]',
    '[ rec {\n value=name;\n name="b"; } ]',
))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    ref = Engine("nix", args.nix, 20)
    failures = []
    with snapshot(args.binary) as exe, tempfile.TemporaryDirectory() as tmp:
        native = Engine("interpreter", exe, 20)
        cwd = Path(tmp).resolve()

        def compare(label, *params, **kw):
            expected, actual = (engine.eval(*params, **kw)[0] for engine in (ref, native))
            if "failure" in expected:
                raise ValueError(f"oracle failure on {label}: {expected}")
            if normalized(expected) != normalized(actual):
                failures.append(f"{label}\n  nix {expected}\n  got {actual}")
            return expected

        for expr, wanted in CASES:
            seen = compare(expr, expr)
            if (seen["error"] if seen["exit"] else seen["value"]) != wanted:
                raise ValueError(f"unexpected oracle answer for {expr}: {seen}")
        located = 0
        for expr in FILES:
            (cwd / "pairs.nix").write_text(expr)
            seen = compare(expr, "pairs.nix", cwd, from_file=True)
            if seen["exit"]:
                raise ValueError(f"oracle rejected {expr}: {seen}")
            located += sum(x is not None for x in seen["value"])
        if located < 5:
            raise ValueError("the oracle reported too few source positions")
    if failures:
        sys.exit("\n".join(failures))
    print(f"{len(CASES)} outcomes and {len(FILES)} files with {located} positions matched {ref.version}")


if __name__ == "__main__":
    main()
