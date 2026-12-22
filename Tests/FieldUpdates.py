"""Check source locations, group order, sharing and resource boundaries."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from Fields import verify

ROOT = Path(__file__).resolve().parents[1]
FLAGS = {"--no-sparse-sites": "sparseSites", "--no-seed-zip": "seedZip", "--no-alter-zip": "alterZip"}
ZIP = "builtins.zipAttrsWith (_: xs: xs)"
A = '{ a = 1; b = "bee"; empty = null; }'
CASES = (
    (f"{ZIP} [ ]", {}),
    (f"{ZIP} [{{}} {{}}]", {}),
    (f"{ZIP} [{{}} {A} {{}} {{ a = 2; }} {A}]",
     {"a": [1, 2, 1], "b": ["bee", "bee"], "empty": [None, None]}),
    (f'{ZIP} [{{ "雪" = true; }} {{ "" = false; }}]', {"雪": [True], "": [False]}),
    ("let x = { z = builtins.trace \"once\" 2; }; in " + ZIP + " [x x x]", {"z": [2, 2, 2]}),
    ("let f = x: x; s = { inherit f; }; g = (" + ZIP + " [s s]).f; "
     "in [ (g == [ f f ]) ((builtins.head g) 42) ]", [True, 42]),
    ("let x = { z = throw \"hidden\"; }; in builtins.attrNames (" + ZIP + " [x x])", ["z"]),
    ('builtins.zipAttrsWith (k: xs: k) [{z=throw "hidden";} {z=abort "bad";}]', {"z": "z"}),
    ('builtins.zipAttrsWith (_: xs: builtins.head xs) [{z=42;} {z=abort "unused";}]', {"z": 42}),
    ('builtins.zipAttrsWith (_: xs: 0) [ {} (throw "early") (abort "late") ]', (1, "throw")),
    ('builtins.zipAttrsWith null (throw "later")', (1, "type")),
    ('builtins.zipAttrsWith (_: xs: xs) [ {} 42 ]', (1, "type")),
    ('{ a = abort "unused"; b = 2; c = 3; d = 4; } // { a = 1; }', {"a": 1, "b": 2, "c": 3, "d": 4}),
    ('(rec { a = 1; b = a; c = 0; d = 0; __overrides = { a = 42; }; }).b', 42),
    ('(abort "left") // (throw "first")', (1, "throw")),
    ('builtins.listToAttrs [{name="a";} {name=throw "first";}]', (1, "throw")),
    ('builtins.listToAttrs [{name="a";} {name="a";value=1;}]', (1, "missing")),
    ('builtins.listToAttrs [{name="a";} (abort "stop")]', (1, "abort")),
    ('builtins.listToAttrs [{name="a";value=42;} {name="a";}]', {"a": 42}),
    ('builtins.listToAttrs [{name="a";value=42;} {name=throw "still strict";}]', (1, "throw")),
    ('let pair = { name = "a"; value = throw "unused"; }; in '
     'builtins.attrNames (builtins.listToAttrs [pair pair])', ["a"]),
)


def positions():
    for n in (1, 3, 4, 5, 15, 16, 17, 256):
        fields = "\n".join(f'x{i} = abort "unforced";' for i in range(n))
        for right in ('{ x0 = 2; }', 'builtins.listToAttrs [ { name = "x0"; value = 2; } ]',
                      'builtins.mapAttrs (_: v: v) { x0 = abort "unused"; }',
                      'builtins.listToAttrs [{name="x0"; value=1;} {name="x0"; value=2;}]',
                      '{ x1 = 1; y = 2; z = 3; w = 4; }'):
            yield f"""let
left = {{
{fields}
}};
right = {right};
merged = left // right;
in [ (builtins.unsafeGetAttrPos "x0" left) ] ++
   map (name: builtins.unsafeGetAttrPos name merged) ["x0" "x1" "x{n - 1}" "absent" "y"]"""


def oracle(binary, path):
    sys.path.insert(0, str(ROOT / "scripts"))
    from nix_oracle import Engine, normalized, snapshot
    ref = Engine("nix", path, 12)
    with snapshot(binary) as exe, tempfile.TemporaryDirectory() as work:
        native = Engine("interpreter", exe, 12)
        cwd = Path(work).resolve()
        name = "merge.nix"
        count = 0
        for expr, _ in CASES:
            expected, _ = ref.eval(expr)
            observed, _ = native.eval(expr)
            if "failure" in expected or normalized(observed) != normalized(expected):
                raise ValueError(f"{expr}: {observed} vs {expected}")
            count += 1
        for expr in positions():
            (cwd / name).write_text(expr)
            expected, _ = ref.eval(name, cwd, from_file=True)
            actual, _ = native.eval(name, cwd, from_file=True)
            if expected["exit"] or normalized(actual) != normalized(expected):
                raise ValueError(f"source positions {count}: {actual} vs {expected}")
            if not any(x and x["file"] == str(cwd / name) for x in expected["value"]):
                raise ValueError("the oracle omitted file locations")
            count += 1
    print(f"{count} comparisons against {ref.version}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--oracle", action="store_true")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    for expr, expected in CASES:
        verify(binary, expr, expected, switches=FLAGS)
    expr = f"builtins.attrNames ({ZIP} [{A} {A} {{ z = 0; }}])"
    keys = ["a", "b", "empty", "z"]
    cells = verify(binary, expr, keys, switches=FLAGS)["cells"]
    for cap in range(cells - 12, cells + 1):
        wanted = keys if cap == cells else (3, "resource")
        verify(binary, expr, wanted, "--max-cells", str(cap), switches=FLAGS)
    for flag in FLAGS:
        p = subprocess.run([binary, "eval", "--engine", "vm", flag, "--expr", "42"],
                           capture_output=True, timeout=10)
        if p.returncode != 2 or flag.encode() not in p.stderr:
            raise ValueError(f"VM accepted {flag}")
    with tempfile.TemporaryDirectory() as d:
        source = Path(d).resolve() / "merge.nix"
        for expr in positions():
            source.write_text(expr)
            outputs = []
            for switches in ([], ["--no-sparse-sites"]):
                raw = subprocess.check_output([binary, "eval", "--json", "--root", source.parent,
                                               "--file", source, *switches], timeout=10)
                outputs.append(json.loads(raw))
            if outputs[0] != outputs[1] or not any(outputs[0]):
                raise ValueError(f"wrong position in {expr}: {outputs}")
    print(f"All eight update configurations agree on {len(CASES) + 14} cases, "
          f"plus {sum(1 for _ in positions())} source file comparisons")
    if args.oracle:
        oracle(binary, args.nix)


if __name__ == "__main__":
    main()
