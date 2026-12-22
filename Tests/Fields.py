"""Exercise every independent interpreter switch on the same observations."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
FLAGS = {"--no-shared-ops": "sharedOps", "--no-linear-fields": "linearFields",
         "--no-compact-fields": "compactFields"}
MAP = 'builtins.mapAttrs (n: v: n + toString (v * 2)) { z = 2; a = 1; b = 3; }'
ZIP = 'builtins.zipAttrsWith (n: xs: [n xs]) [{ a = 1; b = 3; } { a = 4; }]'
CASES = (
    (MAP, {"a": "a2", "b": "b6", "z": "z4"}),
    (ZIP, {"a": ["a", [1, 4]], "b": ["b", [3]]}),
    ('builtins.zipAttrsWith (n: xs: xs) [ ]', {}),
    ('builtins.mapAttrs (throw "never") { }', {}),
    ('(builtins.mapAttrs (n: v: n) { a = throw "unused"; }).a', "a"),
    ('let f = x: x; m = builtins.mapAttrs (_: x: x) { a = f; b = f; }; '
     'in [ ([ m.a ] == [ m.b ]) (m.a == m.a) (m.a 42) ]', [False, False, 42]),
    ('let s = builtins.mapAttrs (n: v: builtins.trace n v) { a = 1; b = throw "hidden"; }; '
     'in [ s.a s.a (s ? b) (s.c or 7) ]', [1, 1, True, 7]),
    ('let s = builtins.mapAttrs (n: v: throw n) { a = 1; }; '
     'in map (x: (builtins.tryEval x).success) [ s.a s.a ]', [False, False]),
    ('let f = xs: builtins.mapAttrs (k: v: k + v) xs; '
     'in [ (f { "λ" = "雪"; }) (f { "λ" = "蘭"; }) ]', [{"λ": "λ雪"}, {"λ": "λ蘭"}]),
    ('let z = builtins.zipAttrsWith (n: xs: builtins.head xs) '
     '[{ k = 1; } { k = throw "unused"; }]; in z.k', 1),
    ('let x = builtins.mapAttrs (_: v: v) { a = x.a; }; in x.a', (1, "recursion")),
    ('builtins.zipAttrsWith 0 [ ]', (1, "type")),
    ('(builtins.mapAttrs null { a = 1; }).a', (1, "type")),
    ('builtins.zipAttrsWith (n: xs: throw n) [ { x = 1; } ]', (1, "throw")),
)


def observe(binary, flags, expr, extra, switches=FLAGS):
    cmd = [binary, "eval", "--stats", "--json", *flags, *extra, "--expr", expr]
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=15)
    if res.returncode:
        if res.stdout or res.returncode not in (1, 3):
            raise ValueError(f"unexpected error {res}")
        return (res.returncode, res.stderr.split("error[")[-1].split("]")[0]), res.stderr, {}
    lines = res.stderr.splitlines()
    stats = json.loads(lines.pop())
    for flag, name in switches.items():
        if stats.pop(name) is not (flag not in flags):
            raise ValueError(f"wrong switch {name} in {flags}")
    for key in ("parseNs", "validateNs", "evalNs", "compileNs"):
        stats.pop(key)
    return json.loads(res.stdout), lines, stats


def verify(binary, expr, expected, *extra, switches=FLAGS):
    reference = observe(binary, list(switches), expr, extra, switches)
    if reference[0] != expected:
        raise ValueError(f"wrong reference observation for {expr}: {reference}")
    for mask in itertools.product((False, True), repeat=len(switches)):
        if all(mask):
            continue
        flags = [k for k, off in zip(switches, mask) if off]
        actual = observe(binary, flags, expr, extra, switches)
        if reference != actual:
            raise ValueError(f"{flags} {extra}: {expr} gave {actual}, expected {reference}")
    return reference[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    binary = parser.parse_args().binary
    for expr, expected in CASES:
        verify(binary, expr, expected)
    for head in (MAP, ZIP):
        expr = f"builtins.attrNames ({head})"
        result = ["a", "b", "z"] if head == MAP else ["a", "b"]
        count = verify(binary, expr, result)["cells"]
        verify(binary, expr, result, "--max-cells", str(count))
        for budget in (count - 1, count - len(result) - 1, count - len(result) - 2):
            verify(binary, expr, (3, "resource"), "--max-cells", str(budget))
    for flag in FLAGS:
        result = subprocess.run([binary, "eval", "--engine", "vm", flag, "--expr", "42"],
                                capture_output=True, timeout=10)
        if result.returncode != 2 or flag.encode() not in result.stderr:
            raise ValueError(f"VM accepted {flag}")
    for option in ("--fuel", "--max-depth"):
        verify(binary, MAP, (3, "resource"), option, "2")
    print(f"All eight interpreter modes agree on {len(CASES) + 12} cases including resource boundaries")


if __name__ == "__main__":
    main()
