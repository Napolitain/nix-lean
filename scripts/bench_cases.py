"""Fixed benchmark programs with independent, typed JSON answers."""

from dataclasses import dataclass
from pathlib import Path
from typing import Optional


@dataclass(frozen=True)
class ExpectedDigest:
    """SHA-256 of the entire normalized value for a large pinned fixture."""
    sha256: str


@dataclass(frozen=True)
class Case:
    name: str
    expr: str
    expected: object
    repeat: int
    vm: bool = False
    lib: bool = False
    encoded: bool = False  # every engine evaluates builtins.toJSON in this case
    seed: Optional[int] = None   # contents of a relative seed.nix file


def add_tree(terms):
    """Balanced source avoids measuring depth limits on a long left spine."""
    while len(terms) > 1:
        terms = ["(" + " + ".join(terms[i:i+2]) + ")" for i in range(0, len(terms), 2)]
    return terms[0]


def fold(body, n):
    return f"builtins.foldl' (sum: item: sum + item) 0 (builtins.genList (n: {body}) {n})"


def suite():
    yield Case("literal", "42", 42, 5000, vm=True)

    # These use the scalar VM too, with each combination of optimization flags.
    nums = range(1, 513)
    tree = add_tree([f"({i} * 3 - 1)" for i in nums])
    yield Case("arithmetic", tree, sum(3*i - 1 for i in nums), 100, vm=True)

    nums = range(256)
    tree = add_tree([f'(if true then {i} * 2 else throw "dormant")' for i in nums])
    yield Case("dead-arms", tree, 2 * sum(nums), 100, vm=True)

    tree = add_tree([f"((x: if x < 128 then x + 7 else x - 5) {i})" for i in nums])
    yield Case("functions", tree, sum(i+7 if i < 128 else i-5 for i in nums), 50, vm=True)

    chain = " ".join(f"x{i} = x{i+1} + 1;" for i in range(192))
    yield Case("forward-refs", f"let {chain} x192 = 1; in x0 + x0", 386, 100, vm=True)

    # Static inputs use no builtins for I/O. Only fixed import cases below read files.
    for n in (2500, 5000, 10000):
        yield Case(f"closures-{n}", "builtins.foldl' (s: f: s + f 7) 0 "
                   f"(builtins.genList (x: y: x + y) {n})", sum(range(n)) + 7*n, 3)
    n = 10000
    yield Case("selection", 'let set = { a.b.c = 7; unused = throw "unused"; }; in '
               + fold("set.a.b.c", n), 7*n, 3)
    yield Case("merge", 'let base = { a = 1; b = 2; v = throw "overridden"; }; in '
               + fold("(base // { v = n; }).v", n), sum(range(n)), 3)
    yield Case("recursion", "let f = n: if n == 0 then 0 else n + f (n - 1); in f 150",
               sum(range(151)), 50)
    yield Case("map-filter", "builtins.foldl' (a: b: a + b) 0 "
               "(builtins.filter (x: x > 5000) (map (n: 2 * n) (builtins.genList (i: i) 16000)))",
               sum(2*i for i in range(16000) if 2*i > 5000), 3)
    yield Case("thunks", fold('let x = n + 1; y = throw "dormant"; in x + x', n),
               n * (n + 1), 3)
    yield Case("interpolate", 'builtins.stringLength (builtins.concatStringsSep ";" '
               '(map (n: "value=${toString n}") (builtins.genList (n: n) 4000)))',
               len(";".join(f"value={i}" for i in range(4000))), 5)

    # Model callPackageWith selecting a few formals from a large package set.
    yield Case("sparse-intersection", """let
      big = builtins.listToAttrs (builtins.genList (n: {name = "x" + toString n; value = n;}) 8192);
      select = i: builtins.intersectAttrs {x3 = null; x4097 = null; missing = i;} big;
    in builtins.foldl' (sum: item: sum + item.x4097) 0 (builtins.genList select 128)""",
               4097 * 128, 3)

    # A fully forced list exercises each serializer. In the next case only the
    # list spine is demanded, so parsing dominates the total evaluation time.
    yield Case("serialize", "builtins.toJSON (builtins.genList (i: { k = i; v = i * 2; }) 1024)",
               [{"k": i, "v": 2*i} for i in range(1024)], 5, encoded=True)
    items = " ".join(f'{{ k = {i}; v = "item{i}"; }}' for i in range(2048))
    yield Case("parse-list", f"builtins.length [ {items} ]", 2048, 50)

    # These run in the locked nixpkgs tree after verification of its NAR hash.
    yield Case("lib-range", "let lib = import ./lib; in "
               "builtins.foldl' (sum: item: sum + item) 0 (lib.range 1 8000)",
               sum(range(1, 8001)), 3, lib=True)
    yield Case("lib-mix", """builtins.toJSON (let lib = import ./lib; in [
        (lib.fix (self: { x = 40; y = self.x + 2; }))
        ((import ./lib).pipe 20 [ (n: n * 2) (n: n + 2) ])
        (lib.filterAttrs (name: _: name != "bad") { ok = true; bad = throw "bad"; })
    ])""", [{"x": 40, "y": 42}, 42, {"ok": True}], 5, lib=True, encoded=True)
    modules = Path(__file__).resolve().parents[1] / "Benchmarks/modules.nix"
    yield Case("lib-modules", modules.read_text().rstrip(), list(range(127, -1, -1)), 3,
               lib=True, encoded=True)

    # Force all 194 UID and 212 GID definitions from an unmodified NixOS module.
    ids = modules.with_name("nixos-ids.nix")
    yield Case("nixos-ids", ids.read_text().rstrip(),
               ExpectedDigest("a2245cd2959743f81766e8df8744dfa4e574293e8ba49f5156a4d5ae909fbd02"),
               3, lib=True, encoded=True)

    # Use the package entry directly. No store operation or drvPath demand
    # is part of this workload. Every engine serializes the same nine fields.
    package = Path(__file__).resolve().parents[1] / "Benchmarks" / "hello.nix"
    for system in ("x86_64-linux", "aarch64-darwin"):
        metadata = dict(name="hello-2.12.3", pname="hello", version="2.12.3",
                        homepage="https://www.gnu.org/software/hello/manual/",
                        description="Program that produces a familiar, friendly greeting",
                        outputName="out", outputs=["out"], system=system, type="derivation")
        yield Case("hello-" + system, f'({package.read_text()}) "{system}"', metadata,
                   2, lib=True, encoded=True)

    # The runner always pairs these cases in order, at the same path.
    for name, seed in [("before-edit", 10), ("after-edit", 11)]:
        yield Case(name, "let seed = import ./seed.nix; in " + fold("n + seed", 4096),
                   sum(range(4096)) + 4096*seed, 3, seed=seed)


if __name__ == "__main__":
    import argparse
    cases = {c.name: c for c in suite()}
    parser = argparse.ArgumentParser(description="Print the exact --expr input for one workload.")
    parser.add_argument("case", choices=cases)
    print(cases[parser.parse_args().case].expr)
