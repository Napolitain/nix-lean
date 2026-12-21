"""Compare Nix path interpolation and check the local filesystem boundary."""
import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, FIXTURES, ROOT, normalized, observe, run, snapshot
from source_oracle import source_sandbox


def native(binary, cwd, expr, *, root=None, impure=True):
    cmd = source_sandbox(str(binary), cwd) + ["eval", "--json", "--read-only",
                                              "--root", str(root or cwd)]
    if impure:
        cmd.append("--impure")
    proc = run(cmd + ["--expr", expr], cwd, 6)
    return observe(proc, False), proc


def spelling(cwd):
    yield '/a/..${"x"}', "/x"
    yield '/a/.${"x"}', "/ax"
    yield '/a/../${"x"}', "/x"
    yield '/a/./${"x"}', "/a/x"
    yield '/${"x"}', "/x"
    yield './tree/.${"src"}', str(cwd / "treesrc")
    yield './tree/./${"src"}', str(cwd / "tree/src")
    yield './tree/../${"treesrc"}', str(cwd / "treesrc")
    yield './tree/..${"src"}', str(cwd) + "src"
    yield './tree//..${"src"}', str(cwd / "tree/..src")
    yield './tree//.${"src"}', str(cwd / "tree/.src")
    yield './tree/${"dir"}/..${"src"}', str(cwd / "tree/dir/..src")
    yield './tree/${"."}${"src"}', str(cwd / "tree/.src")
    yield './${"tree"}/../${"treesrc"}', str(cwd / "treesrc")
    # HOME is explicitly set by the oracle runner, independent of the host.
    yield '~/tree/.${"src"}', str(FIXTURES / "tree/.src")
    yield '~/tree/..${"src"}', str(FIXTURES / "tree/..src")
    yield '~/tree/../${"x"}', str(FIXTURES / "x")
    yield '~/tree/../x', str(FIXTURES / "tree/../x")
    yield '~/tree/./${"src"}', str(FIXTURES / "tree/src")


def consumers():
    yield "read", "builtins.readFile p"
    yield "import", "import p"
    yield "type", "builtins.readFileType p"
    yield "exists", "builtins.pathExists p"
    yield "hash", 'builtins.hashFile "sha256" p'
    yield "path", "builtins.path { path = p; }"
    yield "context", 'let s = "${p}"; in [ s (builtins.getContext s) ]'
    yield "json", "let s = builtins.toJSON p; in [ s (builtins.getContext s) ]"
    for structured in ("false", "true"):
        yield "drv-" + structured, (
            'let d = derivation { name = "prefix"; system = "x86_64-linux"; '
            'builder = "unused"; src = p; __structuredAttrs = ' + structured + '; }; '
            'in [ d.drvPath d.outPath (builtins.getContext d.outPath) ]')


def check(binary, nix, cwd):
    tree = cwd / "tree"
    tree.mkdir()
    (cwd / "treesrc").write_text("42\n")
    (tree / ".src").write_text("41\n")
    (tree / "src").write_text("43\n")
    (tree / "path.nix").write_text('toString (./../tree/.${"src"})\n')
    comparisons = restricted = 0

    def compare(expr, expected=None, *, impure=True):
        nonlocal comparisons
        reference, _ = nix.eval(expr, cwd=cwd, impure=impure, read_only=True)
        if expected is not None and normalized(reference) != normalized(expected):
            raise ValueError(f"{expr}: unexpected Nix observation {reference!r}")
        if expected is None and (reference["exit"] or "value" not in reference):
            raise ValueError(f"{expr}: expected upstream success, got {reference!r}")
        actual, _ = native(binary, cwd, expr, impure=impure)
        if normalized(reference) != normalized(actual):
            raise ValueError(f"{expr}: expected {reference!r}, got {actual!r}")
        comparisons += 1
        return reference

    for literal, path in spelling(cwd):
        compare(f"toString ({literal})", {"exit": 0, "value": path})
    compare("import ./tree/path.nix", {"exit": 0, "value": str(cwd / "treesrc")})
    compare('if true then 42 else ./tree/.${throw "unused"}', {"exit": 0, "value": 42})
    compare('toString (./tree/.${throw "forced"})', {"exit": 1, "error": "throw"})
    compare('if true then 42 else ~/tree/.${"src"}', {"exit": 1, "error": "io"}, impure=False)
    for start in ("./tree/", "~/tree/"):
        first = start + '${builtins.toFile "x" "data"}'
        late = first + '/${throw "late"}'
        compare("builtins.tryEval (" + late + ")", {"exit": 0, "value": {"success": False, "value": False}})
        compare("toString (" + late + ")", {"exit": 1, "error": "throw"})
        compare("toString (" + first + '/${builtins.trace "later" "z"})',
                {"exit": 1, "error": "type", "trace": ["later"]})
        compare("toString (" + first + ")", {"exit": 1, "error": "type"})
    # Binary additions are separate expressions. An inner error wins here.
    compare('builtins.tryEval (./tree + (builtins.toFile "x" "data") + (throw "late"))',
            {"exit": 1, "error": "type"})
    for name, body in consumers():
        # Both candidate files exist. A wrong join can silently succeed, even
        # on a different file under a restricted read root.
        expr = 'let p = ./tree/.${"src"}; in ' + body
        oracle = compare(expr)
        direct = compare("let p = ./treesrc; in " + body)
        if normalized(oracle) != normalized(direct):
            raise ValueError(f"{name}: the interpolated and expected paths select different inputs")
        actual, proc = native(binary, cwd, expr, root=tree)
        if (actual != {"exit": 1, "error": "io"} or proc.out
                or "outside the read root" not in proc.err):
            raise ValueError(f"{name}: expected read-root rejection, got {actual!r}")
        restricted += 1
    allowed = 'builtins.readFile (./tree/./${"src"})'
    actual, _ = native(binary, cwd, allowed, root=tree)
    if actual != compare(allowed, {"exit": 0, "value": "43\n"}):
        raise ValueError("the read root should allow a child of the selected directory")
    print(f"{nix.version}: {comparisons} comparisons, {restricted} read-root refusals, one allowed read")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 6)
    with snapshot(args.binary) as binary, tempfile.TemporaryDirectory() as tmp:
        check(binary, nix, Path(tmp).resolve())


if __name__ == "__main__":
    main()
