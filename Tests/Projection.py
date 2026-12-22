"""Bounded differential observations of projections, ancestor sharing and retried errors."""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized

LIX = "nix (Lix, like Nix) 2.95.4"
VM_MODES = ("vm", "vm-no-fold", "vm-no-prune", "vm-no-opt")
UNSUPPORTED = {"exit": 2, "error": "unsupported"}


@dataclass(frozen=True)
class Case:
    name: str
    expr: str
    nix: dict
    lix: dict
    vm: str = "skip"


def observed(value, *trace):
    obs = {"exit": 0, "value": value}
    if trace:
        obs["trace"] = list(trace)
    return obs


def attempts(signature, *trace):
    """T and F are successful Booleans. A dash records a caught failure."""
    assert set(signature) <= set("TF-")
    return observed([{"success": c != "-", "value": c == "T"} for c in signature], *trace)


# The first four comparisons return a Boolean. Three deep demands follow.
# Expected observations are frozen, independent of the live evaluator.
NIX = {
    #                              lambda      child fails  value fails
    "shared":                    ("FTTTTTT", "-TTT---", "-------"),
    "projection":                ("FFFFTTT", "-------", "-------"),
    "retained":                  ("TTTTTTT", "TTTT---", "-------"),
    "parent":                    ("TTTTTTT", "TTTT---", "-TTT---"),
    "copied-parent":             ("TTTTTTT", "TTTT---", "-------"),
    "caught-shared":             ("TTTTTTT", "TTTT---", "----T-T"),
    "caught-projection":         ("FFFFTTT", "-------", "----T-T"),
}
PAYLOADS = (
    ("function", "(x: x)"),
    ("child", '{ leaf = b.trace "child" (throw "bad"); }'),
    ("throw", '(throw "bad")'),
)
PAIRS = (
    # Name, observation class, optional scope, left operand, right operand.
    ("lexical", "shared", "", "f", "f"),
    ("direct", "projection", "", "s.f", "s.f"),
    ("copied", "projection", "", "f", "s.f"),
    ("inherited", "shared", "let inherit (s) f; in ", "f", "f"),
    ("rebound", "projection", "let left = s.f; right = s.f; in ", "left", "right"),
    ("alias", "shared", "let l = s.f; r = l; in ", "l", "r"),
    ("with", "projection", "with { a = s.f; }; ", "a", "a"),
    ("with-lex", "shared", 'with { f = throw "shadow"; }; ', "f", "f"),
    ("rec", "projection", "let r = rec { inherit f; a = f; }; in ", "r.a", "f"),
    ("rec-probe", "retained", "let r = rec { inherit f; a = [ f ]; }; in ", "r.a", "[ f ]"),
    ("rec-override", "projection",
     "let r = rec { inherit f; a = [ f ]; __overrides = { f = s.f; }; }; in ", "r.a", "[ f ]"),
    ("lambda", "projection", "", "(x: x) f", "f"),
    ("capture", "retained", "", "(x: _: [ x ]) f 0", "[ f ]"),
    ("default", "projection", "", "({arg ? s.f}: [ arg ]) {}", "[ f ]"),
    ("pattern", "retained", "", "({f}@a: [ f ]) s", "[ f ]"),
    ("alias-pattern", "projection", "", "({f}@a: [ a.f ]) s", "[ f ]"),
    ("dynamic", "projection", "", 's.${"f"}', "s.f"),
    ("get", "projection", "", 'b.getAttr "f" s', "f"),
    ("source", "retained", "", "b.attrValues s", "[ f ]"),
    ("attr-first", "projection", "", "b.head (b.attrValues s)", "f"),
    ("or", "projection", "", "{}.f or f", "f"),
    ("with-resolved", "projection", "with s; ", "s.f", "f"),
    ("closure-projected", "projection", "", "(x: [ x ]) s.f", "[ f ]"),
    ("try-alias", "caught-shared", "", 'b.attrValues (removeAttrs (b.tryEval f) [ "success" ])', "[ f ]"),
    ("try-copy", "caught-projection", "", "(b.tryEval s.f).value", "f"),
    ("ancestor", "parent", "", "s", "s"),
    ("parent-copy", "copied-parent", "", "(x: x) s", "s"),
    ("projection-copy", "copied-parent", "", "{ a = s; }.a", "s"),
    ("concat", "retained", "", "[ f ] ++ []", "[ f ]"),
    ("cat", "retained", "", 'b.catAttrs "f" [ s ]', "[ f ]"),
    ("inh-copy", "projection", "", "{ inherit (s) f; }", "s"),
    ("inh-outer", "retained", "", "{ inherit f; }", "s"),
    ("inh-rec", "retained", "", "rec { inherit f; }", "s"),
    ("inh-captured", "retained", "", "(x: { inherit x; }) f", "{ x = f; }"),
    ("mk", "retained", "", "(x: { a = x; }) f", "{ a = f; }"),
    ("elem-at", "projection", "", "b.elemAt [ f ] 0", "f"),
)


def lix_matrix(name, kind, payload):
    if name == "rec-override":
        return {"exit": 1, "error": "unsupported"}
    if payload == "function":
        return attempts("TTTTTTT", "root")
    if payload == "child":
        return attempts("TTTT---", "root", "child", "child", "child")
    if kind in ("parent", "copied-parent"):
        return attempts("TTTT---", *(["root"] * 3))
    if kind in ("caught-shared", "caught-projection"):
        return attempts("----T-T", *(["root"] * 11))
    return attempts("-------", *(["root"] * 7))


def matrix():
    for name, kind, scope, lhs, rhs in PAIRS:
        a, b = "(" + lhs + ")", "(" + rhs + ")"
        terms = [f"{a} == {b}", f"[ {a} ] == [ {b} ]", f"b.elem {a} [ {b} ]",
                 f"{{ q = {a}; }} == {{ q = {b}; }}", f"b.deepSeq {a} true",
                 f"b.deepSeq {b} true", f"b.deepSeq {a} true"]
        result = "[ " + " ".join(f"(b.tryEval ({t}))" for t in terms) + " ]"
        for (payload, value), expected in zip(PAYLOADS, NIX[kind]):
            expr = ('let b = builtins; f = b.trace "root" ' + value +
                    '; s = { inherit f; }; in ' + scope + result)
            trace = ("root", "child") if payload == "child" else ("root",)
            yield Case(f"pair.{name}.{payload}", expr, attempts(expected, *trace),
                       lix_matrix(name, kind, payload))


def ancestors():
    for name, expr, mask in (
        ("original", "let a = { f = x: x; }; in [ (a.f == a.f) ([a.f] == [a.f]) ([a] == [a]) ]", "FFT"),
        ("list", "let a = [ (x: x) ]; in [ (builtins.head a == builtins.head a) "
         "([ (builtins.head a) ] == [ (builtins.head a) ]) ([a] == [a]) ]", "FFT"),
        ("primitive", "let a = builtins; in [ (a.map == a.map) ([a.map] == [a.map]) ([a] == [a]) ]", "FFT"),
        ("set-cycle", "let s = rec { x = s; f = y: y; }; in "
         "[ (s == s) (s.x == s) (s.x.f == s.f) ([s.x.f] == [s.f]) ([s.x] == [s]) ]", "TTFFT"),
        ("list-cycle", "let s = [ s (y: y) ]; b = builtins; in [ (s == s) (b.head s == s) "
         "(b.elemAt (b.head s) 1 == b.elemAt s 1) ([ (b.head s) ] == [s]) ]", "TTFT"),
        ("with-inherit", "let f = x: x; in with { k = f; }; "
         "[ ([ k ] == [ k ]) (let inherit k; in [ k ] == [ k ]) ([ f ] == [ f ]) ]", "FTT"),
        ("rec-inherit", "let f = x: x; s = rec { inherit f; alias = f; }; in "
         "[ (s.f == s.alias) ([s.f] == [s.alias]) (builtins.attrValues s == [ f f ]) ]", "FFT"),
        ("update", "let f=x: x; s = { inherit f; }; in [ (s == (s // {})) ([s] == [ (s // {}) ]) "
         "((s // {}).f == f) (builtins.attrValues (s // {}) == [ f ]) ]", "TTFT"),
        ("pattern", "let f = x: x; s = { inherit f; }; in "
         "({ g ? s.f, h ? f }: [ ([g] == [f]) ([h] == [f]) (g == h) ]) {}", "FTF"),
    ):
        mode = "outside" if name in ("original", "list", "primitive", "pattern") else "skip"
        yield Case("ancestor." + name, expr, observed([c == "T" for c in mask]),
                   observed([True] * len(mask)), mode)

    for name, defs, projected in (
        ("set", "x = { inherit bad; }; s = { inherit x; };", "s.x"),
        ("list", "x = [ bad ]; s = [ x ];", "(b.head s)"),
    ):
        expr = ('let bad = b.trace "bad" (throw "bad"); ' + defs +
                ' good = v: (b.tryEval v).success; b = builtins; in '
                '[ (good ([ x ] == [ x ])) (good (x == x)) '
                f'(good ([ {projected} ] == [ {projected} ])) '
                '(good (s == s)) (good ([ s ] == [ s ])) (good (b.deepSeq s true)) ]')
        yield Case("ancestor.failed-" + name, expr, observed([True, False, False, True, True, False], "bad"),
                   observed([True] * 5 + [False], "bad"))
    yield Case("ancestor.mixed", 'let b = builtins; x = [ (b.trace "bad" (throw "bad")) ]; '
               'y = { inherit x; }; z = [ y ]; ok = q: (b.tryEval q).success; in '
               '[ (ok (z == z)) (ok (y == y)) (ok (x == x)) (ok ((b.head z) == (b.head z))) '
               '(ok ((b.head z).x == (b.head z).x)) (ok (b.deepSeq z true)) ]',
               observed([True, True, False, True, False, False], "bad"), observed([True] * 5 + [False], "bad"))
    yield Case("ancestor.list-copy", 'let b = builtins; x = [ (b.trace "leaf" (throw "bad")) ]; '
               'y = (v: v) x; in [ (b.tryEval ([ x ] == [ y ])) (b.tryEval ([ y ] == [ y ])) ]',
               attempts("-T", "leaf"), attempts("TT"))
    yield Case("ancestor.type", 'let bad = builtins.trace "forcing-type" (throw "type"); '
               'x = { type = bad; }; in [ (builtins.tryEval (x == x)) (builtins.tryEval ([ x ] == [ x ])) ]',
               attempts("-T", "forcing-type"), attempts("TT"))


def retries():
    function = 'f = i: b.trace ("call-" + toString i) (throw "stop"); '
    for name, expr, nix_trace, lix_trace in (
        ("shared", function + "r = f 0; s = { inherit r; }; in "
         "[ (b.tryEval r) (b.tryEval s.r) (b.tryEval ((x: x) r)) ]", ["call-0"], ["call-0"] * 3),
        ("fresh", function + "in [ (b.tryEval (f 0)) (b.tryEval (f 1)) (b.tryEval (f 0)) ]",
         ["call-0", "call-1", "call-0"], ["call-0", "call-1", "call-0"]),
        ("select", 's = b.trace "root" { nested = b.trace "level" { leaf = b.trace "leaf" (throw "bad"); }; }; '
         'in [ (b.tryEval s.nested.leaf) (b.tryEval (b.getAttr "leaf" s.nested)) (b.tryEval (b.deepSeq s true)) ]',
         ["root", "level", "leaf"], ["root", "level", "leaf", "leaf", "leaf"]),
        ("assert", 'v = assert b.trace "assert" false; true; attrs = { inherit v; }; '
         'in [ (b.tryEval attrs.v) (b.tryEval v) (b.tryEval attrs.v) ]', ["assert"], ["assert"] * 3),
        ("delayed", 'v = b.trace "bad" (throw "inner"); x = b.trace "x" v; y = b.trace "y" v; '
         'in [ (b.tryEval x) (b.tryEval y) (b.tryEval x) ]',
         ["x", "bad", "y"], ["x", "bad", "y", "bad", "x", "bad"]),
    ):
        yield Case("retry." + name, "let b = builtins; " + expr,
                   attempts("---", *nix_trace), attempts("---", *lix_trace))
    failure = observed({"success": False, "value": False})
    yield Case("retry.unused", 'let b = builtins; in '
               'b.tryEval (assert [ 1 (b.trace "a" 0) ] == [ 0 (b.trace "b" 1) ]; true)', failure, failure)


def scalar():
    for name, expr, expected in (
        ("forward", 'let f = later; later = 21; in f + f', observed(42)),
        ("discard", 'let bad = throw "dormant"; in (u: 7) bad', observed(7)),
        ("shadow", 'let x = 20; y = x; in (x: y + x) 22', observed(42)),
        ("conditional", 'let y = throw "unused"; in if (x: x == x) 1 then 42 else y', observed(42)),
        ("force", 'let x = throw "bad"; y = x; in y == y', {"exit": 1, "error": "throw"}),
        ("capture", '((x: (y: x + y) 22) 20)', observed(42)),
        ("argument", 'let x = 40; in (x: (y: x + y) x) 21', observed(42)),
        ("dead-error", 'let x = throw "inactive"; y = x; in true || (y == y)', observed(True)),
    ):
        yield Case("scalar." + name, expr, expected, expected, "scalar")
    for name, expr, expected in (
        ("dormant", "if true then 42 else { f = x: x; }.f", 42),
        ("cycle", "let x = x; in true", True),
        ("indirect", "let f = x: x; in f 42", 42),
        ("fallback", "with { x = 42; }; x", 42),
    ):
        yield Case("outside." + name, expr, observed(expected), observed(expected), "outside")


def cases():
    yield from matrix()
    yield from ancestors()
    yield from retries()
    yield from scalar()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, action="append", help="repeat to verify each release")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--lix", default=os.environ.get("LIX"))
    parser.add_argument("--case", action="append", help="run a matching ID prefix")
    parser.add_argument("--show", help="print one exact expression and exit")
    args = parser.parse_args()
    probes = list(cases())
    if len(set(p.name for p in probes)) != len(probes) or len(probes) != 140:
        parser.error("duplicate or missing probe")
    if args.show:
        case = next((p for p in probes if p.name == args.show), None)
        if case is None:
            parser.error("unknown case")
        print(case.expr)
        return
    if args.case:
        probes = [p for p in probes if any(p.name.startswith(s) for s in args.case)]
        if not probes:
            parser.error("no matching cases")
    engines = {"nix": Engine("nix", args.nix, 6)}
    if args.lix:
        engines["lix"] = Engine("lix", args.lix, 6)
        if engines["lix"].version != LIX:
            parser.error("expected " + LIX)
    else:
        print("LIX absent, skipping the Lix-specific observations")
    binaries = args.binary or [ROOT / ".lake/build/bin/nixlean"]
    for i, binary in enumerate(binaries):
        for name in ("interpreter", *VM_MODES):
            engines[f"build-{i+1}/{name}"] = Engine(name, binary, 6)
    digests = {p: hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in {e.binary for e in engines.values()}}
    for key, engine in engines.items():
        if engine.name in ("nix", "lix", "interpreter"):
            print(key, engine.version, digests[engine.binary], flush=True)
    total, errors, diffs = Counter(), 0, Counter()
    for probe in probes:
        observed_nix = None
        for key, engine in engines.items():
            if engine.name in VM_MODES and probe.vm == "skip":
                continue
            actual, _ = engine.eval(probe.expr)
            expected = probe.nix
            if key == "nix":
                observed_nix = actual
            elif key == "lix":
                expected = probe.lix
                if normalized(actual) != normalized(observed_nix):
                    diffs[probe.name.split(".")[0]] += 1
            elif engine.name in VM_MODES and probe.vm == "outside":
                expected = UNSUPPORTED
            total[key] += 1
            if normalized(actual) != normalized(expected):
                errors += 1
                print(key, probe.name, "expected", normalized(expected), "got", normalized(actual), flush=True)
    if any(hashlib.sha256(Path(p).read_bytes()).hexdigest() != h for p, h in digests.items()):
        sys.exit("executable changed during the suite")
    print("Observations", dict(total), "Lix differences from Nix", dict(diffs), "mismatches", errors)
    if errors:
        sys.exit(1)


if __name__ == "__main__":
    main()
