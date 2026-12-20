"""Differential probes for nested equality, sharing and call-by-need."""
import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized, snapshot


# Each expression denotes [f] when f is an ordinary value. Whether the
# element still shares the binding for f is the question under test.
TRANSFORMS = {
    "variable": "[ f ]",
    "alias": "let alias = f; in [ alias ]",
    "alias-chain": "let one = f; two = one; in [ two ]",
    "alias-forward": "let one = two; two = f; in [ one ]",
    "alias-inherit": "let inherit f; in [ f ]",
    "alias-inherit-from": "let inherit ({ member = f; }) member; in [ member ]",
    "alias-with": "with { member = f; }; [ member ]",
    "alias-shadow": "with { f = abort \"shadow\"; }; [ f ]",
    "alias-if": "[ (if true then f else abort \"skipped\") ]",
    "alias-assert": "[ (assert true; f) ]",
    "alias-let": "[ (let g = f; in g) ]",
    "alias-seq": "[ (b.seq 0 f) ]",
    "closure": "(arg: [ arg ]) f",
    "closure-return": "[ ((arg: arg) f) ]",
    "closure-capture": "(arg: _: [ arg ]) f 0",
    "closure-shadow": "(arg: f: [ arg ]) f (abort \"shadow\")",
    "closure-selected": "(arg: [ arg ]) { a = f; }.a",
    "closure-default": "({ arg ? f }: [ arg ]) {}",
    "closure-default-via": "({ arg ? args.z, ... }@args: [ arg ]) { z = f; }",
    "closure-required": "({ arg }: [ arg ]) { arg = f; }",
    "closure-args": "({ ... }@args: b.attrValues args) { arg = f; }",
    "closure-functor": "{ __functor = self: arg: [ arg ]; } f",
    "closure-functor-self": "{ __functor = self: _: b.attrValues (removeAttrs self [ \"__functor\" ]); inherit f; } 0",
    "select": "[ { a = f; }.a ]",
    "select-default": "[ ({}.a or f) ]",
    "select-nested": "[ { a.b = f; }.a.b ]",
    "select-get": "[ (b.getAttr \"f\" { inherit f; }) ]",
    "select-head": "[ (b.head [ f ]) ]",
    "select-index": "[ (b.elemAt [ f ] 0) ]",
    "select-try": "[ (b.tryEval f).value ]",
    "select-fold": "[ (b.foldl' (_: arg: arg) null [ f ]) ]",
    "attrs": "b.attrValues { inherit f; }",
    "attrs-alias": "b.attrValues { arg = f; }",
    "attrs-dynamic": "let key = \"arg\"; in b.attrValues { ${key} = f; }",
    "attrs-rec": "b.attrValues (rec { arg = f; })",
    "attrs-inherit-from": "b.attrValues { inherit ({ inherit f; }) f; }",
    "attrs-merge-left": "b.attrValues ({ arg = f; } // {})",
    "attrs-merge-right": "b.attrValues ({ arg = abort \"hidden\"; } // { arg = f; })",
    "attrs-remove": "b.attrValues (b.removeAttrs { inherit f; skip = abort \"unused\"; } [ \"skip\" ])",
    "attrs-intersect": "b.attrValues (b.intersectAttrs { f = abort \"unused\"; } { inherit f; })",
    "attrs-intersect-small": "b.attrValues (b.intersectAttrs { f = 0; } { a = 0; inherit f; z = 1; })",
    "attrs-intersect-large": "b.attrValues (b.intersectAttrs { a = 0; f = 1; z = 2; } { inherit f; })",
    "attrs-map": "b.attrValues (b.mapAttrs (_: v: v) { inherit f; })",
    "attrs-map-pack": "(b.mapAttrs (_: v: [ v ]) { inherit f; }).f",
    "attrs-zip": "(b.zipAttrsWith (_: vs: vs) [ { inherit f; } ]).f",
    "attrs-zip-head": "b.attrValues (b.zipAttrsWith (_: vs: b.head vs) [ { inherit f; } ])",
    "attrs-cat": "b.catAttrs \"f\" [ {} { inherit f; } ]",
    "attrs-list": "b.attrValues (b.listToAttrs [ { name = \"a\"; value = f; } ])",
    "attrs-list-first": "b.attrValues (b.listToAttrs [ { name = \"a\"; value = f; } { name = \"a\"; value = abort \"late\"; } ])",
    "attrs-rec-alias": "b.catAttrs \"arg\" [ (rec { inherit f; arg = f; }) ]",
    "attrs-overrides": "b.catAttrs \"arg\" [ (rec { inherit f; arg = f; __overrides = {}; }) ]",
    "attrs-override-inherit": "b.catAttrs \"arg\" [ (rec { arg = abort \"hidden\"; __overrides = { arg = f; }; }) ]",
    "list-append-left": "[ f ] ++ []",
    "list-append-right": "[] ++ [ f ]",
    "list-tail": "b.tail [ (abort \"unused\") f ]",
    "list-concat": "b.concatLists [ [] [ f ] [] ]",
    "list-concat-map": "b.concatMap (x: [ x ]) [ f ]",
    "list-map": "b.map (x: x) [ f ]",
    "list-map-twice": "b.map (x: x) (b.map (x: x) [ f ])",
    "list-map-pack": "b.concatLists (b.map (x: [ x ]) [ f ])",
    "list-filter": "b.filter (_: true) [ f ]",
    "list-sort": "b.sort (_: _: abort \"comparison\") [ f ]",
    "list-gen": "b.genList (_: f) 1",
    "list-group": "(b.groupBy (_: \"group\") [ f ]).group",
    "list-partition": "(b.partition (_: true) [ f ]).right",
    "list-fold-input": "b.foldl' (_: v: [ v ]) [] [ f ]",
    "list-fold-initial": "b.foldl' (v: _: [ v ]) f [ 0 ]",
    "list-fold-identity": "b.foldl' (v: _: v) [ f ] [ 0 1 ]",
    "list-fold-copied": "b.foldl' (v: i: if i == 0 then v else [ v ]) f [ 0 1 ]",
    "list-closure": "b.catAttrs \"f\" (b.genericClosure { startSet = [ { key = 0; inherit f; } ]; operator = _: []; })",
}


# A successful tryEval establishes WHNF only. Use separate observations to
# demand the spine, the element, and a descendant of the element.
OBSERVERS = {
    "function": (
        'b.trace "source" (q: q)',
        '[ (xs == [ f ]) (b.elem f xs) ([ xs ] == [ [ f ] ]) (xs == xs) ]'),
    "failure": (
        'b.trace "source" (throw "bad")',
        '[ (ok xs) (ok (b.length xs)) (ok ([ xs ] == [ xs ])) (ok (xs == xs)) '
        '(ok (b.head xs)) (ok f) ]'),
    "descendant": (
        'b.trace "source" { leaf = b.trace "leaf" (throw "bad"); }',
        '[ (ok (xs == [ f ])) (ok (b.elem f xs)) (ok (xs == xs)) '
        '(ok (b.deepSeq xs true)) (ok (b.deepSeq f true)) ]'),
}


def matrix():
    for label, expr in TRANSFORMS.items():
        for name, (source, body) in OBSERVERS.items():
            yield f"{label}.{name}", (
                "let b = builtins; ok = arg: (b.tryEval arg).success; "
                f"f = {source}; xs = {expr}; in {body}")


def repeated():
    # Delayed applications can fail independently of their inputs. Reaching
    # the same application through a second projection must not run it twice.
    for name, expr, first, second in (
        ("map", "b.map fail [ 0 ]", "b.head x", "b.elemAt x 0"),
        ("generator", "b.genList fail 1", "b.head x", "b.deepSeq x true"),
        ("map-attrs", 'b.mapAttrs (_: fail) { a = 0; }', "x.a", 'b.getAttr "a" x'),
        ("map-name", 'b.mapAttrs (n: fail n) { a = 0; }', "x.a", "b.deepSeq x true"),
        ("zip", "b.zipAttrsWith (_: fail) [ { a = 0; } ]", "x.a", "b.head (b.attrValues x)"),
        ("let", "let y = fail 0; in { a = y; z = y; }", "x.a", "x.z"),
        ("inherit", "{ inherit (fail 0) a z; }", "x.a", "x.z"),
        ("pattern", "({ a ? fail 0, z ? a }: { inherit a z; }) {}", "x.a", "x.z"),
        ("closure", "(v: _: { a = v; z = v; }) (fail 0) 0", "x.a", "x.z"),
        ("projection", "{ a = fail 0; }", "x.a", "({} // x).a"),
        ("assert", "assert b.trace \"first\" false; 0", "x", "x"),
        ("distinct", "{ a = fail 0; z = fail 0; }", "x.a", "x.z"),
    ):
        yield f"repeated.{name}", (
            'let b = builtins; fail = _: b.trace "first" (throw "bad"); '
            f"ok = arg: (b.tryEval arg).success; x = {expr}; "
            f"in [ (ok ({first})) (ok ({second})) (ok ({first})) ]")


def assertions():
    # A failed syntactic equality gets an extra comparison when Nix builds
    # its diagnostic. The same test inside a variable has a different shape.
    for name, condition in (
        ("direct", '(b.trace "left" 0) == (b.trace "right" 1)'),
        ("nested", '[ (b.trace "leaf" 0) ] == [ 1 ]'),
        ("lambda", '{ f = b.trace "field" (q: q); } == { f = q: q; }'),
        ("memoized", '(b.trace "outer" shared) == 1'),
        ("variable", 'let failed = (b.trace "inner" 0) == 1; in failed'),
        ("success", '(b.trace "only" 0) == 0'),
        ("negated", '(b.trace "only" 0) != 0'),
        ("error", '(b.trace "only" (throw "before comparison")) == 1'),
    ):
        yield f"assert.{name}", (
            'let b = builtins; shared = b.trace "shared" 0; '
            f'in (b.tryEval (assert ({condition}); true)).success')


def comparisons():
    # Compare call order as well as the sorted values. A strictness difference
    # can force a previously unused error in a comparator closure.
    for n in (3, 16, 17, 34):
        for label, order in (
            ("ascending", range(1, n + 1)),
            ("descending", range(n, 0, -1)),
            ("mixed", [(i * 13 + 7) % n for i in range(n)]),
        ):
            values = " ".join(map(str, order))
            yield f"sort.{label}-{n}", (
                'builtins.sort (x: y: builtins.trace "${toString x}<${toString y}" '
                f'(x < y)) [ {values} ]')
    for label, order, pair in (
        ("unused", "1 2 3", "x == 3 && y == 1"),
        ("required", "3 2 1", "x == 1 && y == 3"),
    ):
        yield f"sort.{label}", (
            'let err = builtins.trace "forced" (throw "bad"); '
            f'in builtins.sort (x: y: if {pair} then err else x < y) [ {order} ]')


def rendering():
    for label, expr in (
        ("set", "{ z = 1; }"),
        ("list", "[ 1 ]"),
        ("large-list", "[ 1 2 3 ]"),
        ("cycle", "[ x ]"),
        ("empty", "[]"),
        ("empty-set", "{}"),
        ("lambda", "y: y"),
        ("primitive", "map"),
        ("partial", "map (y: y)"),
    ):
        yield f"render.{label}", (
            f"let x = {expr}; in builtins.seq x (builtins.trace [ x x ] 42)")
    yield "render.unforced-empty", "let x = []; in builtins.trace [ x [] ] 42"
    yield "render.failed", ('let x = throw "bad"; in builtins.seq (builtins.tryEval x) '
                            '(builtins.trace [ x ] 42)')
    yield "render.constants", 'let a=1; b=2.5; c="abc"; in builtins.trace [ a b c ] 42'
    yield "render.constants-via", 'let a=1; b=a; c=b; in builtins.trace [ a b c ] 42'
    yield "render.values", 'let a=[]; b={}; c=true; d=null; in builtins.trace [ a b c d ] 42'
    yield "render.active-list", "let x = builtins.trace [ x ] 42; in builtins.trace [ x ] x"
    yield "render.active-set", "let x = builtins.trace { inherit x; } 42; in x"
    yield "render.root-list", "let x = [ x ]; in builtins.trace x 42"
    yield "render.root-set", "let x = { next=x; }; in builtins.trace x 42"
    yield "render.siblings", ("let x = { a=1; }; in builtins.seq x "
                              "(builtins.trace { a=x; b=x; } 42)")
    yield "render.distinct", ("let x = { z=1; }; y = { z=1; }; in builtins.seq x "
                              "(builtins.seq y (builtins.trace [ x y ] 42))")
    yield "render.floats", "builtins.trace [ 0.0 0.5 1.0 3.14159265358979 1234567.89 0.000000321 1.0e15 ] 42"
    for label, expr in (("list", "[ 1 2 3 ]"), ("set", "{ z = 1; }")):
        yield f"render.copied-{label}", (f"let x = {expr}; y = (v: v) x; in "
                                         "builtins.seq y (builtins.trace [ x y ] 42)")

    for label, rhs in (("update-left", "{} // x"), ("update-right", "x // {}"),
                       ("remove", "builtins.removeAttrs x []")):
        yield f"render.{label}", (
            f"let x = {{ z = 1; }}; y = {rhs}; in builtins.deepSeq y (builtins.trace [ x y ] 42)")
    yield "render.curried", "let f = a: b: a; in builtins.trace (f 1) 42"
    yield "render.anonymous", "let f = x: x; in builtins.trace (f: f) 42"
    yield "render.conditional", "let f = if true then (a: a) else null; in builtins.trace f 42"
    yield "render.assigned", "builtins.trace ({ important = x: x; }).important 42"


def suite():
    for name, expr in matrix():
        yield f"matrix.{name}", expr
    yield from repeated()
    yield from assertions()
    yield from comparisons()
    yield from rendering()


def expected(name, outcome):
    if name == "sort.required":
        return outcome == {"exit": 1, "trace": ["forced"], "error": "throw"}
    if outcome["exit"] != 0 or "value" not in outcome or "failure" in outcome:
        return False
    if name.startswith("matrix."):
        observer = name.rsplit(".", 1)[1]
        traces = ["source", "leaf"] if observer == "descendant" else ["source"]
        size = {"function": 4, "failure": 6, "descendant": 5}[observer]
        values = outcome["value"]
        return (outcome.get("trace") == traces and isinstance(values, list)
                and len(values) == size and all(type(v) is bool for v in values))
    if name.startswith("repeated."):
        traces = ["first"] * (2 if name == "repeated.distinct" else 1)
        return normalized(outcome) == normalized({"exit": 0, "trace": traces, "value": [False] * 3})
    if name.startswith("assert."):
        return outcome["value"] is (name == "assert.success")
    if name.startswith("render."):
        return outcome["value"] == 42 and bool(outcome.get("trace"))
    if name == "sort.unused":
        return outcome == {"exit": 0, "value": [1, 2, 3]}
    size = int(name.rsplit("-", 1)[1])
    start = 0 if name.startswith("sort.mixed-") else 1
    return bool(outcome.get("trace")) and outcome["value"] == list(range(start, start + size))


def evaluate(args, selected, binary):
    nix = Engine("nix", args.nix, 5)
    native = Engine("interpreter", binary, 5) if binary else None
    metadata = {"nix": nix.version, "sandbox": sys.platform}
    if binary:
        metadata["nixlean_sha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
    print(normalized(metadata), flush=True)
    counts, groups, differences = Counter(), {}, {}
    for name, expr in selected:
        reference, _ = nix.eval(expr)
        actual = native.eval(expr)[0] if native else None
        if not expected(name, reference):
            result = "oracle_failures"
        elif not native:
            result = "oracle_checked"
        elif normalized(reference) == normalized(actual):
            result = "matched"
        else:
            result = "mismatches"
        if result not in ("matched", "oracle_checked"):
            differences[name] = {"nix": reference, "interpreter": actual, "classification": result}
            print(name, result, normalized(differences[name])[:400], file=sys.stderr, flush=True)
        counts[result] += 1
        counts["cases"] += 1
        groups.setdefault(name.split(".", 1)[0], Counter())[result] += 1
    print(normalized(counts), normalized(groups))
    if args.report:
        report = {"metadata": metadata, "counts": counts, "groups": groups, "differences": differences}
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return int(bool(counts["oracle_failures"] or counts["mismatches"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix", help="pinned upstream executable")
    parser.add_argument("--show", metavar="ID", help="print the exact test expression")
    parser.add_argument("--case", action="append", metavar="PREFIX", help="select by ID prefix")
    parser.add_argument("--oracle-only", action="store_true", help="check the upstream observations")
    parser.add_argument("--report", type=Path, help="write JSON counts and all differences")
    args = parser.parse_args()
    cases = list(suite())
    if len(cases) != len(dict(cases)):
        parser.error("duplicate identifier")
    if args.show:
        if args.show not in dict(cases):
            parser.error("unknown identifier")
        print(dict(cases)[args.show])
        return 0
    selected = [(name, expr) for name, expr in cases if not args.case or name.startswith(tuple(args.case))]
    if not selected:
        parser.error("no matching tests")
    with nullcontext(None) if args.oracle_only else snapshot(args.binary) as binary:
        return evaluate(args, selected, binary)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError) as exc:
        sys.exit(f"sharing: {exc}")
