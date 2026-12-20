"""Read-only differential observations of Nix string dependencies."""
import argparse
from collections import Counter
from contextlib import nullcontext
from dataclasses import dataclass
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, ROOT, normalized, snapshot


# These are syntax samples, never objects to open, create, realise or fetch.
HASH = "0" * 32
STORE = "/nix/store/"
PREFIX = STORE + HASH + "-"
PATH = PREFIX + "sample"
DRV = PATH + ".drv"
OTHER = STORE + "1" * 32 + "-other.drv"


def quote(text):
    return json.dumps(text, ensure_ascii=False)


def append(path, fields, value='"abc"'):
    return f'(builtins.appendContext {value} {{ {quote(path)} = {{ {fields} }}; }})'


# Only include this prelude for tests of already constructed contexts. An
# earlier static occurrence of a key can affect symbol order in appendContext.
PRELUDE = """
let
  b = builtins;
  observe = x: [ (b.unsafeDiscardStringContext x) (b.hasContext x) (b.getContext x) ];
  plain = %s;
  drv = %s;
  deep = %s;
  named = %s;
  mixed = %s;
  other = %s;
in
""" % (
    append(PATH, "path = true;"),
    append(DRV, "path = true;"),
    append(DRV, "allOutputs = true;"),
    append(DRV, 'outputs = [ "dev" "out" ];'),
    append(DRV, 'path = true; allOutputs = true; outputs = [ "dev" "out" ];'),
    append(OTHER, "path = true;"),
)


@dataclass(frozen=True)
class Case:
    name: str
    expr: str
    kind: str = "value"
    # Optional independent expectation for the basic constructor cases.
    witness: object = None


def constructors():
    for path, deep, outputs in product((False, True), repeat=3):
        flags = f"{int(path)}{int(deep)}{int(outputs)}"
        attrs = f"path = {str(path).lower()}; allOutputs = {str(deep).lower()}; "
        attrs += 'outputs = [ "out" "dev" "out" ];' if outputs else "outputs = [];"
        entry = {}
        if path:
            entry["path"] = True
        if deep:
            entry["allOutputs"] = True
        if outputs:
            entry["outputs"] = ["dev", "out"]
        yield Case("kinds." + flags, PRELUDE + "observe " + append(DRV, attrs),
                   witness=["abc", bool(entry), {DRV: entry} if entry else {}])
    variants = [
        ("empty-entry", PATH, ""),
        ("ignored-field", PATH, 'unknown = abort "ignored";'),
        ("false-flags", PATH, "allOutputs = false; outputs = [];"),
        ("ordinary", PATH, "path = true;"),
        ("empty-output", DRV, 'outputs = [ "" ];'),
        ("unicode-output", DRV, 'outputs = [ "λ" "雪" "λ" ];'),
        ("punctuation", DRV, 'outputs = [ "*" "foo bar" "x@y" "dir/sub" "^" "=" ];'),
        ("order", DRV, 'outputs = [ "out" "z" "lib" "dev" "lib" "a " "a" ];'),
    ]
    for name, key, attrs in variants:
        yield Case("kinds." + name, PRELUDE + "observe " + append(key, attrs))
    for label, key in [
        ("alphabet", STORE + "0123456789abcdfghijklmnpqrsvwxyz-dummy"),
        ("allowed", PREFIX + "Aa09+-._?="),
        ("leading-hyphen", PREFIX + "-x"),
        ("hidden", PREFIX + ".file"),
        ("three-dots", PREFIX + "..."),
        ("short-drv", PREFIX + ".drv"),
        ("limit", PREFIX + "a" * 211),
        ("trailing-slash", PATH + "/"),
        ("normalize-dot", PATH + "/./"),
        ("normalize-parent", PATH + "/sub/.."),
        ("normalize-component", STORE + "unused/../" + HASH + "-sample"),
        ("normalize-root", "/nix/../" + PATH),
    ]:
        yield Case("key." + label, "builtins.getContext " + append(key, "path = true;"))
    invalid = [
        ("empty", ""), ("relative", PATH[1:]), ("store", STORE),
        ("wrong-root", "/elsewhere/" + HASH + "-sample"), ("child", PATH + "/child"),
        ("short-hash", STORE + HASH[1:] + "-sample"),
        ("long-hash", STORE + HASH + "0-sample"), ("no-dash", STORE + HASH + "sample"),
        ("empty-name", PREFIX), ("dot", PREFIX + "."), ("dots", PREFIX + ".."),
        ("dot-prefix", PREFIX + ".-name"), ("dots-prefix", PREFIX + "..-name"),
        ("long-name", PREFIX + "a" * 212), ("space", PREFIX + "a b"),
        ("unicode", PREFIX + "é"), ("colon", PREFIX + "a:b"), ("percent", PREFIX + "%"),
    ]
    for symbol in ("e", "o", "t", "u", "A", "_", "?"):
        invalid.append(("hash-" + str(ord(symbol)), STORE + symbol + HASH[1:] + "-x"))
    for name, key in invalid:
        yield Case("invalid." + name, append(key, 'path = throw "late";'), "context")


def transformations():
    cases = {
        "discard-text": "observe (b.unsafeDiscardStringContext mixed)",
        "discard-deep": "observe (b.unsafeDiscardOutputDependency deep)",
        "discard-mixed": "observe (b.unsafeDiscardOutputDependency mixed)",
        "discard-named": "observe (b.unsafeDiscardOutputDependency named)",
        "discard-twice": "observe (b.unsafeDiscardOutputDependency (b.unsafeDiscardOutputDependency deep))",
        "discard-coerce": "observe (b.unsafeDiscardOutputDependency { outPath = deep; })",
        "add-deep": "observe (b.addDrvOutputDependencies drv)",
        "add-again": "observe (b.addDrvOutputDependencies deep)",
        "add-dedup": "observe (b.addDrvOutputDependencies (drv + drv))",
        "add-coerce": "observe (b.addDrvOutputDependencies { __toString = _: drv; })",
        "add-roundtrip": "observe (b.addDrvOutputDependencies (b.unsafeDiscardOutputDependency deep))",
        "add-canonical": "observe (b.addDrvOutputDependencies " + append(DRV + "/", "path = true;") + ")",
        "append-old": "observe (b.appendContext plain (b.getContext mixed))",
        "append-self": "observe (b.appendContext mixed (b.getContext mixed))",
        "append-empty": "observe (b.appendContext named {})",
        "roundtrip": 'observe (b.appendContext "abc" (b.getContext (other + mixed + plain)))',
        "canonical": "observe " + append(DRV + "/.", "path = true;", "deep"),
        "sum": "observe (plain + other + deep + named + drv + deep)",
        "interpolate": 'observe "pre-${plain}-${named}-${deep}-end"',
        "empty-interpolation": 'observe "${b.substring 0 0 plain}"',
        "empty-content": "observe " + append(PATH, "path = true;", '""'),
        "coercion": "observe (b.toString [ plain 42 [ deep named ] ])",
        "stringifier": "observe (b.toString { __toString = _: plain; })",
        "out-path": "observe (b.toString { outPath = named; })",
        "to-path": 'observe (b.toPath ("/foo/../" + plain))',
        "basename": 'observe (b.baseNameOf (plain + "/end"))',
        "dirname": 'observe (b.dirOf ("start/" + plain))',
        "substring": "observe (b.substring 1 1 mixed)",
        "substring-empty": "observe (b.substring 0 0 mixed)",
        "substring-tail": "observe (b.substring 1 (-1) deep)",
        "substring-past": "observe (b.substring 99 5 named)",
        "substring-utf8": 'observe (b.substring 0 2 ("é" + plain))',
        "length": "b.stringLength plain",
        "compare": '[ (plain == "abc") (plain == deep) (b.lessThan plain "z") (b.elem named [ plain ]) ]',
        "type": "[ (b.typeOf named) (b.isString deep) (b.isPath drv) ]",
        "separator-empty": "observe (b.concatStringsSep plain [])",
        "separator-one": "observe (b.concatStringsSep named [ deep ])",
        "separator-many": "observe (b.concatStringsSep deep [ plain other ])",
        "unused-pattern": 'observe (b.replaceStrings [ plain ] [ "x" ] "abc")',
        "used-replacement": 'observe (b.replaceStrings [ "x" ] [ mixed ] "xx")',
        "unused-replacement": 'observe (b.replaceStrings [ "x" ] [ mixed ] plain)',
        "empty-replacement": 'observe (b.replaceStrings [ "abc" ] [ "" ] named)',
        "empty-pattern": 'observe (b.replaceStrings [ "" ] [ deep ] plain)',
        "json": "observe (b.toJSON { a = plain; b = [ other deep named ]; })",
        "json-out-path": "observe (b.toJSON { outPath = plain; })",
        "json-stringifier": "observe (b.toJSON { __toString = _: mixed; })",
        "json-roundtrip": "observe (b.fromJSON (b.unsafeDiscardStringContext (b.toJSON plain)))",
        "match": 'map observe (b.match "(a)(bc)" mixed)',
        "split-unmatched": 'map observe (b.split "z" named)',
        "split-match": 'map observe [ (b.head (b.split "b" deep)) (b.elemAt (b.split "b" deep) 2) ]',
        "split-capture": 'map observe (b.elemAt (b.split "(b)" mixed) 1)',
        "discard-key": "{ ${b.unsafeDiscardStringContext plain} = 42; }",
        "trace": "b.trace named (observe mixed)",
        "alias": "[ (__hasContext plain) (__getContext (__unsafeDiscardOutputDependency deep)) ]",
    }
    for name, expr in cases.items():
        yield Case("transform." + name, PRELUDE + expr)


def failures():
    context = {
        "empty": 'b.addDrvOutputDependencies ""',
        "multiline": 'b.addDrvOutputDependencies "a\\nb"',
        "ordinary": "b.addDrvOutputDependencies plain",
        "named": "b.addDrvOutputDependencies named",
        "single-output": "b.addDrvOutputDependencies " + append(DRV, 'outputs = [ "out" ];'),
        "mixed": "b.addDrvOutputDependencies mixed",
        "multiple": "b.addDrvOutputDependencies (drv + other)",
        "non-drv-deep": append(PATH, "allOutputs = true;"),
        "non-drv-output": append(PATH, 'outputs = [ "out" ];'),
        "non-drv-lazy-output": append(PATH, 'outputs = [ (throw "late") ];'),
        "raw-deep-suffix": append(DRV + "/", "allOutputs = true;"),
        "raw-output-suffix": append(DRV + "/.", 'outputs = [ "x" ];'),
        "try-key": "b.tryEval " + append("invalid", ""),
        "try-empty": 'b.tryEval (b.addDrvOutputDependencies "empty")',
        "invalid-before-fields": 'b.appendContext "" { nope = abort "late"; }',
    }
    for name, expr in context.items():
        yield Case("context." + name, PRELUDE + expr, "context")

    types = {
        "append-text": "b.appendContext false {}",
        "append-set": 'b.appendContext "" []',
        "entry": 'b.appendContext "" { "' + DRV + '" = 1; }',
        "path": append(PATH, "path = 1;"),
        "all-outputs": append(DRV, 'allOutputs = "yes";'),
        "outputs": append(DRV, 'outputs = "out";'),
        "output-name": append(DRV, "outputs = [ true ];"),
        "contextual-output-name": append(DRV, "outputs = [ plain ];"),
        "from-json": "b.fromJSON (b.toJSON plain)",
        "match-pattern": 'b.match plain "abc"',
        "split-pattern": 'b.split plain "abc"',
        "add-input": "b.addDrvOutputDependencies null",
        "discard-input": "b.unsafeDiscardOutputDependency false",
        "get-input": "b.getContext { outPath = plain; }",
        "has-input": "b.hasContext 42",
        "dynamic-key": "{ ${plain} = 42; }",
        "selection": "{ abc = 42; }.${plain}",
        "attr-test": "{ abc = 42; } ? ${plain}",
        "get-attr": "b.getAttr plain { abc = 42; }",
        "multiline": 'b.getAttr (plain + "\\nkey") {}',
        "has-attr": "b.hasAttr plain {}",
        "remove": "b.removeAttrs {} [ plain ]",
        "list-to-attrs": "b.listToAttrs [ { name = plain; value = 42; } ]",
        "cat-attrs": "b.catAttrs plain []",
        "attr-pos": "b.unsafeGetAttrPos plain {}",
        "group-by": "b.groupBy (_: plain) [ 42 ]",
        "split-version": "b.splitVersion plain",
        "compare-versions": 'b.compareVersions "1" plain',
        "drv-name": "b.parseDrvName plain",
        "env-name": "b.getEnv plain",
        "find-name": "b.findFile [] plain",
        "find-prefix": 'b.findFile [ { prefix = plain; path = "sample"; } ] "abc"',
        "path-add": "./sample + plain",
        "path-interpolation": "./sample/${plain}",
        "try-eval": "b.tryEval (b.getAttr plain {})",
    }
    for name, expr in types.items():
        yield Case("type." + name, PRELUDE + expr, "type")


def demand():
    cases = [
        ("unused", "value", 'let x = builtins.appendContext "abc" { invalid = {}; }; in 42'),
        ("partial", "value", 'builtins.seq (builtins.appendContext (throw "text")) 42'),
        ("text-first", "throw", 'builtins.appendContext (throw "first") (abort "second")'),
        ("bad-text-first", "type", 'builtins.appendContext 42 (abort "second")'),
        ("force-attrs", "abort", 'builtins.appendContext "" (abort "attrs")'),
        ("path-first", "throw", append(DRV, 'allOutputs = abort "second"; path = throw "first";')),
        ("deep-first", "throw", append(DRV, 'outputs = abort "second"; allOutputs = throw "first";')),
        ("output-order", "throw", append(DRV, 'outputs = [ (throw "first") (abort "second") ];')),
        ("output-type", "type", append(DRV, 'outputs = [ false (abort "late") ];')),
        ("field-order", "value", append(DRV, 'outputs = builtins.trace "names" []; '
             'allOutputs = builtins.trace "all" true; path = builtins.trace "path" true;')),
        ("force-once", "value", 'let x = ' + append(DRV, 'path = builtins.trace "path" true;')
         + '; in [ (builtins.hasContext x) (builtins.getContext x) ]'),
        ("failed-once", "value", 'let x = ' + append(DRV, 'path = builtins.trace "first" (throw "bad");')
         + '; in [ (builtins.tryEval x) (builtins.tryEval x) ]'),
        ("unused-replacement", "value", PRELUDE + 'observe (b.replaceStrings [ "no" ] [ (abort "skip") ] plain)'),
        ("used-replacement", "value", PRELUDE + 'observe (b.replaceStrings [ "a" ] [ (b.trace "once" drv) ] "aaa")'),
        ("context-first", "throw", PRELUDE + 'b.appendContext (throw "first") (b.getContext deep)'),
        ("add-first", "abort", 'builtins.addDrvOutputDependencies (abort "strict")'),
        ("discard-first", "throw", 'builtins.unsafeDiscardOutputDependency (throw "strict")'),
        ("match-order", "type", PRELUDE + 'b.match plain (abort "late")'),
        ("throw-context", "throw", PRELUDE + "throw plain"),
        ("assert-unrelated", "value", PRELUDE + 'if true then observe plain else abort "late"'),
    ]
    for name, kind, expr in cases:
        yield Case("demand." + name, expr, kind)

    # These literals first intern the longer path before its lexical prefix.
    # Trace effects and competing errors make the traversal order observable.
    for index, keys in enumerate(((DRV, PATH), (PATH, DRV))):
        first, second = map(quote, keys)
        begin = 'builtins.appendContext "abc" { '
        fields = f'{first} = builtins.trace "first" {{}}; {second} = builtins.trace "next" {{}};'
        yield Case(f"order.trace-{index}", begin + fields + " }")
        fields = f'{first} = abort "first"; {second} = throw "next";'
        yield Case(f"order.failure-{index}", begin + fields + " }", "abort")

    expr = (f'let unused = {{ {quote(PATH)} = null; }}; in builtins.appendContext "abc" '
            f'{{ {quote(DRV)} = abort "first"; {quote(PATH)} = throw "earlier symbol"; }}')
    yield Case("order.prior-symbol", expr, "throw")


def primary():
    yield from constructors()
    yield from transformations()
    yield from failures()
    yield from demand()


def boundaries():
    # Keep explicit rejections and the known difference in demand separate
    # from successful compatibility observations.
    yield Case("boundary.default", append(PATH, "path = true;"))
    dynamic = append(DRV, 'outputs = [ "a!b" ];')
    yield Case("boundary.dynamic", "builtins.getContext " + dynamic)
    yield Case("boundary.dynamic-whnf", "builtins.seq " + dynamic + " true")


def boundary_check(case, oracle, native):
    read_only = case.name != "boundary.default"
    problems = []
    if read_only:
        observation, proc = oracle.eval(case.expr, read_only=True)
        if case.name == "boundary.dynamic":
            # The pinned oracle reports a disabled feature rather than a
            # language error covered by the normal classifier.
            raw = [json.loads(line[5:]).get("raw_msg", "") for line in proc.err.splitlines()
                   if line.startswith("@nix ")]
            message = "experimental Nix feature 'dynamic-derivations' is disabled"
            if proc.failure or proc.exit != 1 or not any(ANSI.sub("", s).startswith(message) for s in raw):
                problems.append(f"unexpected feature diagnostic: {observation}")
        elif normalized(observation) != normalized({"exit": 0, "value": True}):
            problems.append(f"unexpected Nix forcing result: {observation}")
    if native:
        observation, proc = native.eval(case.expr, read_only=read_only)
        if observation != {"exit": 2, "error": "unsupported"} or proc.out:
            problems.append(f"expected explicit rejection, got {observation}")
    return problems


def evaluate(args, selected, binary):
    oracle = Engine("nix", args.nix, 5)
    native = Engine("interpreter", binary, 5) if binary else None
    metadata = {"nix": oracle.version, "sandbox": sys.platform}
    if binary:
        metadata["nixlean_sha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
    print(normalized(metadata), flush=True)
    results, kinds, failed = Counter(), Counter(), {}

    for case in selected:
        problems = []
        if case.name.startswith("boundary."):
            if native is None and case.name == "boundary.default":
                results["native_only_skipped"] += 1
                continue
            problems = boundary_check(case, oracle, native)
            results["boundaries"] += 1
        else:
            results["primary"] += 1
            reference, _ = oracle.eval(case.expr, read_only=True)
            kind = reference.get("error", "value" if "value" in reference else "invalid")
            kinds[kind] += 1
            if (kind != case.kind or reference["exit"] != int(kind != "value")
                    or "failure" in reference):
                problems.append(f"expected Nix {case.kind}, got {reference}")
            if case.witness is not None and normalized(reference.get("value")) != normalized(case.witness):
                problems.append(f"expected {case.witness}, got {reference}")
            if native:
                actual, _ = native.eval(case.expr, read_only=True)
                if normalized(actual) != normalized(reference):
                    problems.append(f"Nix {reference}, interpreter {actual}")
            if not problems:
                results["matched" if native else "oracle_checked"] += 1
        if problems:
            failed[case.name] = problems
            print(case.name, *problems, file=sys.stderr, flush=True)

    results["failures"] = len(failed)
    summary = {"metadata": metadata, "counts": results, "oracle_outcomes": kinds, "failures": failed}
    print(normalized(results), normalized(kinds))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return int(bool(failed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix", help="upstream executable")
    parser.add_argument("--oracle-only", action="store_true", help="measure Nix without the interpreter")
    parser.add_argument("--report", type=Path, help="write JSON counts and discrepancies")
    parser.add_argument("--case", action="append", metavar="PREFIX", help="select by ID prefix")
    parser.add_argument("--show", metavar="ID", help="print a single expression and exit")
    args = parser.parse_args()
    suite = [*primary(), *boundaries()]
    if len({c.name for c in suite}) != len(suite):
        raise ValueError("duplicate context case identifier")
    if args.show:
        for case in suite:
            if case.name == args.show:
                print(case.expr)
                return 0
        parser.error("unknown identifier")
    selected = [c for c in suite if not args.case or c.name.startswith(tuple(args.case))]
    if not selected:
        parser.error("no matching tests")
    with nullcontext(None) if args.oracle_only else snapshot(args.binary) as binary:
        return evaluate(args, selected, binary)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(f"contexts: {exc}")
