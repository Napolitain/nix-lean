"""Additional pure feature workloads. No timings, file access or store registration."""
import hashlib
import json

from bench_cases import Case, add_tree

MAX_BYTES = 110 * 1024
INS = "instructions"
L1 = "L1-dcache-load-misses"
BRANCH = "branch-misses"
SOURCE = "/nix/store/" + "0" * 32 + "-context-probe"
COMPARE = {
    "calls-curried": "--no-shared-ops",
    "calls-partial": "--no-shared-ops",
    "attrs-dense": "--no-fast-intersect",
    "numbers-guard": "--no-fold",
}


def generated(body, count, prefix=""):
    return f"{prefix}builtins.genList (n: {body}) {count}"


def calls(scale, add):
    n = 1024 * scale
    answer = [i + 21 for i in range(n)]
    fun = "let f = a: b: c: c + a * b; "
    pattern = ("let bias = 4; f = args@{ x, step ? 3, mult ? step + bias, ... }: "
               "args.x + step * mult; in ")
    for name, prefix, body, prediction in (
        ("curried", fun + "in ", "f 3 7 n",
         "Applying all three arguments on each item should cost more than sharing the first two."),
        ("partial", fun + "g = f 3 7; in ", "g n",
         "Reusing the captured frame should reduce instructions relative to curried calls."),
        ("explicit", pattern, 'f { x = n; step = 3; mult = 7; other = throw "unused"; }',
         "Explicit literals should avoid the arithmetic in dependent defaults."),
        ("defaults", pattern, 'f { x = n; other = throw "unused"; }',
         "Resolving the sibling formal and captured bias should exceed explicit argument work."),
        ("functor", "let f = { __functor = self: x: x + self.bias; bias = 21; }; in ", "f n",
         "Functor lookup and passing the receiver should cost more than a shared partial call."),
    ):
        add("calls", name, generated(body, n, prefix), answer.copy(), n, "results", INS, prediction)
    args = 'let f = { x, y ? throw "unused", ... }: x; in '
    reflect = '(builtins.functionArgs f).${if builtins.bitAnd n 1 == 0 then "x" else "y"}'
    add("calls", "formals", generated(reflect, n, args), [bool(i & 1) for i in range(n)],
        n, "signature queries", INS,
        "Caching a function signature should reduce repeated set construction per query.")


def demand(scale, add):
    n = 1024 * scale
    nested = "{ a = [ n (n + 1) ]; z.child = n * 2; }"
    for name, op, prediction in (
        ("shallow", "seq", "Leaving the list and nested field suspended should beat deepSeq."),
        ("deep", "deepSeq", "Success requires traversing both nested branches, unlike seq."),
    ):
        add("demand", name, generated(f"builtins.{op} {nested} n", n), list(range(n)),
            n, "sets", INS, prediction)
    cycle = "let s = rec { again = s; value = n; }; in builtins.deepSeq s s.again.value"
    add("demand", "cycle", generated(cycle, n), list(range(n)), n, "recursive sets", INS,
        "A visited set should keep cycles finite and total traversal close to linear.")
    ok = "builtins.bitAnd n 3 == 0"
    answers = [dict(success=i % 4 == 0, value=i if i % 4 == 0 else False) for i in range(n)]
    for name, code, prediction in (
        ("assert", f"assert {ok}; n", "Checking the assertion should avoid forcing a throw message."),
        ("throw", f'if {ok} then n else throw ("item " + toString n)',
         "Coercing a different message on each failure should cost more than the assertion."),
    ):
        add("demand", name, generated("builtins.tryEval (" + code + ")", n),
            answers.copy(), n, "attempts", INS, prediction)
    k = 128 * scale
    closure = """map (x: x.key) (builtins.genericClosure {
      startSet = [ { key = 0; } ];
      operator = x: if x.key + 1 < %d then [ x { key = x.key + 1; } ] else [ x ];
    })""" % k
    add("demand", "closure", closure, list(range(k)), k, "distinct keys", INS,
        "Indexed duplicate checks should grow more slowly than a quadratic scan.")


def attrs(scale, add):
    n = 1024 * scale
    key = '"k" + toString n'
    fields = generated('{ name = ' + key + '; value = n; }', n)
    scope = "let xs = builtins.listToAttrs (" + fields + "); in "
    add("attrs", "get", generated(f"builtins.getAttr ({key}) xs", n, scope), list(range(n)),
        n, "hits", L1, "Growing the key index should increase cache pressure on repeated lookups.")
    half = n // 2
    missing = f'builtins.hasAttr ("k" + toString (n + {half})) xs'
    add("attrs", "has", generated(missing, n, scope), [i < half for i in range(n)],
        n, "queries", BRANCH, "A run of misses should make search branches more predictable than scattered hits.")
    names = generated('"k" + toString (2 * n)', half)
    odd = {f"k{i}": i for i in range(1, n, 2)}
    add("attrs", "drop", scope + f"builtins.removeAttrs xs ({names})", odd,
        n, "input keys", INS, "Erasing keys should beat rebuilding a dense left set for intersection.")
    odds = generated('{ name = "k" + toString (2 * n + 1); value = throw "unused"; }', half)
    dense = scope + f"builtins.intersectAttrs (builtins.listToAttrs ({odds})) xs"
    add("attrs", "dense", dense, odd.copy(), n, "right keys", INS,
        "Building half as many left fields as right should dilute the sparse intersection saving.")
    selected = 'if builtins.bitAnd n 1 == 0 then { other = throw "unused"; } else { item = n; }'
    add("attrs", "cat", 'builtins.catAttrs "item" (' + generated(selected, n) + ')',
        list(range(1, n, 2)), n, "candidate sets", INS,
        "Specialized field collection should avoid the calls needed for filter followed by map.")
    dup = generated('{ name = ' + key + '; value = throw "duplicate"; }', n)
    add("attrs", "duplicates", f"builtins.listToAttrs (({fields}) ++ ({dup}))",
        {f"k{i}": i for i in range(n)}, 2 * n, "input pairs", INS,
        "Ignoring later definitions should avoid evaluation work per duplicate.")


def lists(scale, add):
    n = 1024 * scale
    xs = "(" + generated("n", n) + ")"
    add("lists", "partition", "builtins.partition (i: builtins.bitAnd i 1 == 0) " + xs,
        {"right": list(range(0, n, 2)), "wrong": list(range(1, n, 2))},
        n, "predicates", INS, "Two buckets should be cheaper than groupBy with string keys.")
    add("lists", "groups", "builtins.groupBy (i: toString (builtins.bitAnd i 3)) " + xs,
        {str(i): list(range(i, n, 4)) for i in range(4)}, n, "keys", INS,
        "Classifying by four rendered keys should add work over a binary partition.")
    add("lists", "expand", "builtins.concatMap (i: [ i (i + 1) ]) " + xs,
        [v for i in range(n) for v in (i, i + 1)], n, "pairs", L1,
        "Appending two elements per input should increase the working set faster than partition.")
    short = 'builtins.any (x: x == n) [ (n + 1) n (throw "late") ]'
    add("lists", "short", generated(short, n), [True] * n, n, "searches", INS,
        "Stopping at the second element should keep per-search work near constant.")


def numbers(scale, add):
    n = 1024 * scale
    offset = n // 2
    add("numbers", "round", generated(f"let x = n - {offset} + 0.125; in "
        "[ (builtins.floor x) (builtins.ceil x) ]", n),
        [[i - offset, i - offset + 1] for i in range(n)], n, "rounding pairs", INS,
        "Rounding both signs should be cheaper than rendering fixed precision decimals.")
    add("numbers", "decimal", generated(f"toString (n - {offset} + 0.125)", n),
        [f"{i - offset + 0.125:.6f}" for i in range(n)], n, "float strings", INS,
        "Producing six fractional digits should cost more than floor and ceil.")
    bound = 2**63 - 1
    add("numbers", "wide", generated(f"builtins.div (n - {bound}) 7", n),
        [-((bound - i) // 7) for i in range(n)], n, "signed quotients", INS,
        "Fixed-width division should keep work per item stable near the integer boundary.")
    count = 128 * scale
    terms = [f"((x: if x >= 0 then x + (3 * 7) else ({bound} + 1)) {i})" for i in range(count)]
    add("numbers", "guard", add_tree(terms), sum(range(count)) + count * 21, count, "guarded additions", INS,
        "Folding the live product should save repeated VM work while overflow stays dormant.", vm=True)


def strings(scale, add):
    n = 512 * scale
    add("strings", "slice", generated('builtins.substring 3 (-1) ("雪item/" + toString n)', n),
        [f"item/{i}" for i in range(n)], n, "byte slices", INS,
        "Skipping one complete UTF-8 character should require a constant offset per slice.")
    add("strings", "coerce", generated('toString [ "item" n false null ]', n),
        [f"item {i}  " for i in range(n)], n, "list coercions", INS,
        "Rendering four values should require more dispatch than slicing one string.")
    add("strings", "drv-name", generated('builtins.parseDrvName ("lib-extra-" + toString n + ".1rc2")', n),
        [{"name": "lib-extra", "version": f"{i}.1rc2"} for i in range(n)],
        n, "package names", INS,
        "Locating a numeric suffix should use fewer instructions than a regex split.")
    split = ('builtins.split "([0-9]+)([a-z])?" '
             '("k" + toString n + (if builtins.bitAnd n 1 == 0 then "x" else "_") + "!")')
    add("strings", "split", generated(split, n),
        [["k", [str(i), None if i % 2 else "x"], "_!" if i % 2 else "!"] for i in range(n)],
        n, "regex matches", INS,
        "Alternating unmatched captures requires additional output construction over parsing a name.")


def data(scale, add):
    n = 128 * scale
    rows = [{"id": i, "label": f"item-{i}", "tags": [i, i + 1, i * 2]} for i in range(n)]
    payload = {"rows": rows}
    encoded = json.dumps(payload, separators=(",", ":"))
    toml = "".join(f'[[rows]]\nid = {i}\nlabel = "item-{i}"\ntags = [{i}, {i+1}, {2*i}]\n'
                   for i in range(n))
    for name, call, prediction in (
        ("json", "builtins.fromJSON " + json.dumps(encoded),
         "A single JSON document should avoid TOML table construction overhead."),
        ("toml", "builtins.fromTOML " + json.dumps(toml),
         "Repeated table headers should add instructions over equivalent JSON records."),
    ):
        add("data", name, call, payload, n, "records", INS, prediction)
    for name, text, prediction in (
        ("short", "payload-", "Short messages should spend a larger share of work on call setup."),
        ("long", "payload-" * 128, "More input blocks should increase instructions per digest."),
    ):
        digests = [hashlib.sha256((text + str(i)).encode()).hexdigest() for i in range(n)]
        expr = generated('builtins.hashString "sha256" (' + json.dumps(text) + ' + toString n)', n)
        add("digest", name, expr, digests, n, "messages", INS, prediction)


def contexts(scale, add):
    n = 256 * scale
    context = {SOURCE: {"path": True}}
    base = 'let x = builtins.appendContext ("!" + toString n) { "' + SOURCE + '".path = true; }; '
    for name, operation, expected, prediction in (
        ("retain", "x", context, "Serializing a retained dependency should cost more than an empty map."),
        ("discard", "builtins.unsafeDiscardStringContext x", {},
         "Removing the dependency should reduce the number of serialized fields."),
    ):
        body = base + "v = builtins.substring 1 (-1) (" + operation + "); in [ v (builtins.getContext v) ]"
        add("contexts", name, generated(body, n), [[str(i), expected] for i in range(n)],
            n, "dependency maps", INS, prediction, read_only=True)


def examples(scale=1):
    """Return (cases, info) in the shape used by feature_bench.examples('micro', scale)."""
    if type(scale) is not int or scale not in (1, 2):
        raise ValueError("supported feature scales are 1 and 2")
    cases, info = {}, {}

    def add(group, label, expr, expected, units, unit, metric, prediction, *, vm=False, read_only=False):
        name = f"{group}-{label}"
        if name in cases or len(expr.encode()) > MAX_BYTES or "\0" in expr:
            raise ValueError(f"duplicate name or invalid command argument for {name}")
        cases[name] = Case(name, expr, expected, 3, vm=vm)
        info[name] = dict(feature=f"{group} / {label}", hypothesis=prediction, metric=metric,
                          units=units, unit=unit, scale=scale, readOnly=read_only,
                          compare=[COMPARE[name]] if name in COMPARE else [])

    for group in (calls, demand, attrs, lists, numbers, strings, data, contexts):
        group(scale, add)
    return cases, info


def workloads(scale=1):
    return examples(scale)[0]


def metadata(scale=1):
    return examples(scale)[1]
