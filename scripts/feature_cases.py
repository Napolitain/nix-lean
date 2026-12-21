"""Pure Nix microbenchmarks with independent observations and testable hypotheses.

Use benchmark.command/check for all programs. The caller must pass --read-only
to each engine for metadata entries with readOnly=True. Synthetic dependency
keys denote syntax only and must never be realized. No files are imported.

Scale 1 is the measured baseline. Scale 2 doubles input counts, or evaluates
two copies of an existing fixed numeric fixture joined by addition. The literal
control stays fixed. Units describe source work or demanded outputs, never
estimated internal operation counts. Predictions concern a direction of change
relative to a stated control or implementation. They are not measurements.

Each compare entry is one disabled feature. The flags --no-opt, --no-fold
and --no-prune select VM variants. All other flags select interpreter variants.
A globals-cache comparison needs repeat > 1 in the same process.
"""
from dataclasses import replace
import json

from bench_cases import Case, add_tree, fold, suite
from field_measure import workloads as field_workloads

MAX_BYTES = 110 * 1024
INS = "instructions"
L1 = "L1-dcache-load-misses"
LLC = "LLC-load-misses"
BRANCH = "branch-misses"

# Vary one switch at a time. --no-opt is the separate VM control that
# disables both passes. Keep a small number of focused probes per mode.
COMPARE = {
    "literal": ("--no-globals-cache",),
    "arithmetic": ("--no-fold",),
    "scalar-strings": ("--no-fold",),
    "dead-arms": ("--no-prune", "--no-opt"),
    "short-circuit": ("--no-prune",),
    "functions": ("--no-opt",),
    "mapped": ("--no-linear-fields",),
    "zipped": ("--no-linear-fields",),
    "mapped-spine": ("--no-compact-fields",),
    "reused-keys": ("--no-compact-fields",),
    "sparse-intersection": ("--no-fast-intersect",),
    "recursion": ("--no-shared-ops",),
    "map-filter": ("--no-shared-ops",),
}


def _scalar_cases(scale, add):
    previous = {c.name: c for c in suite()}
    fields = field_workloads()

    def fixed(name, feature, count, unit, metric, prediction):
        original = previous[name] if name in previous else fields[name]
        if (type(original.expected) is not int or original.encoded or original.lib
                or original.seed is not None):
            raise ValueError(f"{name} must be a self-contained integer fixture")
        case = original
        if scale == 2:
            text = f"({original.expr}) + ({original.expr})"
            case = replace(original, expr=text, expected=2 * original.expected)
        add(case, feature, count * scale, unit, metric, prediction)

    add(previous["literal"], "startup", 1, "process", INS,
        "Initializing globals once should save instructions across repeated runs.")
    fixed("arithmetic", "integer arithmetic", 512, "terms", INS,
          "VM constant folding should reduce executed instructions in repeated runs.")
    fixed("dead-arms", "lazy control flow", 256, "conditionals", INS,
          "Pruning constant branches should save VM dispatches with fixed inputs.")
    fixed("functions", "immediate application", 256, "calls", "branches",
          "Lexical VM slots should reduce branching relative to interpreter name lookup.")
    fixed("forward-refs", "forward references", 192, "dependencies", INS,
          "Doubling independent chains should roughly double scheduled dependencies.")
    fixed("closures-10000", "captured variables", 10000, "closures", L1,
          "Keeping captured arguments near their closures should reduce cache misses.")
    fixed("selection", "nested selection", 10000, "selections", INS,
          "Reusing resolved field names should reduce work per three-level selection.")
    fixed("merge", "right-biased set update", 10000, "updates", L1,
          "Reusing unmodified bindings should reduce misses per single-key update.")
    fixed("map-filter", "mapping and filtering", 16000, "input items", INS,
          "Sharing interpreter dispatch should lower the cost of the chained callbacks.")
    fixed("thunks", "memoized let", 10000, "bindings demanded twice", INS,
          "Repeated access should execute fewer additions than forcing two independent thunks.")
    fixed("interpolate", "string interpolation", 4000, "strings", INS,
          "Appending contiguous pieces should reduce work per rendered input string.")
    fixed("sparse-intersection", "sparse set intersection", 128, "intersections", INS,
          "Probing only the three left keys should beat scanning 8192 right keys.")
    fixed("mapped", "mapAttrs", 2048, "fields", INS,
          "Building the index in order should save instructions over individual inserts.")
    fixed("zipped", "zipAttrsWith", 2048, "field pairs", L1,
          "Compact delayed two-argument calls should reduce misses per joined field.")

    n = 256 * scale
    comparison = add_tree([f'(if "k" + "{i}" == "k{i}" then 1 else throw "bad")'
                           for i in range(n)])
    add(Case("scalar-strings", comparison, n, 40, vm=True), "string comparison",
        n, "comparisons", INS, "Folding closed strings should save repeated comparison work.")
    skipped = add_tree([f'(if (false && (throw "bad")) || (false -> (abort "bad")) '
                        f'then {i} else 0)' for i in range(n)])
    add(Case("short-circuit", skipped, sum(range(n)), 40, vm=True), "Boolean operators",
        n, "conditions", "branches", "Pruning unreachable error paths should reduce VM branches.")


def _runtime_cases(scale, add):
    count = 4096 * scale
    total = sum(range(count))

    def summed(name, feature, body, expected, metric, prediction):
        add(Case(name, fold(body, count), expected, 3), feature, count, "input items",
            metric, prediction)

    summed("fold", "strict fold", "n", total, INS,
           "A fold without a transform should retire fewer instructions than a mapped fold.")
    summed("division", "signed division", "(0 - n) / 7", -sum(i // 7 for i in range(count)),
           "cycles", "Signed quotient checks should increase cycles above the plain fold.")
    summed("float", "floating point", "builtins.floor ((n + 0.5) * 2.0)", count**2, INS,
           "Converting and rounding should increase instructions above the plain fold.")
    summed("bits", "bit operations", "builtins.bitXor n 511", sum(i ^ 511 for i in range(count)),
           INS, "Specializing integer-only operations should save conversions per element.")
    # Match the shared-let fixture's requested result at both scales.
    independent = fold("let x = n + 1; y = n + 1; in x + y", 10000)
    if scale == 2:
        independent = f"({independent}) + ({independent})"
    add(Case("independent", independent, scale * sum(2 * i for i in range(1, 10001)), 3),
        "two forced lets", 10000 * scale, "pairs of bindings", INS,
        "Two forced expressions should cost more than one shared let.")
    summed("with-scope", "with lookup", 'with { x = n; other = throw "unused"; }; x + 1',
           total + count, "branches", "A fallback scope search should add branches to the fold.")
    summed("pattern", "set pattern and default",
           '({ x, y ? x + 1, ... }@args: args.x + y) { x = n; other = throw "unused"; }',
           count**2, L1, "Sharing default-argument frames should reduce misses per pattern call.")
    summed("recursive-set", "recursive set", "let s = rec { x = n; next = s; }; in s.next.next.x",
           total, L1, "Allocating the cycle together should reduce misses on repeated selection.")
    summed("dynamic", "dynamic attribute names",
           'let k = "v" + toString n; in { ${k} = n; }.${k} or (throw "missing")',
           total, INS, "Reusing the computed key should reduce comparisons in dynamic selection.")
    summed("fallback", "attribute fallback",
           'let s = { x = n; }; in if s ? absent then throw "bad" else s.absent or s.x',
           total, BRANCH, "Repeated predictable misses should scale better than mixed hits and misses.")
    summed("try-eval", "caught errors",
           f'let r = builtins.tryEval (if n < {count//2} then throw "caught" else n); '
           'in if r.success then r.value else 1',
           count // 2 + sum(range(count // 2, count)), INS,
           "Handling one failure per two items should exceed the plain fold instruction count.")
    summed("deep-seq", "deep forcing",
           'let r = builtins.tryEval (builtins.deepSeq { a = [ n (n + 1) ]; '
           'z = throw "caught"; } true); in if r.success then 0 else 1',
           count, L1, "Traversing nested fields should cause more misses than shallow tryEval.")

    # Vary the starting argument so the same invocation cannot serve every item.
    rounds = 64 * scale
    recursion = "let f = x: if x == 0 then 0 else x + f (x - 1); in " + fold("f (64 + n)", rounds)
    calls = sum(i + 65 for i in range(rounds))
    add(Case("recursion", recursion, sum(sum(range(i + 65)) for i in range(rounds)), 3),
        "recursive calls", calls, "calls including base cases", INS,
        "Sharing dispatch functions should save setup on each recursive descent.")


def _collection_cases(scale, add):
    count = 4096 * scale
    items = f"(builtins.genList (n: n) {count})"
    aggregate = "builtins.foldl' (s: x: s + x) 0 "
    spine = f'builtins.length (builtins.genList (_: throw "unused") {count})'
    add(Case("lazy-spine", spine, count, 3), "unforced elements", count, "delayed items", L1,
        "A compact pending-call representation should lower misses before any element is forced.")
    mapping = f"(map (n: n + 1) {items})"
    add(Case("map", aggregate + mapping, sum(range(1, count + 1)), 3), "map", count, "calls", INS,
        "Sharing the function across delayed calls should save work per mapped element.")
    filtering = f"(builtins.filter (n: builtins.bitAnd n 1 == 0) {items})"
    add(Case("filter", aggregate + filtering, sum(range(0, count, 2)), 3), "filter",
        count, "predicates", BRANCH,
        "Alternating predicate results should cause more branch misses than an unconditional map.")
    concat = f"(builtins.concatLists (builtins.genList (n: [ n (n + 1) ]) {count}))"
    add(Case("concat", aggregate + concat, count**2, 3), "list concatenation", count, "lists", L1,
        "Reserving a contiguous result array should reduce misses per joined list.")

    n = 1024 * scale
    # Odd multiplication permutes the residues modulo a power of two.
    sort = f"""let
      xs = builtins.genList (i: let y = i * 237; in y - {n} * (y / {n})) {n};
      check = expected: x: if x == expected then expected + 1 else throw "unsorted";
    in builtins.foldl' check 0 (builtins.sort builtins.lessThan xs)"""
    add(Case("sort", sort, n, 3), "numeric sort", n, "input items", "branches",
        "A specialized comparator should reduce branching across the full permutation.")

    fields = 2048 * scale
    base = f"""let xs = builtins.listToAttrs
      (builtins.genList (n: {{ name = "k" + toString n; value = n; }}) {fields});
    in """
    add(Case("attr-values", base + aggregate + "(builtins.attrValues xs)", sum(range(fields)), 3),
        "listToAttrs and attrValues", fields, "fields", INS,
        "Removing the mapAttrs callback should reduce work relative to the mapped case.")
    delayed = 'builtins.length (builtins.attrNames (builtins.mapAttrs (_: _: throw "unused") xs))'
    add(Case("mapped-spine", base + delayed, fields, 3), "unforced mapped values",
        fields, "delayed fields", LLC,
        "Compact key cells should reduce the working set when results stay suspended.")
    # Every mapped function receives a key and the key influences the final answer.
    rounds = 8
    repeated = base + fold(
        aggregate + "(builtins.attrValues "
        "(builtins.mapAttrs (k: x: x + builtins.stringLength k + n) xs))", rounds)
    answer = sum(i + len(f"k{i}") + r for r in range(rounds) for i in range(fields))
    add(Case("reused-keys", repeated, answer, 2), "repeated mapAttrs keys",
        fields * rounds, "mapped values", LLC,
        "Sharing evaluated key payloads across eight maps should reduce last-level misses.")


def _text_cases(scale, add):
    n = 2048 * scale
    joined = "builtins.concatStringsSep \",\" (builtins.genList (n: \"雪\" + toString n) %d)" % n
    text = ",".join(f"雪{i}" for i in range(n))
    clean = 'let text = ' + joined + '; in [ (builtins.stringLength text) (builtins.hasContext text) ]'
    add(Case("utf8", clean, [len(text.encode()), False], 3), "UTF-8 byte length",
        n, "joined strings", INS, "Byte-oriented operations should avoid scanning Unicode scalars.")
    replace_expr = 'builtins.stringLength (builtins.replaceStrings [ "雪" "," ] [ "ab" ":" ] (' + joined + '))'
    replaced = text.replace("雪", "ab").replace(",", ":")
    add(Case("replace", replace_expr, len(replaced.encode()), 3), "string replacement",
        n, "joined strings", INS, "Checking only candidate bytes should save per-character work.")

    # Observe the actual dependency map, not just the rendered string.
    source = "/nix/store/" + "0" * 32 + "-sample"
    drv = source + ".drv"
    context = """let
      x = builtins.appendContext "a" { "%s" = { path = true; }; };
      y = builtins.appendContext "b" { "%s" = { outputs = [ "out" "dev" ]; }; };
      v = builtins.concatStringsSep "," (builtins.genList (i: "${x}/${y}/${toString i}") %d);
    in [ (builtins.stringLength v) (builtins.hasContext v) (builtins.getContext v) ]""" % (source, drv, n)
    expected = [len(",".join(f"a/b/{i}" for i in range(n))), True,
                {source: {"path": True}, drv: {"outputs": ["dev", "out"]}}]
    add(Case("context-union", context, expected, 3), "string dependencies",
        n, "contextual strings", INS,
        "Merging repeated dependencies once should save work per contextual string.", read_only=True)

    count = 512 * scale
    capture = ('builtins.stringLength (builtins.head '
               '(builtins.match "pkg-([0-9]+)-linux" ("pkg-" + toString n + "-linux")))')
    add(Case("regex", fold(capture, count), sum(len(str(i)) for i in range(count)), 3),
        "regular expression captures", count, "matches", INS,
        "Reusing compiled patterns should save instructions per capture.")
    version = 'if builtins.compareVersions ("2." + toString n) "2.750" < 0 then 1 else 0'
    add(Case("versions", fold(version, n), 750, 3), "version ordering", n, "comparisons", INS,
        "Comparing numeric runs without allocating substrings should reduce instructions.")

    rows = [{"k": i, "v": 2 * i} for i in range(count)]
    encode = f"builtins.toJSON (builtins.genList (i: {{ k = i; v = i * 2; }}) {count})"
    add(Case("encode", encode, rows, 3, encoded=True), "JSON encoding", count, "records", INS,
        "A direct encoder should save intermediate allocations per serialized record.")
    payload = json.dumps(rows, separators=(",", ":"))
    decode = "builtins.foldl' (s: x: s + x.k + x.v) 0 (builtins.fromJSON " + json.dumps(payload) + ")"
    add(Case("decode", decode, sum(3 * i for i in range(count)), 3), "JSON decoding",
        count, "records", INS, "Scanning numeric tokens once should lower work per decoded record.")

    n = 1024 * scale
    for name, feature, items, prediction in [
        ("parse-integers", "integer tokens", " ".join(map(str, range(n))),
         "A specialized digit scan should reduce instructions per input byte."),
        ("parse-list", "bindings and punctuation",
         " ".join(f'{{ k = {i}; v = "item{i}"; }}' for i in range(n)),
         "Reusing punctuation tokens should reduce instructions per input byte."),
        ("parse-strings", "escapes and interpolation",
         " ".join('"雪\\n${toString %d}"' % i for i in range(n)),
         "Fast literal runs should save work between escapes and interpolation boundaries."),
        ("parse-comments", "comments", " ".join(f"/* item {i} */ 1" for i in range(n)),
         "Skipping ASCII comment spans should save instructions per input byte."),
    ]:
        expr = f"builtins.length [ {items} ]"
        add(Case(name, expr, n, 10), feature, len(expr.encode()), "source bytes", INS, prediction)


def _build(scale):
    if type(scale) is not int or scale not in (1, 2):
        raise ValueError("supported feature scales are 1 and 2")
    cases, info = {}, {}

    def add(case, feature, units, unit, metric, prediction, *, read_only=False):
        if case.name in cases or len(case.expr.encode()) > MAX_BYTES or "\0" in case.expr:
            raise ValueError(f"duplicate name or invalid command argument for {case.name}")
        cases[case.name] = case
        info[case.name] = dict(feature=feature, hypothesis=prediction, metric=metric,
                               units=units, unit=unit, scale=scale, readOnly=read_only,
                               compare=list(COMPARE.get(case.name, ())))

    for group in (_scalar_cases, _runtime_cases, _collection_cases, _text_cases):
        group(scale, add)
    if COMPARE.keys() - cases.keys():
        raise ValueError("missing feature comparison workload")
    return cases, info


def workloads(scale=1):
    """Return deterministic bench_cases.Case objects indexed by workload name."""
    return _build(scale)[0]


def metadata(scale=1):
    """Return each case's hypothesis, target event, work units and comparison flags."""
    return _build(scale)[1]
