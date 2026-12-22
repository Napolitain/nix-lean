"""Fixed native build, feature and pass experiments. Only the locked public inputs are allowed."""
import benchmark as b
import extra_cases
import feature_bench as fb

STAGES = ("corrected", "front", "calls", "state", "packed", "digest")
PARSER = {"lexer-check": "Tests/Lexer.lean", "parse-corpus": "Tests/ParseCorpus.lean"}
SCANS = ("reference", "scans-only", "static-strings", "optimized")
TARGETS = (
    "literal", "closures-10000", "map-filter", "lazy-spine", "calls-curried",
    "thunks", "mapped", "zipped", "parse-list", "digest-long", "lib-modules",
    "nixos-ids", "hello-x86_64-linux", "drv-x86_64-linux",
)
# These are single changes to the same executable. All commands evaluate once.
# Combined controls test whether bulk allocation depends on unary layout.
CONTROLS = {
    "closures-10000": ("no-direct-frames", "no-shared-ops"),
    "calls-curried": ("no-direct-frames",),
    "lazy-spine": ("no-compact-calls", "no-batch-calls", "calls-off"),
    "map-filter": ("no-compact-calls", "no-batch-calls", "calls-off", "no-direct-frames"),
    "mapped": ("no-compact-fields", "no-linear-fields"),
    "zipped": ("no-compact-fields", "no-linear-fields"),
    "lib-modules": ("staged-symbols", "no-direct-frames"),
    "nixos-ids": ("staged-symbols", "no-direct-frames"),
    "hello-x86_64-linux": ("staged-symbols", "calls-off", "no-direct-frames"),
    "drv-x86_64-linux": ("staged-symbols", "calls-off", "no-direct-frames"),
}
FLAGS = {
    "compactFields": "no-compact-fields", "linearFields": "no-linear-fields",
    "sharedOps": "no-shared-ops", "fastIntersect": "no-fast-intersect",
    "globalsCache": "no-globals-cache", "stagedSymbols": "staged-symbols",
    "compactCalls": "no-compact-calls", "batchCalls": "no-batch-calls",
    "directFrames": "no-direct-frames",
}
DEMAND = ("applications", "cells", "expressions", "forced", "importHits", "imports", "readyReads")
SCANNER = "files=45956 bytes=119781240 tokens=14690157 diagnostics=0"
PARSED = "files=45956 accepted=45956 unsupported=0 rejected=0 unreadable=0"
SUITES = ("pipeline", "controls", "corpus", "language", "pair")


def programs(suite, scale):
    if suite not in SUITES or type(scale) is not int or scale not in (1, 2):
        raise ValueError("unrecognized suite or scale")
    if scale != 1 and suite != "language":
        raise ValueError("only language workloads have two scales")
    if suite == "corpus":
        return {}, {k: {"files": 45956, "bytes": 119781240, "expected": expected}
                    for k, expected in zip(PARSER, (SCANNER, PARSED))}
    cases, info = fb.examples("micro", scale)
    for more, fields in [extra_cases.examples(scale), fb.examples("metadata", 1), fb.examples("hello", 1)]:
        if cases.keys() & more.keys():
            raise ValueError("workload name collision")
        cases.update(more)
        info.update(fields)
    if suite == "language":
        names = [name for name, case in cases.items() if not case.lib]
    elif suite == "controls":
        names = list(CONTROLS)
    else:
        names = TARGETS
    return {k: cases[k] for k in names}, {k: info[k] for k in names}


def matrix(suite, cases):
    """For each program, map the reported engine to a release and optional flags."""
    if suite == "corpus":
        return {"lexer-check": {s: ("front", ("--" + s,)) for s in SCANS},
                "parse-corpus": {v: (v, ()) for v in ("corrected", "front")}}
    output = {}
    for key, case in cases.items():
        if suite == "pipeline":
            variants = {v: (v, ()) for v in STAGES}
        elif suite == "controls":
            variants = {"default": ("digest", ())}
            for switch in CONTROLS[key]:
                flags = ("--no-compact-calls", "--no-batch-calls") if switch == "calls-off" else ("--" + switch,)
                variants[switch] = ("digest", flags)
        else:
            variants = {v: (v, ()) for v in ("previous", "current")}
            if suite == "language":
                variants.update(nix=("nix", ()), lix=("lix", ()))
                if case.vm:
                    variants.update({"vm-" + v: (v, ()) for v in ("previous", "current")})
        output[key] = variants
    return output


def plan(suite, scale):
    cases, fields = programs(suite, scale)
    variants = matrix(suite, cases)
    sources = fields if suite == "corpus" else fb.manifest(cases, fields)
    manifest = {}
    for name in variants:
        manifest[name] = {**sources[name], "modes": {
            engine: {"program": program, "flags": list(flags)}
            for engine, (program, flags) in variants[name].items()}}
    return cases, manifest


def invoke(name, mode, cases, manifest, bins, tools, root, stats=False):
    entry = manifest[name]
    spec = entry["modes"][mode]
    key = spec["program"]
    if name in PARSER:
        return [tools[key + "/" + name], *spec["flags"], str(root)], "corpus"
    kind = "hello" if name in fb.DRVS else "micro"
    engine = "vm" if mode.startswith("vm-") else key
    cmd, engine, runs = fb.invocation(kind, cases[name], entry, engine, {key: bins[key], "vm": bins[key]}, stats)
    if runs != 1:
        raise ValueError("unexpected repetition")
    cmd[-2:-2] = spec["flags"]
    return cmd, engine


def check_output(result, name, engine, cases, manifest):
    if engine == "corpus":
        if result.out != manifest[name]["expected"] + "\n" or result.err:
            raise ValueError("unexpected corpus output")
    else:
        b.check(result, "process", engine, cases[name], 1)


def check_stats(name, mode, entry, report):
    engine = "vm" if mode.startswith("vm-") else "interpreter"
    if report["engine"] != engine or report["runs"] != 1:
        raise ValueError("wrong engine or repetition count")
    for field in ("parseNs", "validateNs", "evalNs", "compileNs"):
        if type(report[field]) is not int or report[field] < 0:
            raise ValueError("invalid stage time")
    if engine == "vm":
        if report["prune"] is not True or report["fold"] is not True:
            raise ValueError("wrong VM defaults")
        return None
    spec = entry["modes"][mode]
    expected = {key: "--" + flag not in spec["flags"] for key, flag in FLAGS.items()}
    expected["stagedSymbols"] = "--staged-symbols" in spec["flags"]
    if spec["program"] in ("corrected", "front"):
        for key in ("compactCalls", "batchCalls", "directFrames"):
            del expected[key]
        if spec["program"] == "corrected":
            del expected["stagedSymbols"]
    if spec["program"] in ("previous", "current"):
        # Earlier releases predate some switches. The two-build comparison
        # records every flag actually present in each command's statistics.
        for key in ("stagedSymbols", "compactCalls", "batchCalls", "directFrames"):
            if key not in report:
                del expected[key]
        # Staged imports became the default after the fixed study builds.
        # These commands pass no flag, so either Boolean can be the default.
        if "stagedSymbols" in expected and type(report["stagedSymbols"]) is bool:
            del expected["stagedSymbols"]
    if any(report.get(k) is not v for k, v in expected.items()):
        raise ValueError(f"{name} {mode} pass selection mismatch")
    counts = tuple(report[k] for k in DEMAND)
    if any(type(n) is not int or n < 0 for n in counts):
        raise ValueError("missing logical demand")
    return counts
