"""Integrity checks and optional serial execution in the existing differential sandbox."""
from collections import Counter
import json
import os
import unittest

import benchmark as b
from bench_cases import Case
import extra_cases as extra
import feature_bench as fb
from feature_test import execute
from nix_oracle import MAX_OUTPUT, Process

GROUPS = {"calls": 6, "demand": 6, "attrs": 6, "lists": 4, "numbers": 4,
          "strings": 4, "data": 2, "digest": 2, "contexts": 2}
IDENTITY = "let a = { f = x: x; }; in [ (a.f == a.f) ([a.f] == [a.f]) ([a] == [a]) ]"


def forcing_witness():
    """A dormant failure at either depth distinguishes matching successful arrays."""
    cases = extra.workloads(1)
    terms, expected = [], []
    for field in ("(n + 1)", "n * 2"):
        for suffix in ("shallow", "deep"):
            expr = cases["demand-" + suffix].expr
            if expr.count(field) != 1:
                raise ValueError("unrecognized nested demand probe")
            probe = expr.replace(field, '(throw "nested")')
            terms.append(f"(builtins.tryEval (builtins.head ({probe})))")
            success = suffix == "shallow"
            expected.append(dict(success=success, value=0 if success else False))
    return Case("nested-demand", "[ " + " ".join(terms) + " ]", expected, 1)


class Integrity(unittest.TestCase):
    def test_scale_and_groups(self):
        for size in (0, 3, 1.0, False, True, "2", None):
            with self.assertRaises(ValueError):
                extra.examples(size)
        small, a = extra.examples(1)
        large, c = extra.examples(2)
        self.assertEqual(list(small), list(large))
        self.assertEqual(Counter(k.partition("-")[0] for k in small), GROUPS)
        self.assertFalse(small.keys() & fb.examples("micro", 1)[0].keys())
        self.assertEqual(set(extra.COMPARE), {k for k in a if a[k]["compare"]})
        for name, case in small.items():
            with self.subTest(case=name):
                self.assertNotEqual(case.expr, large[name].expr)
                self.assertNotEqual(case.expected, large[name].expected)
                self.assertEqual(c[name], dict(a[name], scale=2, units=a[name]["units"] * 2))

    def test_manifest(self):
        for size in (1, 2):
            cases, info = extra.examples(size)
            self.assertEqual(cases, extra.workloads(size))
            self.assertEqual(info, extra.metadata(size))
            self.assertEqual(list(cases), list(info))
            all_rows = fb.manifest(cases, info)
            baseline = fb.examples("micro", size)[1]["literal"]
            for name, case in cases.items():
                with self.subTest(case=name, size=size):
                    row = info[name]
                    self.assertEqual(row.keys(), baseline.keys())
                    self.assertTrue(row["feature"] and row["unit"] and row["hypothesis"])
                    self.assertIn(row["metric"], {"instructions", "L1-dcache-load-misses", "branch-misses"})
                    self.assertEqual(row["scale"], size)
                    self.assertGreater(row["units"], 0)
                    self.assertEqual(row["readOnly"], name.startswith("contexts-"))
                    self.assertEqual(row["readOnly"], "builtins.appendContext" in case.expr)
                    self.assertEqual(case.vm, name == "numbers-guard")
                    self.assertEqual(case.name, name)
                    self.assertLessEqual(len(case.expr.encode()), extra.MAX_BYTES)
                    self.assertLess(len(json.dumps(case.expected).encode()), MAX_OUTPUT)
                    self.assertNotIn("\0", case.expr)
                    self.assertFalse(case.lib or case.encoded)
                    self.assertIsNone(case.seed)
                    self.assertEqual(all_rows[name]["expectedSha256"], b.expected_hash(case))
                    self.assertEqual(all_rows[name]["exprSha256"], b.digest(case.expr.encode()))

    def test_invocations(self):
        bins = dict(nix="nix", lix="lix", previous="old", current="new")
        cases, info = extra.examples(1)
        for k, case in cases.items():
            for variant in fb.variants("micro", case, info[k], True, True):
                with self.subTest(case=k, variant=variant):
                    cmd, _, runs = fb.invocation("micro", case, info[k], variant, bins)
                    self.assertEqual(cmd[-2:], ["--expr", case.expr])
                    self.assertEqual(runs, 1)
                    self.assertEqual(cmd.count("--read-only"), int(k.startswith("contexts-")))
                    self.assertNotIn("--impure", cmd)
                    self.assertNotIn("--stats", cmd)
                    if variant in ("nix", "lix"):
                        self.assertIn("--offline", cmd)
                        self.assertEqual(cmd[cmd.index("--store") + 1], "dummy://")
            if k in extra.COMPARE:
                flag = extra.COMPARE[k]
                mode = "vm" if flag in fb.VM_SWITCHES else "current"
                active, engine, runs = fb.invocation("switches", case, info[k], mode, bins)
                off, other, again = fb.invocation("switches", case, info[k], flag[2:], bins)
                self.assertEqual((engine, runs), (other, again))
                off.remove(flag)
                self.assertEqual(active, off)

    def test_controls(self):
        for scale in (1, 2):
            cases = extra.workloads(scale)
            for names in (("calls-curried", "calls-partial", "calls-functor", "calls-explicit", "calls-defaults"),
                          ("demand-shallow", "demand-deep", "demand-cycle"),
                          ("demand-assert", "demand-throw"), ("attrs-drop", "attrs-dense"),
                          ("data-json", "data-toml")):
                self.assertEqual(len({b.expected_hash(cases[k]) for k in names}), 1)
            rows = cases["contexts-retain"].expected
            self.assertEqual([[k, {}] for k, ctx in rows if ctx], cases["contexts-discard"].expected)
            self.assertEqual(sum(r["success"] for r in cases["demand-throw"].expected), 256 * scale)
            self.assertEqual(cases["numbers-wide"].expected[0], -1317624576693539401)
            for name, case in cases.items():
                with self.subTest(case=name, scale=scale):
                    # Alter a single item while preserving list length or field count.
                    bad = json.loads(json.dumps(case.expected))
                    if isinstance(bad, list):
                        bad[len(bad) // 2] = None
                    elif isinstance(bad, dict):
                        bad[next(iter(bad))] = None
                    else:
                        bad += 1
                    with self.assertRaises(ValueError):
                        b.check(Process(0, json.dumps(bad), ""), "process", "interpreter", case, 1)


@unittest.skipUnless(os.environ.get("FEATURE_BINARY"), "set FEATURE_BINARY for sandboxed execution")
class Execution(unittest.TestCase):
    def test_observations(self):
        bins = {"nix": b.executable(os.environ.get("NIX", "nix")),
                "current": b.executable(os.environ["FEATURE_BINARY"])}
        for key, var in (("lix", "LIX"), ("candidate", "FEATURE_CANDIDATE")):
            if os.environ.get(var):
                bins[key] = b.executable(os.environ[var])
            else:
                print(var, "absent, excluding", key)
        before = {name: fb.file_hash(path) for name, path in bins.items()}
        for name, binary in bins.items():
            native = name in ("current", "candidate")
            execute("nixlean" if native else name, binary)
            engine = "interpreter" if native else name
            with self.subTest(binary=name, witness="nested-demand"):
                execute(engine, binary, forcing_witness())
            # This witness has no single cross-engine answer. Keep it out of the matched grid.
            expected = [True, True, True] if name == "lix" else [False, False, True]
            with self.subTest(binary=name, witness="projection-identity"):
                execute(engine, binary, Case("projection-identity", IDENTITY, expected, 1))
            for scale in (1, 2):
                cases, info = extra.examples(scale)
                for key, case in cases.items():
                    with self.subTest(binary=name, case=key, scale=scale):
                        execute(engine, binary, case, info[key]["readOnly"])
                    if native and case.vm:
                        for mode in b.VM_FLAGS:
                            with self.subTest(binary=name, case=key, scale=scale, engine=mode):
                                execute(mode, binary, case)
                    elif native and key in extra.COMPARE:
                        with self.subTest(binary=name, case=key, scale=scale, flag=extra.COMPARE[key]):
                            execute(engine, binary, case, extra=(extra.COMPARE[key],))
        self.assertEqual(before, {k: fb.file_hash(v) for k, v in bins.items()})


if __name__ == "__main__":
    unittest.main()
