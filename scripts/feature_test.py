"""Check the microbenchmark manifest and optionally execute it in the differential sandbox."""
from collections import Counter
import json
import os
import unittest

import benchmark as b
from feature_cases import MAX_BYTES, metadata, workloads
from field_measure import SWITCHES
from nix_oracle import FIXTURES, Process, run, sandbox

VM_SWITCHES = {flag for args in b.VM_FLAGS.values() for flag in args}
INTERPRETER_SWITCHES = set(SWITCHES.values()) | {
    flag for args in b.INTERPRETER_FLAGS.values() for flag in args}


class Integrity(unittest.TestCase):
    def test_scales(self):
        for size in (True, False, 0, 3, 1.0, "2", None):
            with self.assertRaises(ValueError):
                workloads(size)
        small, large = workloads(1), workloads(2)
        self.assertEqual(list(small), list(large))
        first, second = metadata(1), metadata(2)
        self.assertEqual(small["literal"], large["literal"])
        for name in small.keys() - {"literal"}:
            with self.subTest(case=name):
                self.assertNotEqual(small[name].expr, large[name].expr)
                self.assertLess(first[name]["units"], second[name]["units"])
                self.assertEqual(first[name]["unit"], second[name]["unit"])

    def test_manifest(self):
        events = {"instructions", "cycles", "branches", "branch-misses",
                  "L1-dcache-load-misses", "LLC-load-misses"}
        for scale in (1, 2):
            cases, info = workloads(scale), metadata(scale)
            self.assertEqual(list(cases), list(info))
            self.assertEqual({name for name, row in info.items() if row["readOnly"]}, {"context-union"})
            self.assertEqual(cases["thunks"].expected, cases["independent"].expected)
            self.assertEqual(cases["fold"].expected, cases["dynamic"].expected)
            self.assertGreaterEqual(sum(c.vm for c in cases.values()), 7)
            for name, case in cases.items():
                with self.subTest(case=name, scale=scale):
                    self.assertEqual(case.name, name)
                    self.assertLessEqual(len(case.expr.encode()), MAX_BYTES)
                    self.assertNotIn("\0", case.expr)
                    self.assertIsNone(case.seed)
                    self.assertFalse(case.lib)
                    self.assertGreater(case.repeat, 0)
                    row = info[name]
                    self.assertTrue(row["feature"] and row["unit"] and row["hypothesis"])
                    self.assertEqual(row["scale"], scale)
                    self.assertIn(row["metric"], events)
                    self.assertGreater(row["units"], 0)
                    self.assertEqual(row["readOnly"], "builtins.appendContext" in case.expr)
                    self.assertFalse(row["readOnly"] and case.vm)
                    self.assertRegex(b.expected_hash(case), r"^[0-9a-f]{64}$")

    def test_comparisons(self):
        cases = workloads()
        flags = Counter()
        for name, row in metadata().items():
            compare = row["compare"]
            self.assertIsInstance(compare, list)
            self.assertEqual(len(compare), len(set(compare)))
            if VM_SWITCHES.intersection(compare):
                self.assertTrue(cases[name].vm)
            flags.update(compare)
        self.assertEqual(set(flags), VM_SWITCHES | INTERPRETER_SWITCHES)
        self.assertTrue(all(1 <= n <= 2 for n in flags.values()))

    def test_corrupt_answers(self):
        cases = workloads()
        mismatches = {
            "context-union": [cases["context-union"].expected[0], True, {}],
            "utf8": [cases["utf8"].expected[0], 0],  # JSON false and zero differ
            "encode": json.dumps(cases["encode"].expected[:-1]),
            "sort": cases["sort"].expected - 1,
        }
        for name, value in mismatches.items():
            with self.subTest(case=name), self.assertRaises(ValueError):
                result = Process(0, json.dumps(value), "")
                b.check(result, "process", "interpreter", cases[name], 1)


def execute(engine, binary, case=None, read_only=False, extra=()):
    mode = "process" if case else "launch"
    cmd = b.command(engine, binary, case, mode, 1)
    if read_only:
        cmd.insert(cmd.index("--expr"), "--read-only")
    if extra:
        cmd[-2:-2] = extra
    result = run(sandbox(binary, FIXTURES, engine) + cmd[1:], FIXTURES, 20)
    if result.exit or result.failure:
        raise ValueError(f"{engine} {result.failure} exited {result.exit}: {result.err[:400]}")
    b.check(result, mode, engine, case, 1)


@unittest.skipUnless(os.environ.get("FEATURE_BINARY"), "set FEATURE_BINARY for sandboxed execution")
class Execution(unittest.TestCase):
    def test_pinned_oracles_and_native_engines(self):
        bins = {"nix": b.executable("nix"), "lix": b.executable(os.environ["LIX"]),
                "nixlean": b.executable(os.environ["FEATURE_BINARY"])}
        for name, binary in bins.items():
            execute(name, binary)
        for scale in (1, 2):
            info = metadata(scale)
            for name, case in workloads(scale).items():
                engines = ["nix", "lix", "interpreter"]
                if case.vm:
                    engines.extend(b.VM_FLAGS)
                for engine in engines:
                    with self.subTest(case=name, scale=scale, engine=engine):
                        execute(engine, bins[b.program(engine)], case, info[name]["readOnly"])
                # VM switches were covered by the four VM runs above.
                for flag in info[name]["compare"]:
                    if flag in INTERPRETER_SWITCHES:
                        extra = [flag]
                        if flag == "--no-globals-cache":
                            extra.extend(["--repeat", "2"])
                        with self.subTest(case=name, scale=scale, flag=flag):
                            execute("interpreter", bins["nixlean"], case, info[name]["readOnly"], extra)


if __name__ == "__main__":
    unittest.main()
