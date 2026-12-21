"""Integrity checks for the benchmark harness, independent of target performance."""
import csv
import json
from pathlib import Path
import signal
import sys
import tempfile
import unittest

from bench_cases import Case, ExpectedDigest, suite
from bench_report import summary
from benchmark import (VM_FLAGS, Process, check, command, environment, expected_hash,
                       measure, on_timeout, plan)


class Integrity(unittest.TestCase):
    def setUp(self):
        self.cases = {case.name: case for case in suite()}

    def test_typed_observation(self):
        case = Case("one", "1", 1, 1)
        for text in ("true", "1.0", "0", "1 trailing", '"1"'):
            with self.assertRaises(ValueError):
                check(Process(0, text, ""), "process", "nix", case, 1)

    def test_complete_serialization(self):
        case = Case("set", "builtins.toJSON { x = 1; }", {"x": 1}, 1, encoded=True)
        for engine in ("interpreter", "snix", "nix", "lix"):
            check(Process(0, json.dumps('{"x":1}'), ""), "process", engine, case, 1)
            for value in ('{"x":0}', '{"x":0,"x":1}', "{}", '{"x":true}'):
                with self.assertRaises(ValueError):
                    check(Process(0, json.dumps(value), ""), "process", engine, case, 1)

    def test_digest_observes_every_field(self):
        full = Case("set", "{}", {"a": 42, "b": [0]}, 1)
        pinned = Case("set", "{}", ExpectedDigest(expected_hash(full)), 1)
        check(Process(0, '{"b":[0],"a":42}', ""), "process", "nix", pinned, 1)
        for text in ('{"a":42,"b":[false]}', '{"a":42}', '{"a":42,"b":[1]}'):
            with self.assertRaises(ValueError):
                check(Process(0, text, ""), "process", "nix", pinned, 1)

    def test_stats_and_switches(self):
        stats = dict(runs=10, engine="vm", fold=True, prune=False,
                     parseNs=20, validateNs=10, compileNs=80, evalNs=50)
        case = self.cases["literal"]
        result = Process(0, "42", json.dumps(stats))
        check(result, "batch", "vm-no-prune", case, 10)
        for engine in ("vm", "vm-no-opt", "vm-no-fold", "interpreter"):
            with self.assertRaises(ValueError):
                check(result, "batch", engine, case, 10)
        with self.assertRaises(ValueError):
            check(result, "batch", "vm-no-prune", case, 1)

    def test_interpreter_switches(self):
        for name, flag, field in [("interpreter-no-globals", "--no-globals-cache", "globalsCache"),
                                  ("interpreter-scan", "--no-fast-intersect", "fastIntersect")]:
            stats = dict(runs=1, engine="interpreter", globalsCache=True, fastIntersect=True,
                         parseNs=20, validateNs=10, compileNs=0, evalNs=50, cells=120,
                         applications=0, forced=0, expressions=1, imports=0, importHits=0, readyReads=0)
            case = self.cases["literal"]
            self.assertIn(flag, command(name, "bin", case, "batch", 1))
            with self.assertRaises(ValueError):
                check(Process(0, "42", json.dumps(stats)), "batch", name, case, 1)
            stats[field] = False
            disabled = Process(0, "42", json.dumps(stats))
            check(disabled, "batch", name, case, 1)
            with self.assertRaises(ValueError):
                check(disabled, "batch", "interpreter", case, 1)

    def test_call_switch_schema(self):
        legacy = dict(runs=1, engine="interpreter", globalsCache=True, fastIntersect=True,
                      parseNs=20, validateNs=10, compileNs=0, evalNs=50, cells=120,
                      applications=0, forced=0, expressions=1, imports=0, importHits=0, readyReads=0)

        def project(**flags):
            result = Process(0, "42", json.dumps(dict(legacy, **flags)))
            return check(result, "batch", "interpreter", self.cases["literal"], 1)

        self.assertEqual(project(), project(compactCalls=True, batchCalls=True))
        for bad in (dict(compactCalls=True), dict(batchCalls=True),
                    dict(compactCalls=1, batchCalls=True), dict(compactCalls=True, batchCalls=False)):
            with self.assertRaises(ValueError):
                project(**bad)

    def test_frame_switch_schema(self):
        old = dict(runs=1, engine="interpreter", globalsCache=True, fastIntersect=True,
                   parseNs=20, validateNs=10, compileNs=0, evalNs=50, cells=120,
                   applications=0, forced=0, expressions=1, imports=0, importHits=0, readyReads=0)

        def project(**flags):
            record = Process(0, "42", json.dumps(dict(old, **flags)))
            return check(record, "batch", "interpreter", self.cases["literal"], 1)

        self.assertEqual(project(), project(directFrames=True))
        for value in (False, 1, None):
            with self.assertRaises(ValueError):
                project(directFrames=value)

    def test_equal_source_and_paired_edits(self):
        jobs = list(plan(("nix", "lix", "nixlean", "snix"), list(self.cases.values())))
        for case in self.cases.values():
            engines = set()
            for phase, engine, group in jobs:
                if case not in group:
                    continue
                if phase == "process":
                    engines.add(engine)
                if case.seed is not None:
                    self.assertEqual([x.seed for x in group], [10, 11])
                    self.assertEqual(group[0].expr, group[1].expr)
                    self.assertNotEqual(group[0].expected, group[1].expected)
                argv = command(engine, "bin", case, phase, 1)
                self.assertEqual(argv[-2:], ["--expr", case.expr])
                if engine != "snix":
                    self.assertEqual("--impure" in argv, case.lib or case.seed is not None)
            expected = {"nix", "lix", "interpreter", "snix"}
            if case.vm:
                expected.update(VM_FLAGS)
            self.assertEqual(engines, expected)

    def test_summary(self):
        rows = [dict(trial=i, phase="batch", case="one", engine="interpreter", runs=5,
                     wallNs=i*1000000, userUs=100, systemUs=400, rssBytes=2**20,
                     parseNs=500, validateNs=100, evalNs=100000) for i in range(1, 6)]
        result, = csv.DictReader(summary(rows, {}, 5).splitlines())
        self.assertEqual([result["wallMs_" + p] for p in ("p25", "p50", "p75")],
                         ["2.000", "3.000", "4.000"])
        self.assertEqual(result["cpuMs_p50"], "0.500")
        self.assertEqual(result["rssMiB_p50"], "1.000")
        self.assertEqual(result["evalUsPerRun_p50"], "20.000")
        with self.assertRaises(ValueError):
            summary(rows[:-1] + rows[:1], {}, 5)

    def test_failures_abort(self):
        old = signal.signal(signal.SIGALRM, on_timeout)
        self.addCleanup(signal.signal, signal.SIGALRM, old)
        with tempfile.TemporaryDirectory() as tmp:
            env = environment(Path(tmp))
            with self.assertRaises(RuntimeError):
                measure([sys.executable, "-c", "raise SystemExit(4)"], tmp, env, 10)
            with self.assertRaises(TimeoutError):
                measure([sys.executable, "-c", "import signal; signal.pause()"], tmp, env, 0.1)


if __name__ == "__main__":
    unittest.main()
