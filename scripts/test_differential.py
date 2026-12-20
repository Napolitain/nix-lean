"""Regression tests for the harness itself and explicit unsupported diagnostics."""
import json
import unittest

from differential import read_cases
from nix_fuzz import FAMILIES, generate, minimize
from nix_oracle import Engine, ROOT, Process, normalized, observe, snapshot


class ObservationTests(unittest.TestCase):
    def test_strict_json(self):
        def observe_json(text):
            return observe(Process(0, text, ""), False)

        self.assertNotEqual(normalized(observe_json("[true]")), normalized(observe_json("[1]")))
        self.assertNotEqual(normalized(observe_json("1")), normalized(observe_json("1.0")))
        self.assertEqual(normalized(observe_json('{"a":1,"b":2}')),
                         normalized(observe_json('{"b":2,"a":1}')))
        for text in ("", "NaN", "null false", "1e9999", '{"a":1,"a":2}'):
            self.assertEqual(observe_json(text)["failure"], "invalid-json")

    def test_non_semantic_failures(self):
        self.assertEqual(observe(Process(-9, "", "", "timeout"), False)["failure"], "timeout")
        self.assertEqual(observe(Process(1, "", "error: unknown"), True)["failure"], "unclassified")
        self.assertEqual(observe(Process(3, "", "x:1:1: error[resource]: limit"), False),
                         {"exit": 3, "error": "resource"})

    def test_throws_and_argument_failures(self):
        # A live oracle prevents changes in diagnostic shape from silently
        # converting an argument failure to a catchable thrown error.
        oracle = Engine("nix", "nix", 4)
        checks = {
            'throw "division by zero"': "throw",
            'throw (abort "e")': "abort",
            'abort (throw "e")': "throw",
            'throw (1 / 0)': "division",
            'throw (1 + true)': "type",
            'throw false': "type",
            'assert 1 == 2; 3': "assertion",
        }
        for expr, expected in checks.items():
            with self.subTest(expr=expr):
                actual, _ = oracle.eval(expr)
                self.assertEqual(actual, {"exit": 1, "error": expected})

    def test_deterministic_generation(self):
        samples = list(generate(42, len(FAMILIES)))
        self.assertEqual(samples, list(generate(42, len(FAMILIES) + 2))[:-2])
        self.assertNotEqual(samples, list(generate(43, len(FAMILIES))))
        self.assertEqual(len({case["id"] for case in samples}), len(FAMILIES))
        self.assertTrue(any(c["vm"] for c in samples))
        self.assertTrue(any(not c["vm"] for c in samples))

    def test_reduction_budget(self):
        original = "(1 + (2 * 3))"
        attempts = []

        def preserves(expr):
            attempts.append(expr)
            return "*" in expr

        result = minimize(original, preserves, 4)
        self.assertLess(len(result), len(original))
        self.assertIn("*", result)
        self.assertLessEqual(len(attempts), 4)
        self.assertEqual(minimize(original, lambda _: False, 4), original)

    def test_frozen_corpus(self):
        cases = list(read_cases("corpus.jsonl"))
        self.assertEqual(len(cases), 256)
        self.assertEqual(sum("error" in case["expect"] for case in cases), 72)
        self.assertEqual(sum(bool(case.get("vm")) for case in cases), 86)

    def test_sandbox_reads_only_fixture_inputs(self):
        oracle = Engine("nix", "nix", 4)
        allowed, _ = oracle.eval("builtins.readFile ./text.txt", impure=True)
        self.assertEqual(allowed, {"exit": 0, "value": "NixLean\nλ雪\n"})
        forbidden, proc = oracle.eval("builtins.readFile ../../flake.nix", impure=True)
        self.assertEqual(forbidden["exit"], 1)
        self.assertFalse(proc.out)
        self.assertRegex(proc.err.lower(), "operation not permitted|does not exist|no such file")


class UnsupportedDiagnostics(unittest.TestCase):
    def test_feature_boundaries(self):
        # These are NixLean-only requirements. An explicit rejection never
        # contributes to the number of matches with the reference.
        corpus = ROOT / "Tests/corpus.unsupported.jsonl"
        with snapshot(ROOT / ".lake/build/bin/nixlean") as binary:
            interpreter = Engine("interpreter", binary, 4)
            for line in corpus.read_text(encoding="utf-8").splitlines():
                case = json.loads(line)
                with self.subTest(case=case["id"]):
                    actual, proc = interpreter.eval(case["expr"])
                    self.assertEqual(actual, {"exit": 2, "error": "unsupported"}, proc)
                    self.assertFalse(proc.out)
                    self.assertRegex(proc.err, r":\d+:\d+: error\[unsupported\]:")


if __name__ == "__main__":
    unittest.main()
