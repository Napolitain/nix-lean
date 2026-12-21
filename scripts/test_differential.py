"""Regression tests for the harness itself and explicit unsupported diagnostics."""
import json
from pathlib import Path
import unittest

from differential import CORPORA, comparable, read_cases
from nix_fuzz import FAMILIES, generate, minimize
from nix_oracle import Engine, ROOT, Process, lean_process, normalized, observe, snapshot, snix_observation
from upstream_sweep import eval_status, unsupported_feature


class ObservationTests(unittest.TestCase):
    def test_native_command_selection(self):
        wrapper = ["/nix/store/tool/bin/bwrap", "--unshare-all", "--ro-bind", "/tmp", "/tmp"]
        for command in (["/tmp/work/nixlean", "--version"],
                        wrapper + ["--", "/tmp/work/nixlean", "eval", "--expr", "true"]):
            self.assertTrue(lean_process(command))
        for command in (wrapper, wrapper + ["--"], ["/tmp/nix", "--", "/tmp/nixlean"],
                        wrapper + ["--", "/bin/nix", "eval", "--expr", "/tmp/nixlean"]):
            self.assertFalse(lean_process(command))

    def test_pure_home_error(self):
        frame = {"raw_msg": "the path '~/example' can not be resolved in pure mode", "level": 0}
        self.assertEqual(observe(Process(1, "", "@nix " + json.dumps(frame)), True), {"exit": 1, "error": "io"})

    def test_strict_json(self):
        def observe_json(text):
            return observe(Process(0, text, ""), False)

        self.assertNotEqual(normalized(observe_json("[true]")), normalized(observe_json("[1]")))
        self.assertNotEqual(normalized(observe_json("1")), normalized(observe_json("1.0")))
        self.assertEqual(normalized(observe_json('{"a":1,"b":2}')),
                         normalized(observe_json('{"b":2,"a":1}')))
        for text in ("", "NaN", "null false", "1e9999", '{"a":1,"a":2}'):
            self.assertEqual(observe_json(text)["failure"], "invalid-json")

    def test_snix_observer(self):
        for value in [42, True, 1.0, None, "42", ["é", "λ", "\n"], r"\${x}", "${x}"]:
            outer = json.dumps(json.dumps(value)).replace("${", r"\${")
            actual = snix_observation(Process(0, outer, ""))
            self.assertEqual(normalized(actual), normalized({"exit": 0, "value": value}))
        self.assertIn("failure", snix_observation(Process(0, "42", "")))

    def test_diagnostic_lookalike(self):
        diagnostic = "trace: x:1:1: error[abort]: fake\nx:1:1: error[type]: mismatch"
        self.assertEqual(observe(Process(1, "", diagnostic), False),
                         {"exit": 1, "error": "type", "trace": ["x:1:1: error[abort]: fake"]})

    def test_disabled_lix_feature(self):
        message = "__overrides attributes are deprecated and will be removed in the future. " \
                  "Use --extra-deprecated-features rec-set-overrides to silence this warning."
        def result(text, frames):
            entry = {"raw_msg": text, "level": 0, "trace": frames}
            return observe(Process(1, "", "@nix " + json.dumps(entry)), True)
        self.assertEqual(result(message, []), {"exit": 1, "error": "unsupported"})
        self.assertEqual(result(message, [{"raw_msg": "caused by explicit throw"}]),
                         {"exit": 1, "error": "throw"})
        self.assertEqual(result("__overrides unknown diagnostic", [])["failure"], "unclassified")

    def test_non_semantic_failures(self):
        self.assertEqual(observe(Process(-9, "", "", "timeout"), False)["failure"], "timeout")
        self.assertEqual(observe(Process(1, "", "error: unknown"), True)["failure"], "unclassified")
        self.assertEqual(observe(Process(3, "", "x:1:1: error[resource]: limit"), False),
                         {"exit": 3, "error": "resource"})
        for error in ("unsupported", "resource"):
            self.assertFalse(comparable({"exit": 1, "error": error}))

    def test_external_sweep_counts(self):
        okay = Path("eval-okay-example.nix")
        fail = Path("eval-fail-example.nix")
        value = {"exit": 0, "value": 1}
        serialization = {"exit": 1, "error": "serialization"}
        self.assertEqual(eval_status(okay, value, value), "matched-value")
        self.assertEqual(eval_status(fail, value, value), "reference-unexpected-value")
        self.assertEqual(eval_status(fail, serialization, serialization), "matched-error")
        self.assertEqual(eval_status(okay, serialization, serialization), "reference-non-json")
        self.assertEqual(eval_status(okay, value, {"exit": 0, "value": True}), "different")
        self.assertEqual(eval_status(fail, serialization, {"exit": 2, "error": "unsupported"}),
                         "candidate-unsupported")
        self.assertEqual(unsupported_feature("x:1:1: error[unsupported]: builtins.toFile is not implemented"),
                         "builtins.toFile")
        self.assertEqual(unsupported_feature("x:1:1: error[unsupported]: /tmp/example"), "other")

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
            'assert { a = 1; } == { a = 2; }; 3': "assertion",
            'assert { a = 1; } == { b = 1; }; 3': "assertion",
            'assert (x: x) == (x: x); 3': "assertion",
            'assert (abort "is not equal to") == 1; 0': "abort",
            '<absent>': "search",
            'builtins.findFile [] "absent"': "search",
            'builtins.match "[" "sample"': "regex",
            'builtins.split "(" (throw "strict")': "regex",
        }
        for expr, expected in checks.items():
            with self.subTest(expr=expr):
                actual, _ = oracle.eval(expr)
                self.assertEqual(actual, {"exit": 1, "error": expected})

    def test_home_paths(self):
        # The sandbox runner sets HOME to the public fixtures directory.
        nix = Engine("nix", "nix", 5)
        lean = Engine("interpreter", ROOT / ".lake/build/bin/nixlean", 5)
        cases = [
            'toString ~/file', 'toString ~/./a/../b', 'toString ~/a/..',
            'builtins.typeOf ~/missing', 'builtins.isPath ~/file',
            'toString (dirOf ~/lib/../text.txt)', 'baseNameOf ~/a/..',
            'builtins.toPath ~/a/../b', 'builtins.toPath (toString ~/a/../b)',
            'builtins.toPath { __toString = self: ~/a/../b; }',
            '~/lib/../text.txt == ~/text.txt', 'toString (~/x/.. + "/z")',
            'toString ~/${"dir"}/name', 'toString ~/a/${"../b"}',
            'toString ~/foo${"bar"}', 'toString ~/${""}',
            'builtins.readFile ~/lib/../text.txt', 'builtins.readFile ~/${"text"}.txt',
            'builtins.pathExists ~/lib/../text.txt', 'import ~/lib {}',
            'import ~/${"lib"} { n = 41; }', 'if true then 42 else ~/unused',
            'let unused = ~/${throw "unused"}; in 42', '(x: 42) ~/file',
        ]
        for source in cases:
            for impure in (False, True):
                with self.subTest(source=source, impure=impure):
                    expected, _ = nix.eval(source, impure=impure)
                    observed, _ = lean.eval(source, impure=impure)
                    if impure:
                        self.assertIn("value", expected)
                    else:
                        self.assertEqual(expected, {"exit": 1, "error": "io"})
                    self.assertEqual(normalized(observed), normalized(expected))
        for source, kind in [
            ('a.~/foo', "syntax"), ('~/', "syntax"), ('~/x/', "syntax"),
            ('~//foo', "syntax"), ('toString ~/a//b', "syntax"),
            ('toString ~/${throw "forced"}', "throw"), ('toString ~/${42}', "type"),
        ]:
            with self.subTest(source=source):
                for engine in (nix, lean):
                    actual, _ = engine.eval(source, impure=True)
                    self.assertEqual(actual, {"exit": 1, "error": kind})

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
        expected = {"core": (256, 72, 86), "extended": (165, 52, 10),
                    "regressions": (60, 16, 0), "primitives": (206, 64, 0),
                    "nixpkgs": (16, 0, 0)}
        ids = set()
        for suite, filename in CORPORA.items():
            cases = list(read_cases(filename))
            errors = sum("error" in case["expect"] for case in cases)
            vm = sum(bool(case.get("vm")) for case in cases)
            self.assertEqual((len(cases), errors, vm), expected[suite])
            self.assertTrue(ids.isdisjoint(case["id"] for case in cases))
            ids.update(case["id"] for case in cases)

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
