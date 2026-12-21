#!/usr/bin/env python3
"""Reject incomplete or incompatible hardware comparisons, including plausible looking mutations."""
from collections import Counter
import unittest

import feature_report as r


def sample(data, phase):
    return next(row for row in data["rows"] if row["phase"] == phase)


class Results(unittest.TestCase):
    def setUp(self):
        self.data = r.load(r.DEFAULT)
        self.m = self.data["metadata"]

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            r.validate(self.data)

    def test_complete(self):
        cases = r.validate(self.data)
        self.assertEqual(len(cases), 48)
        counts = Counter(row["phase"] for row in self.data["rows"])
        self.assertEqual(counts, {phase: 7 * 199 for phase in ("wall", "rss", "core", "cache")})
        self.assertEqual(len(r.summaries(self.data["rows"])), 199)

    def test_incomplete(self):
        self.data["rows"].pop()
        self.reject("incomplete")

    def test_order(self):
        rows = self.data["rows"]
        rows[0], rows[1] = rows[1], rows[0]
        self.reject("order")

    def test_duplicate(self):
        self.data["rows"][1] = self.data["rows"][0]
        self.reject("duplicated")

    def test_mixed(self):
        sample(self.data, "core")["wallNs"] = 100
        self.reject("mixed")

    def test_repetitions(self):
        sample(self.data, "rss")["runs"] = 2
        self.reject("run count")

    def test_wrong_input(self):
        self.m["cases"]["map"]["exprSha256"] = "0" * 64
        self.reject("workload")

    def test_wrong_answer(self):
        self.m["cases"]["sort"]["expectedSha256"] = "0" * 64
        self.reject("expected result")

    def test_prediction(self):
        self.m["cases"]["literal"]["hypothesis"] = "changed"
        self.reject("prediction")

    def test_wrong_machine(self):
        self.m["allowed"] = []
        self.reject("CPU")

    def test_unmatched_flags(self):
        self.m["builds"]["current"]["flags"].append("-march=native")
        self.reject("different compilers")

    def test_demand(self):
        self.m["diagnostics"]["map-filter"]["current"]["forced"] += 1
        self.reject("demand")

    def test_wrong_pass(self):
        self.m["diagnostics"]["literal"]["vm"]["prune"] = False
        self.reject("pruning")

    def test_wrong_engine(self):
        self.m["diagnostics"]["literal"]["vm"]["engine"] = "interpreter"
        self.reject("engine")

    def test_wrong_binary(self):
        self.m["builds"]["current"]["releaseSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "source digest"):
            r.check_revisions(self.m, {"previous": r.PREVIOUS, "current": r.ENCODER})

    def test_wrong_runner(self):
        self.m["harness"]["benchmark.py"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "changed script"):
            r.check_revisions(self.m, {"previous": r.PREVIOUS, "current": r.ENCODER})

    def test_counter_group(self):
        sample(self.data, "cache")["counts"].pop("LLC-loads")
        self.reject("counter")

    def test_multiplexed(self):
        sample(self.data, "core")["runningPercent"]["cycles"] = 99
        self.reject("multiplexed")

    def test_mixed_intervals(self):
        sample(self.data, "core")["runtimeNs"]["instructions"] += 1
        self.reject("group duration")

    def test_different_duty(self):
        sample(self.data, "cache")["runningPercent"]["LLC-loads"] = 99.51
        self.reject("group multiplexing")

    def test_impossible_branch_count(self):
        counts = sample(self.data, "core")["counts"]
        counts["branch-misses"] = counts["branches"] + 1
        self.reject("branch counts")

    def test_empty_event(self):
        sample(self.data, "core")["counts"]["instructions"] = 0
        self.reject("empty group")

    def test_floor(self):
        for row in self.data["rows"]:
            if row["phase"] == "rss":
                row["rssBytes"] = 128 * 1024 * 1024
        self.reject("memory floor")


if __name__ == "__main__":
    unittest.main()
