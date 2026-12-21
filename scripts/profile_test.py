#!/usr/bin/env python3
"""Check stack accounting without asking for access to a hardware performance counter."""
import copy
import json
from pathlib import Path
import unittest

import feature_profile as f
import profile_report as report

EXAMPLES = Path(__file__).resolve().parents[1] / "Benchmarks/results/planner-profile.json"


class StackTests(unittest.TestCase):
    def setUp(self):
        self.text = (
            "\t  8c0 lean_dec_ref_cold\n  12 lp_nixlean_NixLean_Runtime_force\n\n" * 25
            + "\t 400 lean_alloc_ctor\n   3a lp_nixlean_Array_map___at___00Hash_Sha256_Fast_rot\n"
              "   11 lp_nixlean_Hash_Sha256_Fast_hashAll\n\n" * 25
            + "7a lp_nixlean_Std_DTreeMap_get___at___00NixLean_Store_reachable_spec\n"
              "11 lp_nixlean_NixLean_Runtime_eval\n\n" * 25
            + "  199 [unknown]\n\n" * 25
        )
        header = "nixlean 42 100.00003: \n"
        self.text = "".join(header + x + "\n\n" for x in self.text.strip().split("\n\n"))
        self.report = "# Total Lost Samples: 0\n50.00%|50|[.] f\n50.00%|50|[.] g\n"

    def test_attribution(self):
        row = f.stacks(self.text, self.report)
        self.assertEqual(row["total"], 100)
        self.assertEqual(row["joint"], {"referenceCounting/force": 25, "allocation/sha256": 25,
                                       "maps/evaluation": 25, "unknown/unknown": 25})
        self.assertEqual(report.marginal({"samples": [row]}, 1, {"allocation"}), {"sha256": 25})

    def test_missing_unwind_and_helpers(self):
        text = "stat 11 123.000: \n  4a _dl_relocate_object\n\n" + "nixlean 12 124.00: \n\n" * 99
        row = f.stacks(text, self.report)
        self.assertEqual(row["joint"], {"loader/helper": 1, "unknown/unknown": 99})

    def test_partial(self):
        for text, summary in (
                (self.text, self.report.replace("Samples: 0", "Samples: 1")),
                (self.text, self.report.replace("|50|", "|51|")),
                (self.text + "lost one\n", self.report),
                ("123 [unknown]\n\n" * 99, self.report)):
            with self.assertRaises(ValueError):
                f.stacks(text, summary)


class ProfileTests(unittest.TestCase):
    def test_evidence(self):
        data = json.loads(EXAMPLES.read_bytes())
        report.check_profile(data)
        for action in (lambda d: d["rows"].pop("nixos-ids"),
                       lambda d: d.update(rounds=2),
                       lambda d: d["rows"]["drv-x86_64-linux"].update(period=500),
                       lambda d: d["rows"]["map-filter"]["samples"][0].update(lost=1),
                       lambda d: d["rows"]["closures-10000"]["samples"][0].update(total=0),
                       lambda d: d["rows"]["nixos-ids"]["samples"][0]["joint"].update(bad=1)):
            changed = copy.deepcopy(data)
            action(changed)
            with self.assertRaises(ValueError):
                report.check_profile(changed)


if __name__ == "__main__":
    unittest.main()
