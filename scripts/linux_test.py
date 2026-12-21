#!/usr/bin/env python3
"""Check that the Linux evidence pipeline rejects missing, misordered and misleading observations."""
import copy
import unittest

import linux_counters as lc
import linux_report as report
from linux_profile import aggregate


class HardwareChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = report.load(report.DEFAULT.with_suffix(".json"))
        cls.profile = report.load(report.DEFAULT.with_name("linux-profile.json"))

    def test_schedule(self):
        report.validate(self.data)
        for action in (lambda d: d["rows"].pop(),
                       lambda d: d["rows"].reverse(),
                       lambda d: d["metadata"].update(cpu=-1),
                       lambda d: d["metadata"]["versions"].update(nix="arbitrary"),
                       lambda d: d["metadata"]["nixpkgs"].update(rev="different"),
                       lambda d: d["metadata"]["cases"]["literal"].update(bytes=100)):
            broken = copy.deepcopy(self.data)
            action(broken)
            with self.assertRaises(ValueError):
                report.validate(broken)

    def test_missing_and_multiplexed(self):
        raw = "12,,cycles:u,13,100.00,,\n" + "".join(
            f"11,,{name}:u,13,99.99,,\n" for name in lc.EVENTS["core"][1:])
        self.assertEqual(lc.parse_perf(raw, "core")["counts"]["cycles"], 12)
        for invalid in (raw.replace(":u", ":k"), raw + raw, raw.replace("12,", "<not counted>,"),
                        raw.replace("99.99", "99.49"), raw.splitlines()[0]):
            with self.assertRaises(ValueError):
                lc.parse_perf(invalid, "core")
        for field in ("counts", "runningPercent", "runtimeNs"):
            sample = copy.deepcopy(next(s for s in self.data["rows"] if s["phase"] == "cache"))
            sample[field]["LLC-loads"] = -1
            with self.assertRaises(ValueError):
                report.verify_sample(sample)

    def test_known_bad_rss_excluded(self):
        result = report.summarize(self.data["rows"])
        self.assertEqual(len(result), len(lc.BENCH) * len(lc.ENGINES))
        self.assertNotIn("rssMiB", report.csv_text(result))
        control = result["literal", "current"]
        self.assertAlmostEqual(control["LLCMPKI"], 1000 * control["LLC-load-misses"]["median"]
                               / control["instructions"]["median"])

    def test_profile(self):
        meta = self.data["metadata"]
        report.validate_profile(meta, self.profile)
        for action in (lambda p: p.update(binary="changed"),
                       lambda p: p["rows"]["literal"][0].update(lost=1),
                       lambda p: p["rows"]["literal"][0].update(total=0),
                       lambda p: p["rows"]["literal"].pop()):
            bad = copy.deepcopy(self.profile)
            action(bad)
            with self.assertRaises(ValueError):
                report.validate_profile(meta, bad)
        text = "# Total Lost Samples: 0\n50.00%|100|[.] lean_array_push\n50.00%|100|[.] lean_dec_ref"
        self.assertEqual(aggregate(text)["counts"], {"array": 100, "referenceCounting": 100})
        for bad in (text.replace("Samples: 0", "Samples: 1"), text.replace("#", ""),
                    text.replace("100", "3")):
            with self.assertRaises(ValueError):
                aggregate(bad)


if __name__ == "__main__":
    unittest.main()
