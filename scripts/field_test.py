"""Negative checks for a reproducible interpreter comparison."""
from copy import deepcopy
import csv
import json
from pathlib import Path
import tempfile
import unittest

from field_profile import summarize
from field_report import DEFAULT, validate


class Integrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.meta = json.loads(DEFAULT.with_suffix(".json").read_text())
        with DEFAULT.with_suffix(".csv").open(newline="") as src:
            cls.rows = list(csv.DictReader(src))

    def test_complete(self):
        _, observations, _ = validate(self.meta, self.rows)
        self.assertEqual(len(observations) * self.meta["trials"], len(self.rows))

    def test_missing_and_duplicate(self):
        for rows in [self.rows[1:], [self.rows[1], *self.rows[1:]]]:
            with self.assertRaises(ValueError):
                validate(self.meta, rows)

    def test_changed_demand_or_flag(self):
        for field in ("forced", "sharedOps", "evalNs"):
            rows = deepcopy(self.rows)
            row = next(r for r in rows if r["phase"] == "batch" and r["engine"] == "current")
            row[field] = {"forced": "100000001", "sharedOps": "False", "evalNs": "0"}[field]
            with self.assertRaises(ValueError):
                validate(self.meta, rows)

    def test_wrong_census(self):
        meta = deepcopy(self.meta)
        meta["census"]["nixos-ids"]["current"]["heap"] += 1
        with self.assertRaises(ValueError):
            validate(meta, self.rows)

    def test_worker_and_recursion(self):
        lines = """    124 Thread_55
      124 kevent  (in lib)
    124 Thread_56
      124 _lean_main  (in example)
        122 NixLean_Runtime_force  (in example)
          121 NixLean_Runtime_force  (in example)
            32 lean_dec_ref_cold  (in example)
          1 NixLean_Parser_expression  (in example)
        2 NixLean_Parser_expression  (in example)
Total number in stack:
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "sample"
            p.write_text(lines)
            data = summarize(p)
            self.assertEqual(data["samples"], 124)
            self.assertEqual(data["inclusive"]["force"], 122)
            self.assertEqual(data["inclusive"]["rc"], 32)
            self.assertEqual(data["inclusive"]["parser"], 3)


if __name__ == "__main__":
    unittest.main()
