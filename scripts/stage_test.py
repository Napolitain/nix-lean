"""Tests for the comparison plan and replay checks. Simulated records never leave the tests."""
import random
import unittest

import benchmark as b
from linux_counters import EVENTS
import stage_bench as runner
import stage_cases as s
import stage_report as r


def fake_rows(manifest):
    rows = []
    rng = random.Random(runner.SEED)
    todo = runner.schedule(manifest)
    rng.shuffle(todo)
    for trial in range(1, 4):
        rng.shuffle(todo)
        for phase, name, engine in todo:
            row = dict(trial=trial, phase=phase, case=name, engine=engine)
            if phase == "wall":
                row.update(wallNs=1000000, userUs=810, systemUs=110)
            elif phase == "rss":
                row.update(rssBytes=1024*(trial+1))
            else:
                row.update(counts=dict.fromkeys(EVENTS[phase], 100),
                           runtimeNs=dict.fromkeys(EVENTS[phase], 980000),
                           runningPercent=dict.fromkeys(EVENTS[phase], 100))
            rows.append(row)
    return rows


class Plans(unittest.TestCase):
    def test_sizes(self):
        for suite, counts in [("pipeline", (14, 84)), ("controls", (10, 34)), ("corpus", (2, 6)),
                              ("pair", (14, 28)), ("language", (84, 352))]:
            _, manifest = s.plan(suite, 1)
            rows = runner.schedule(manifest)
            self.assertEqual((len(manifest), len(rows) // 4), counts)
            self.assertEqual(len(set(rows)), len(rows))
        small, a = s.plan("language", 1)
        large, c = s.plan("language", 2)
        self.assertEqual(list(small), list(large))
        for name in set(small) - {"literal"}:
            self.assertGreater(c[name]["units"], a[name]["units"])
            self.assertNotEqual(c[name]["exprSha256"], a[name]["exprSha256"])
            self.assertEqual(c[name]["modes"], a[name]["modes"])
        for suite in ("pipeline", "controls", "corpus", "pair", "absent"):
            with self.assertRaises(ValueError):
                s.plan(suite, 2)

    def test_flags(self):
        cases, manifest = s.plan("controls", 1)
        bins = {"digest": "/s/bin/nixlean"}
        for name, entry in manifest.items():
            for mode in entry["modes"]:
                cmd, engine = s.invoke(name, mode, cases, manifest, bins, {}, "", True)
                self.assertEqual(engine, "interpreter")
                self.assertEqual(cmd[-2:], ["--expr", cases[name].expr])
                self.assertIn("--stats", cmd)
                for flag in s.FLAGS.values():
                    expected = mode == flag or mode == "calls-off" and flag in ("no-batch-calls", "no-compact-calls")
                    self.assertEqual(cmd.count("--" + flag), int(expected))
                self.assertEqual("--read-only" in cmd, name.startswith("drv-"))
                self.assertEqual("--nixpkgs-compat" in cmd, name.startswith("drv-"))

    def test_program(self):
        cases, manifest = s.plan("language", 1)
        bins = dict(nix="/a", lix="/b", previous="/c", current="/d")
        for key, entry in manifest.items():
            for mode in entry["modes"]:
                cmd, engine = s.invoke(key, mode, cases, manifest, bins, {}, "")
                self.assertEqual(cmd[0], bins[mode.removeprefix("vm-")])
                self.assertEqual("--read-only" in cmd, entry["readOnly"])
                self.assertNotIn("--stats", cmd)
                self.assertEqual(engine == "vm", mode.startswith("vm-"))
                self.assertEqual(cmd[-2:], ["--expr", cases[key].expr])

    def test_import_default(self):
        _, manifest = s.plan("pair", 1)
        for name, entry in manifest.items():
            for mode, spec in entry["modes"].items():
                self.assertNotIn("--staged-symbols", spec["flags"])
                report = dict.fromkeys(s.FLAGS, True) | dict.fromkeys(s.DEMAND, 1)
                report |= dict.fromkeys(("parseNs", "validateNs", "evalNs", "compileNs"), 1)
                report |= {"engine": "interpreter", "runs": 1}
                for value in (True, False):
                    s.check_stats(name, mode, entry, report | {"stagedSymbols": value})
                for bad in ({"stagedSymbols": 1}, {"directFrames": False}):
                    with self.assertRaises(ValueError):
                        s.check_stats(name, mode, entry, report | bad)

    def test_corpus(self):
        cases, manifest = s.plan("corpus", 1)
        paths = {k: "/test/" + k for k in runner.corpus_tools(manifest)}
        self.assertEqual(len(paths), 3)
        for name, entry in manifest.items():
            for mode in entry["modes"]:
                cmd, engine = s.invoke(name, mode, cases, manifest, {}, paths, "/source")
                self.assertEqual(cmd[-1], "/source")
                self.assertEqual(len(cmd), 3 if name == "lexer-check" else 2)
                ok = entry["expected"] + "\n"
                s.check_output(b.Process(0, ok, ""), name, engine, cases, manifest)
                for bad in (b.Process(0, ok.replace("45956", "45955"), ""), b.Process(0, ok, "error")):
                    with self.assertRaises(ValueError):
                        s.check_output(bad, name, engine, cases, manifest)


class Integrity(unittest.TestCase):
    def test_replay(self):
        _, modes = s.plan("pipeline", 1)
        rows = fake_rows(modes)
        r.verify_rows(rows, modes, 3)
        for invalid in [rows[:-1], [rows[1], rows[0], *rows[2:]], [rows[0], *rows[:-1]]]:
            with self.assertRaises(ValueError):
                r.verify_rows(invalid, modes, 3)

    def test_metrics(self):
        _, modes = s.plan("controls", 1)
        for phase, field, value in [("rss", "rssBytes", 1), ("wall", "wallNs", 0), ("core", "wallNs", 1),
                                    ("cache", "runtimeNs", {}), ("core", "trial", True)]:
            rows = fake_rows(modes)
            next(x for x in rows if x["phase"] == phase)[field] = value
            with self.assertRaises(ValueError):
                r.verify_rows(rows, modes, 3)

    def test_demand(self):
        cases, manifest = s.plan("controls", 1)
        modes = {}
        for name, row in manifest.items():
            modes[name] = {}
            for mode, cfg in row["modes"].items():
                stats = dict.fromkeys(s.DEMAND, 12)
                stats.update(engine="interpreter", runs=1, parseNs=3, validateNs=1, evalNs=10, compileNs=0)
                for field, switch in s.FLAGS.items():
                    state = "--" + switch in cfg["flags"]
                    stats[field] = state if field == "stagedSymbols" else not state
                modes[name][mode] = stats
        info = {"diagnostics": modes}
        r.verify_diagnostics(cases, manifest, info)
        row = modes["map-filter"]["calls-off"]
        row["forced"] += 1
        with self.assertRaisesRegex(ValueError, "demand"):
            r.verify_diagnostics(cases, manifest, info)
        row["forced"] -= 1
        row["compactCalls"] = True
        with self.assertRaisesRegex(ValueError, "selection"):
            r.verify_diagnostics(cases, manifest, info)


if __name__ == "__main__":
    unittest.main()
