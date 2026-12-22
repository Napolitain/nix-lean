"""Replay the release profile and exercise metadata mutations. No collection or store access."""
import argparse
import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import graph_provenance as g

BASE = g.b.ROOT / "Benchmarks" / "results"
GRAPH = BASE / "linux-graph-planner.json"
REGISTRATION = BASE / "linux-graph-planner-register.json"
REVISION = "31593db38a5aad5e2f12f6a22bb3b8543b3bd4cc"


class Evidence(unittest.TestCase):
    def setUp(self):
        self.profile = g.read(BASE / "planner-profile.json")
        self.binary = self.profile["binary"]
        self.paths = (GRAPH, REGISTRATION)
        self.binding = ("current", REVISION, *self.paths)
        self.cases = g.fb.manifest(*g.fb.examples("hello", 1))

    def test_published_profile(self):
        selected = g.verify(self.profile, [self.binding])
        self.assertEqual(list(selected["current"]), ["x86_64-linux"])
        self.assertEqual(selected["current"]["x86_64-linux"]["derivations"], 621)
        all_targets = g.check_engine(self.binary, self.cases, *self.paths,
                                     release_hash=self.profile["build"]["releaseSha256"],
                                     revision=REVISION)
        self.assertEqual(len(all_targets), 3)
        self.assertEqual(sum(r["atermBytes"] for r in all_targets.values()), 4265310)
        self.assertEqual(sum(r["derivationEdges"] for r in all_targets.values()), 6513)

    def test_engine_and_roles(self):
        for names in ([], ["x86_64-linux", "drv-x86_64-linux"], "hello-x86_64-linux", "unknown"):
            with self.subTest(names=names), self.assertRaises(ValueError):
                g.check_engine(self.binary, names, *self.paths)
        for bindings in ([], [self.binding, self.binding], [("previous", *self.binding[1:])]):
            with self.assertRaises(ValueError):
                g.verify(self.profile, bindings)
        with self.assertRaisesRegex(ValueError, "executable digest"):
            g.check_engine("0" * 64, g.SYSTEMS, *self.paths)
        with self.assertRaisesRegex(ValueError, "release digest"):
            g.check_engine(self.binary, g.SYSTEMS, *self.paths, revision=REVISION, release_hash="0" * 64)
        with self.assertRaisesRegex(ValueError, "full Hello process"):
            g.verify(g.read(BASE / "metadata-json.json.gz"), [self.binding])

    def test_process_join(self):
        # Exercise only the role join with the same known binary in two slots.
        # This is not a collected comparison or a synthetic timing record.
        binaries = dict(previous=self.binary, current=self.binary)
        paths = {k: self.paths for k in binaries}
        self.assertEqual(set(g.bind(binaries, self.cases, paths)), set(binaries))
        with self.assertRaisesRegex(ValueError, "own evidence"):
            g.bind(binaries, self.cases, {"current": self.paths})
        with self.assertRaisesRegex(ValueError, "executable digest"):
            g.bind(dict(binaries, previous="0" * 64), self.cases, paths)
        for field, value in (("exprSha256", "0" * 64), ("expectedSha256", "0" * 64),
                             ("readOnly", False), ("lib", 1), ("vm", True), ("encoded", True)):
            cases = copy.deepcopy(self.cases)
            cases["drv-aarch64-darwin"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                g.bind(binaries, cases, paths)

    def changed(self, path, mutate):
        read = g.read
        doc = read(path)
        mutate(doc)
        with patch.object(g, "read", side_effect=lambda p: doc if p == path else read(p)):
            return g.check_engine(self.binary, "drv-x86_64-linux", *self.paths)

    def test_inventories(self):
        for path in self.paths:
            for field, value in (("sandbox", "darwin"), ("nixleanSHA256", "0" * 64),
                                 ("nixpkgs", {}), ("nix", "wrong")):
                with self.subTest(file=path.name, field=field), self.assertRaises(ValueError):
                    self.changed(path, lambda d: d.update({field: value}))
            # Even an unprofiled system must retain the exact typed inventory.
            key = "hello.aarch64-linux"
            with self.assertRaises(ValueError):
                self.changed(path, lambda d: d["cases"].pop(key))
            for field, old in g.read(path)["cases"][key].items():
                value = False if old == 0 else old + 1 if type(old) is int else "altered"
                with self.subTest(file=path.name, field=field), self.assertRaises(ValueError):
                    self.changed(path, lambda d: d["cases"][key].update({field: value}))
            self.changed(path, lambda d: d["cases"].pop("single"))
        frozen = g.b.ROOT / "docs" / "results" / "graph.json"
        with self.assertRaisesRegex(ValueError, "canonical graph"):
            self.changed(frozen, lambda d: d["cases"]["hello.x86_64-linux"].update(outputs=1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--graph", type=Path, default=GRAPH)
    parser.add_argument("--registration", type=Path, default=REGISTRATION)
    args, remainder = parser.parse_known_args()
    GRAPH, REGISTRATION = args.graph, args.registration
    unittest.main(argv=[sys.argv[0], *remainder])
