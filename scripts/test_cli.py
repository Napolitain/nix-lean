#!/usr/bin/env python3
"""Exercise the installed command boundary with private, disposable fixtures."""

import json
import platform
import time
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / ".lake/build/bin/nixlean"


class CLI(unittest.TestCase):
    def setUp(self):
        fixture = tempfile.TemporaryDirectory()
        self.addCleanup(fixture.cleanup)
        self.parent = Path(fixture.name).resolve()
        self.root = self.parent / "tree"
        self.root.mkdir()

    def cli(self, *args, status=0, category=None):
        proc = subprocess.run([str(BINARY), *args], cwd=self.root, timeout=10,
                              text=True, capture_output=True)
        self.assertEqual(proc.returncode, status, (args, proc.stderr))
        if category:
            self.assertIn(f"error[{category}]", proc.stderr)
            self.assertEqual(proc.stdout, "")
        return proc

    def expr(self, source, *args, **kwargs):
        return self.cli("eval", "--expr", source, *args, **kwargs)

    def test_profiles(self):
        # Supply only an explicit sentinel. Never print the caller's environment.
        environ = {"NIXLEAN_SENTINEL": "seen"}
        query = '[ (builtins.getEnv "NIXLEAN_SENTINEL") (builtins ? currentSystem) ' \
                '(builtins ? currentTime) builtins.storeDir ]'
        for flags, value in [([], ["", False, False, "/nix/store"]),
                             (["--impure"], ["seen", True, True, "/nix/store"])]:
            proc = subprocess.run([str(BINARY), "eval", "--json", *flags, "--expr", query],
                                  cwd=self.root, env=environ, capture_output=True, timeout=10)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout), value)
        arch = {"arm64": "aarch64"}.get(platform.machine(), platform.machine())
        expected = arch + "-" + platform.system().lower()
        body = '[ builtins.currentSystem __currentSystem builtins.currentTime __currentTime ]'
        (self.root / "host.nix").write_text(body)
        for flags in ([], ["--no-globals-cache"]):
            before = int(time.time())
            observed = json.loads(self.expr('import ./host.nix', '--impure', '--json', *flags).stdout)
            self.assertEqual(observed[:2], [expected, expected])
            self.assertEqual(observed[2], observed[3])
            self.assertTrue(before <= observed[2] <= int(time.time()))
        self.expr('__currentTime', status=1, category='undefined')
        self.expr('builtins.currentSystem', status=1, category='missing')
        self.expr('42', '--engine', 'vm', '--impure', status=2)
        self.expr('42', '--engine', 'vm', '--read-only', status=2)
        self.expr('builtins.readFile ../outside', '--impure', status=1, category='io')

    def test_string_encoding(self):
        def nix_literal(value):
            return json.dumps(value, ensure_ascii=False).replace("$" + "{", "\\$" + "{")

        controls = "".join(map(chr, range(1, 32)))
        text = controls + ' " / \\ È 🙂 ' + "$" + "{unsafe}"
        raw = json.dumps(text)
        expr = "builtins.fromJSON " + nix_literal(raw)
        expected = json.dumps(text, ensure_ascii=False)
        self.assertEqual(self.expr(expr, "--json").stdout, expected + "\n")
        self.assertEqual(self.expr(f"builtins.toJSON ({expr})", "--raw").stdout, expected)
        for engine in ("vm", "interpreter"):
            for value in ["", "\n\r\t\"\\", "€🐈", "$" + "{do not interpolate}"]:
                observed = self.expr(nix_literal(value), "--engine", engine, "--json")
                self.assertEqual(observed.stdout, json.dumps(value, ensure_ascii=False) + "\n")
        for code in ("00Af", "00aF", "00AF"):
            expr = "builtins.fromJSON " + nix_literal('"\\u' + code + '"')
            self.assertEqual(self.expr(expr, "--raw").stdout, "¯")
        for code in ("0", "00G1", "００００", "D800", "DC00", "0000", "D800\\u0001"):
            expr = "builtins.fromJSON " + nix_literal('"\\u' + code + '"')
            self.expr(expr, status=1, category="serialization")

    def test_home_paths(self):
        # A caller-controlled, synthetic HOME which differs from the module directory.
        home = self.root / "home with space"
        home.mkdir()
        (home / "inner").mkdir()
        (home / "value.nix").write_text("42")
        (home / "text").write_text("ok")
        (self.parent / "outside").write_text("denied")
        (home / "escape").symlink_to(self.parent / "outside")
        (self.root / "entry.nix").write_text('import ~/${"value"}.nix')
        (self.root / "lazy.nix").write_text("if true then 42 else ~/unused")

        def command(*args, env=None, status=0, category=None):
            proc = subprocess.run([str(BINARY), *args], cwd=self.root, timeout=10,
                                  text=True, capture_output=True,
                                  env={"HOME": str(home)} if env is None else env)
            self.assertEqual(proc.returncode, status, proc.stderr)
            if category:
                self.assertIn(f"error[{category}]", proc.stderr)
                self.assertEqual(proc.stdout, "")
            return proc.stdout

        def evaluate(source, **options):
            return command("eval", "--impure", "--expr", source, **options)

        self.assertEqual(evaluate("import ./entry.nix"), "42\n")
        self.assertEqual(evaluate("import ./lazy.nix"), "42\n")
        self.assertEqual(evaluate("import ~/inner/../value.nix"), "42\n")
        self.assertEqual(evaluate("builtins.readFile ~/inner/../text"), '"ok"\n')
        self.assertEqual(evaluate("let x = ~/inner/../text; in toString x"),
                         json.dumps(str(home) + "/inner/../text", ensure_ascii=False) + "\n")
        for source in ("builtins.readFile ~/../../outside", "builtins.readFile ~/escape",
                       'builtins.readFile ~/${"../../outside"}', "import ~/../../outside"):
            evaluate(source, status=1, category="io")
        command("eval", "--expr", "import ./lazy.nix", status=1, category="io")
        self.assertEqual(command("eval", "--expr", "let x = import ./lazy.nix; in 42"), "42\n")
        command("parse", "--impure", "--quiet", "entry.nix")
        command("parse", "--quiet", "entry.nix", status=1, category="io")
        for env in ({}, {"HOME": "relative"}):
            self.assertEqual(evaluate("42", env=env), "42\n")
            evaluate("toString ~/missing", env=env, status=2, category="unsupported")

    def test_examples(self):
        self.assertEqual(self.cli("--version").stdout.strip(), "nixlean 0.1.0")
        self.assertIn("--no-globals-cache", self.cli("--help").stdout)
        example = ROOT / "examples/answer.nix"
        self.assertEqual(self.cli("eval", "--json", "--file", str(example)).stdout,
                         '{"answer":42}\n')
        self.assertIn("letIn", self.cli("parse", str(example)).stdout)
        self.assertEqual(self.cli("parse", "--quiet", str(example)).stdout, "")
        self.assertEqual(self.expr('"x\\nλ"', "--raw").stdout, "x\nλ")

    def test_invalid_args(self):
        for args in [[], ["--raw", "--json", "--expr", "1"],
                     ["--engine", "fake", "--expr", "null"], ["--no-opt", "--expr", "1"],
                     ["--expr", "2", "--file", "missing"], ["--expr", "2", "--repeat", "0"],
                     ["--engine", "vm", "--no-globals-cache", "--expr", "1"],
                     ["--expr", "2", "--max-depth", "9999"]]:
            with self.subTest(args=args):
                self.cli("eval", *args, status=2)

    def test_vm(self):
        text = 'let x = 20; in if true then (y: x + y) 22 else throw "bad"'
        (self.root / "example.nix").write_text(text)
        dump = self.cli("compile", "--dump-bytecode", "--no-opt", "example.nix")
        self.assertIn("LOAD", dump.stdout)
        self.assertIn("BIND_THUNK", dump.stdout)
        for option in ([], ["--no-fold"], ["--no-prune"], ["--no-opt"]):
            observed = self.expr(text, "--engine", "vm", "--json", "--stats", "--repeat",
                                 "5", *option)
            self.assertEqual(observed.stdout, "42\n")
            stats = json.loads(observed.stderr)
            self.assertEqual(stats["runs"], 5)
            self.assertEqual(stats["engine"], "vm")
            self.assertEqual(stats["fold"], not set(option).intersection(["--no-fold", "--no-opt"]))
            self.assertEqual(stats["prune"], not set(option).intersection(["--no-prune", "--no-opt"]))
        self.expr("rec { x = 42; }", "--engine", "vm", status=2, category="unsupported")
        self.expr("42", "--engine", "vm", "--fuel", "0", status=3, category="resource")

    def test_positions(self):
        text = "\n  __curPos"
        path = self.root / "where.nix"
        path.write_text(text)
        expected = {"line": 2, "column": 3, "file": str(path)}
        self.assertEqual(json.loads(self.cli("eval", "--file", str(path), "--json").stdout),
                         expected)
        self.assertEqual(self.expr(text, "--json").stdout, "null\n")
        path.write_text("let x = 42; in\n  missing")
        self.assertIn(f"{path}:2:3:", self.cli("eval", "--file", str(path), status=1,
                                              category="undefined").stderr)
        path.write_bytes(b'"a\0b"')
        self.cli("eval", "--file", str(path), status=1, category="serialization")
        self.expr("builtins.readFile ./where.nix", status=1, category="serialization")

    def test_definition_sites(self):
        path = self.root / "fields.nix"
        path.write_text("""let
  v = 1;
  attr = {
    x  =  1;
    "quoted" = v;
    ${"key"} = "foo";
    z.b.c = "z";
    inherit v;
    inherit (attr.z.b) c;
  };
  pos = builtins.unsafeGetAttrPos;
  smaller = builtins.removeAttrs attr ["key"];
  intersect = builtins.intersectAttrs {x=2;} attr;
  mapped = builtins.mapAttrs (_: x: x) attr;
  other = attr // { v = "here"; };
  k = "dynamic";
in
[
  (pos "x" attr)
  (pos "v" attr)
  (pos "c" attr)
  (pos "key" attr)
  (pos "quoted" attr)
  (pos "z" attr)
  (pos "b" attr.z)
  (pos "c" attr.z.b)
  (pos "x" smaller)
  (pos "x" intersect)
  (pos "x" mapped)
  (pos "x" other)
  (pos "v" other)
  (pos "dynamic" { ${k} = 3; })
]
""")
        expected = [(4, 5), (8, 13), (9, 24), (6, 5), (5, 5), (7, 5), (7, 5),
                    (7, 5), (4, 5), (4, 5), None, (4, 5), (15, 21), (32, 20)]
        want = [dict(file=str(path), line=p[0], column=p[1]) if p else None for p in expected]
        for flags in ([], ["--no-fast-intersect"]):
            observed = self.cli("eval", "--file", str(path), "--json", *flags)
            self.assertEqual(json.loads(observed.stdout), want)

    def test_formal_sites(self):
        path = self.root / "formal.nix"
        source = """let
  f = args@{ zeta ? throw "not forced",
    apple, ... }: args;
  pos = key: builtins.unsafeGetAttrPos key (builtins.functionArgs f);
in [ (pos "zeta") (pos "apple") (pos "args") ]
"""
        path.write_text(source)
        expected = [dict(column=14, file=str(path), line=2),
                    dict(column=5, file=str(path), line=3), None]
        self.assertEqual(json.loads(self.cli("eval", "--file", str(path), "--json").stdout),
                         expected)
        self.assertEqual(json.loads(self.expr(source, "--json").stdout), [None, None, None])

    def test_intersection(self):
        src = """let
          f = x: x;
          xs = builtins.intersectAttrs {f = throw "left";} {inherit f; x = throw "right";};
        in [ (builtins.attrNames xs) ([ xs.f ] == [ f ]) (xs == {inherit f;})
             (builtins.attrValues xs == [ f ]) ]"""
        for flags in ([], ["--no-fast-intersect"]):
            result = self.expr(src, "--stats", "--json", *flags)
            self.assertEqual(result.stdout, '[["f"],false,true,true]\n')
            self.assertEqual(json.loads(result.stderr)["fastIntersect"], not flags)

    def test_unary_calls(self):
        no_pack, no_batch = "--no-compact-calls", "--no-batch-calls"
        for flag in (no_pack, no_batch):
            self.expr("1", "--engine", "vm", flag, status=2)
            self.cli("parse", "--expr", "1", flag, status=2)

        # Both long-lived outer calls and the inner generated values are
        # shared. Only the first element is successful, the last stays lazy.
        src = """let
          xs = builtins.genList (n: builtins.trace ("g" + toString n) n) 3;
          ys = map (x: if x == 0 then 42 else throw "bad") xs;
          at = builtins.elemAt ys;
          ok = i: (builtins.tryEval (at i)).success;
        in [ (at 0) (at 0) (ok 1) (ok 1) (builtins.length ys) ]"""
        baseline = None
        for flags in ([no_pack, no_batch], [no_pack], [no_batch], []):
            result = self.expr(src, "--stats", "--json", *flags)
            self.assertEqual(json.loads(result.stdout), [42, 42, False, False, 3])
            lines = result.stderr.splitlines()
            self.assertEqual(lines[:-1], ["trace: g0", "trace: g1"])
            stats = json.loads(lines[-1])
            self.assertIs(stats.pop("compactCalls"), no_pack not in flags)
            self.assertIs(stats.pop("batchCalls"), no_batch not in flags)
            for k in ("parseNs", "validateNs", "compileNs", "evalNs"):
                stats.pop(k)
            if baseline is None:
                baseline = stats
            self.assertEqual(stats, baseline)
            for source, category in [
                    ("let ys = map (x: builtins.head ys) [ 0 ]; in builtins.head ys", "recursion"),
                    ("let ys = builtins.genList (_: builtins.head ys) 1; in builtins.head ys", "recursion"),
                    ('builtins.genList (throw "fn") (-1)', "index"),
                    ('builtins.genList (throw "fn") 0', "throw"),
                    ('builtins.genList (throw "fn") 1000001', "throw"),
                    ('builtins.genList null 0', "type"),
                    ('map (throw "fn") 1', "type")]:
                self.expr(source, *flags, status=1, category=category)
            empty = self.expr('map (throw "fn") []', "--json", *flags)
            self.assertEqual(empty.stdout, "[]\n")
            self.expr("builtins.genList (x: x) 256", "--max-cells", "256", *flags,
                      status=3, category="resource")

    def test_unary_retention_schema(self):
        expr = "builtins.length (map (x: x) (builtins.genList (n: n) 3))"
        for flags, bucket in (([], "call1"), (["--reference"], "call1"),
                              (["--calls"], "packed1"), (["--reference", "--calls"], "call1")):
            proc = subprocess.run([BINARY.with_name("retention"), *flags, expr], cwd=self.root,
                                  text=True, capture_output=True, timeout=10, check=True)
            data = json.loads(proc.stdout)
            self.assertEqual(data["result"], "3")
            counts = data["cells"]
            self.assertEqual(sum(counts.values()), data["heap"])
            self.assertEqual(counts[bucket], 6)
            self.assertEqual(counts.get("call1", 0) + counts.get("packed1", 0), 6)

    def test_direct_frames(self):
        disabled = "--no-direct-frames"
        self.expr("1", "--engine", "vm", disabled, status=2)
        self.cli("parse", "--expr", "1", disabled, status=2)
        successes = [
            ('(x: with (throw "unused"); x) 42', 42, []),
            ('let f = x: y: with { x = 0; z = 2; }; x + y + z; in f 20 20', 42, []),
            ('(x: ((x: y: x) 42 (throw "unused"))) (throw "unused")', 42, []),
            ('(a: args@{ x, y ? a, ... }: with args; [ a x y z ]) 1 { x = 2; a = 99; z = 4; }',
             [1, 2, 1, 4], []),
            ('(x: let y = x; in [ x ] == [ y ]) (z: z)', True, []),
            ('(x: (rec { y = x; z = y; __overrides = { y = 42; }; }).z) 1', 42, []),
            ('(__curPos: __curPos) (throw "ignored")', None, []),
            ('builtins.genList (n: (x: y: x + y) n 1) 3', [1, 2, 3], []),
            ('let f = (x: _: x) (builtins.trace "once" 21); in f 1 + f 2', 42, ["trace: once"]),
            ('(x: with (throw "outer"); with (builtins.trace "inner" {y = 42;}); y) 0',
             42, ["trace: inner"]),
        ]
        for source, expected, trace in successes:
            baseline = None
            for flags in ([disabled], [], [disabled, "--no-shared-ops"], ["--no-shared-ops"]):
                result = self.expr(source, "--stats", "--json", *flags)
                self.assertEqual(json.loads(result.stdout), expected, source)
                lines = result.stderr.splitlines()
                self.assertEqual(lines[:-1], trace, source)
                stats = json.loads(lines[-1])
                self.assertIs(stats.pop("directFrames"), disabled not in flags)
                self.assertIs(stats.pop("sharedOps"), "--no-shared-ops" not in flags)
                for k in ("parseNs", "validateNs", "compileNs", "evalNs"):
                    stats.pop(k)
                if baseline is None:
                    baseline = stats
                self.assertEqual(stats, baseline, source)
        for source, category in [
                ('(x: x) (throw "demanded")', "throw"),
                ('(x: let x = x; in x) 1', "recursion"),
                ('(x: ({ y }: x) {}) 1', "argument"),
                ('(x: ({ y }: y) {y = 2; z = x;}) 1', "argument"),
                ('(x: with 1; y) 2', "type")]:
            baseline = self.expr(source, disabled, status=1, category=category)
            self.assertEqual(self.expr(source, status=1, category=category).stderr, baseline.stderr)
        for flags in ([disabled], []):
            self.expr('(x: x) 1', "--fuel", "2", *flags, status=3, category="resource")

    def test_frame_census(self):
        # The first argument retains a closure capturing a simple parameter.
        expr = "builtins.seq ((x: y: x) 42) 1"
        census = []
        for flags in ([], ["--reference"]):
            observed = subprocess.run([BINARY.with_name("retention"), *flags, expr], cwd=self.root,
                                      text=True, capture_output=True, timeout=10, check=True)
            data = json.loads(observed.stdout)
            self.assertEqual(data["result"], "1")
            self.assertGreaterEqual(data["frameRefs"], 2)
            census.append((data["frameRefs"], data["frameFieldRefs"]))
        self.assertEqual(*census)

    def test_distinct_limits(self):
        self.expr("let x = x; in x", status=1, category="recursion")
        self.expr("let f = x: f x; in f 1", "--max-depth", "64", status=3, category="resource")
        self.expr("42", "--fuel", "0", status=3, category="resource")
        self.expr("42", "--max-cells", "0", status=3, category="resource")
        self.expr("42", "--no-globals-cache", "--max-cells", "0", status=3, category="resource")
        self.expr("builtins.tryEval (builtins.genList (x: x) 65536)", "--max-cells", "256",
                  status=3, category="resource")
        self.expr("builtins.getFlake", status=2, category="unsupported")
        self.expr("builtins.tryEval (abort \"stop\")", status=1, category="abort")
        self.expr("if true then 42 else missing", status=1, category="undefined")

    def test_aggregate_limits(self):
        # Shared input remains small while the flattened output exceeds 16 MiB.
        source = 'let s = "' + ("é" * 4096) + '"; xs = builtins.genList (_: s) 2049; in '
        for expr in ['builtins.concatStringsSep "" xs', 'toString xs', 'builtins.toJSON xs',
                     'builtins.concatStringsSep s (builtins.genList (_: "") 2050)']:
            with self.subTest(expr=expr):
                self.expr(source + expr, status=3, category="resource")
        self.expr('let x = "' + ("0" * 8192) + '"; in "' + ('${x}' * 2049) + '"',
                  status=3, category="resource")
        self.expr("builtins.genList (n: n) 9223372036854775807",
                  "--max-cells", "9223372036854775807", status=3, category="resource")
        self.expr("1." + ("2" * 4096), status=3, category="resource")

    def test_globals_and_memoization(self):
        source = 'let x = builtins.trace "once" (20 + 1); in x + x'
        for flags in ([], ["--no-globals-cache"]):
            result = self.expr(source, "--stats", "--repeat", "3", *flags)
            self.assertEqual(result.stdout, "42\n")
            lines = result.stderr.splitlines()
            self.assertEqual(lines[:-1], ["trace: once"] * 3)
            metrics = json.loads(lines[-1])
            self.assertEqual(metrics["globalsCache"], not flags)
            self.assertGreater(metrics["forced"], 0)
            self.assertGreater(metrics["readyReads"], 0)
            self.assertGreaterEqual(metrics["applications"], 2)

    def test_import_identity(self):
        (self.root / "default.nix").write_text('builtins.trace "import" {a=21;}')
        result = self.expr("(import ./.).a + (import ./default.nix).a", "--stats")
        self.assertEqual(result.stdout, "42\n")
        lines = result.stderr.splitlines()
        self.assertEqual(lines[:-1], ["trace: import"])
        stats = json.loads(lines[-1])
        self.assertEqual((stats["imports"], stats["importHits"]), (1, 1))
        (self.root / "loop.nix").write_text("import ./loop.nix")
        self.expr("import ./loop.nix", status=1, category="recursion")

    def session(self, *args):
        proc = subprocess.Popen([str(BINARY), "session", "--stats", *args], cwd=self.root, text=True,
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

        def close():
            proc.kill()
            for pipe in [proc.stdin, proc.stdout, proc.stderr]:
                pipe.close()
            proc.wait()
        self.addCleanup(close)

        def answer(first=False):
            if not first:
                proc.stdin.write("\n")
                proc.stdin.flush()
            return proc.stdout.readline().rstrip("\n"), json.loads(proc.stderr.readline())
        return proc, answer

    def test_session(self):
        main, dep = self.root / "main.nix", self.root / "dep.nix"
        main.write_text("let d = import ./dep.nix; in { a = d.x + 1; b = builtins.length d.y; }")
        dep.write_text("{ x = 1; y = [ 1 2 ]; }")
        proc, answer = self.session("main.nix")
        text, stats = answer(first=True)
        self.assertEqual((text, stats["full"]), ("{ a = 2; b = 2; }", "first"))
        text, stats = answer()
        self.assertEqual((text, stats["full"], stats["reran"]), ("{ a = 2; b = 2; }", "", 0))
        for edited, source, expected in [
                (dep, "{ x = 5; y = [ 1 2 ]; }", "{ a = 6; b = 2; }"),
                (main, "let d = import ./dep.nix; in { a = d.x; }", "{ a = 5; }"),
                (dep, "{ x = 7; }", "{ a = 7; }")]:
            edited.write_text(source)
            text, stats = answer()
            self.assertEqual((text, stats["full"]), (expected, ""))
        # A mistake in either file is an answer, and correcting it is an edit.
        # A broken import does not disturb the last good version: undoing the
        # mistake runs nothing again.
        good = answer()[0]
        for mistake, category in [("{ x = ; }", "syntax"), ("{ x = y; }", "undefined")]:
            for edited, full in [(dep, "broken file"), (main, "")]:
                source = edited.read_text()
                edited.write_text(mistake)
                text, stats = answer()
                self.assertTrue(text.startswith(f"error: {edited}:1:7: error[{category}]"), text)
                self.assertEqual(stats["full"], full)
                edited.write_text(source)
                text, stats = answer()
                self.assertEqual((text, stats["full"], stats["reran"]), (good, "", 0))
        # If the broken file does not decide the answer, the others still count.
        main.write_text("if true then 4 else import ./dep.nix")
        dep.write_text("{ x = ; }")
        self.assertEqual(answer()[0], "4")
        dep.write_text("{ x = 7; }")
        main.write_text("import ./dep.nix")
        self.assertEqual(answer()[0], "{ x = 7; }")
        dep.write_text('throw "no"')
        self.assertTrue(answer()[0].endswith("error[throw]: no"))
        proc.stdin.close()
        self.assertEqual(proc.wait(timeout=10), 0)

    def test_session_observations(self):
        (self.root / "dir").mkdir()
        script = self.root / "dir/run"
        script.write_text("#!")
        (self.root / "main.nix").write_text(
            '{ e = builtins.pathExists ./new; n = builtins.attrNames (builtins.readDir ./dir); p = "${./dir}"; }')
        _, answer = self.session("--json", "--read-only", "--file", "main.nix")
        fresh = lambda: self.cli("eval", "--json", "--read-only", "--file", "main.nix").stdout.rstrip("\n")
        seen = [answer(first=True)[0]]
        self.assertEqual(seen[0], fresh())
        for edit in [lambda: (self.root / "new").touch(), lambda: script.chmod(0o755),
                     lambda: (self.root / "dir/two").touch(), lambda: (self.root / "new").unlink()]:
            edit()
            text, stats = answer()
            self.assertEqual((text, stats["full"]), (fresh(), ""))
            self.assertNotEqual(text, seen[-1])
            seen.append(text)

    def test_session_options(self):
        for flags in [["--repeat", "2"], ["--engine", "vm"], ["--source-view"]]:
            self.assertEqual(self.cli("session", "--expr", "1", *flags, status=2).stdout, "")

    def test_staged_symbols(self):
        (self.root / "order.nix").write_text(
            'let z = alias; alias = x: x; in [ [z] [alias] ([z] == [alias]) ]')
        src = 'let xs = import ./order.nix; in [ (builtins.elemAt xs 2) (builtins.length (import ./order.nix)) ]'
        for flags in ([], ["--no-staged-symbols"]):
            result = self.expr(src, "--stats", "--json", *flags)
            self.assertEqual(result.stdout, "[false,3]\n")
            counts = json.loads(result.stderr)
            self.assertEqual(counts["stagedSymbols"], not flags)
            self.assertEqual((counts["imports"], counts["importHits"]), (1, 1))
        self.expr("42", "--engine", "vm", "--no-staged-symbols", status=2)

    def test_scoped_imports(self):
        (self.root / "inc.nix").write_text("x + 1")
        self.expr("let x = 41; in import ./inc.nix", status=1, category="undefined")
        src = "[ (scopedImport {x=20;} ./inc.nix) (scopedImport {x=41;} ./inc.nix) ]"
        result = self.expr(src, "--stats", "--json")
        self.assertEqual(result.stdout, "[21,42]\n")
        self.assertEqual(json.loads(result.stderr)["importHits"], 0)

    def test_search_paths(self):
        (self.root / "nix").mkdir()
        (self.root / "nix/default.nix").write_text("42")
        self.assertEqual(self.expr("import <a>", "-I", "a=./absent", "-I", "a=./nix").stdout, "42\n")
        self.assertEqual(self.expr("import <nix>", "-I", ".").stdout, "42\n")
        self.expr("<missing>", status=1, category="search")
        self.expr("<abc>", "-I", "a=./nix", status=1, category="search")
        self.assertEqual(self.expr("builtins.nixPath", "--json").stdout, "[]\n")
        self.assertEqual(self.expr("if true then 1 else <missing>").stdout, "1\n")
        self.expr("<pkgs>", "-I", "pkgs=https://example.invalid/nix", status=2,
                  category="unsupported")

    def test_symlinks(self):
        syms = self.root / "aliases"
        syms.mkdir()
        (self.root / "modules").mkdir()
        (self.root / "modules/one.nix").write_text("import ../lib.nix")
        (syms / "modules").symlink_to("../modules")
        (syms / "lib.nix").write_text("42")
        (self.root / "lib.nix").write_text("7")
        self.assertEqual(self.expr("import ./aliases/modules/one.nix").stdout, "42\n")
        (self.root / "one.nix").symlink_to("modules/one.nix")
        self.assertEqual(self.expr("import ./one.nix").stdout, "7\n")
        (self.parent / "outside.nix").write_text("13")
        (self.root / "leak").symlink_to("../outside.nix")
        (self.root / "outside").symlink_to("..")
        (self.root / "d").mkdir()
        (self.root / "d/default.nix").symlink_to("../../outside.nix")
        for source in ["import ./leak", "import ./d", "import ../outside.nix",
                       "builtins.readFile ./leak", "builtins.readDir ./outside",
                       "builtins.readFileType ./outside/outside.nix",
                       "builtins.pathExists ./outside/outside.nix"]:
            with self.subTest(source=source):
                self.expr(source, status=1, category="io")
        (self.root / "dangling").symlink_to("missing")
        self.assertEqual(self.expr("builtins.pathExists ./dangling").stdout, "true\n")
        self.assertEqual(self.expr("builtins.pathExists ./leak").stdout, "true\n")
        self.assertEqual(self.expr('builtins.pathExists (toString ./dangling + "/")').stdout, "false\n")
        self.assertEqual(self.expr('builtins.pathExists (toString ./lib.nix + "/.")').stdout, "false\n")
        self.assertEqual(self.expr("builtins.readFileType ./leak", "--raw").stdout, "symlink")
        self.assertEqual(self.expr("import ../outside.nix", "--root", "..").stdout, "13\n")


if __name__ == "__main__":
    unittest.main()
