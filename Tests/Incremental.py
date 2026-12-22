#!/usr/bin/env python3
"""Compare incremental answers with fresh evaluations over random edits.

Each case is a few files that import each other. One `session` process lives
through a series of edits, and after each one its answer must equal the answer
of a new `eval` process, including the text of errors."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import pathlib
import random
import subprocess
import sys
import tempfile

NAMES = ["a", "b", "c", "d"]


class Program:
    """Random files. Fields refer to other files, to siblings and to data."""

    def __init__(self, rng, root):
        self.rng, self.root = rng, root
        self.files = {"data.txt": self.text(), "list.nix": self.numbers()}
        for i in range(3):
            self.files[f"m{i}.nix"] = self.module(i)
        self.files["dir/one"] = "1"
        self.executable = False
        self.mistake = None

    def text(self):
        return "".join(self.rng.choice("xyz \n") for _ in range(self.rng.randint(0, 6)))

    def numbers(self):
        return "[ " + " ".join(str(self.rng.randint(0, 4)) for _ in range(self.rng.randint(0, 6))) + " ]"

    def expr(self, i, depth, env):
        r = self.rng
        sub = lambda more=(): self.expr(i, depth - 1, env + list(more))
        if depth <= 0:
            return r.choice([str(r.randint(0, 5)), *env, *env, f"self.{r.choice(NAMES)}",
                             "(import ./list.nix)", 'self.missing or 3', 'dep.a'])
        kind = r.randrange(25)
        if kind == 0: return f"(num {sub()} + num {sub()})"
        if kind == 1: return f"(if num {sub()} < num {sub()} then {sub()} else {sub()})"
        if kind == 2: return f"(let v = {sub(['v'])}; w = {sub(['v'])}; in {sub(['v', 'w'])})"
        if kind == 3: return f"(builtins.map (x: {sub(['x'])}) (list {sub()}))"
        if kind == 4: return f"{{ p = {sub()}; q = {sub()}; }}.{r.choice('pqz')}" if r.random() < .8 else f"({{ p = {sub()}; }} // {{ q = {sub()}; }})"
        if kind == 5: return f"((x: y: {sub(['x', 'y'])}) {sub()} {sub()})"
        if kind == 6: return f"(foldr (x: acc: num x + num acc) 0 (list {sub()}))"
        if kind == 7: return f"(builtins.length (list {sub()}))"
        if kind == 8: return f"(builtins.tryEval {sub()})"
        if kind == 9: return f'(if num {sub()} == {r.randint(0, 5)} then throw "t{r.randint(0, 3)}" else {sub()})'
        if kind == 10: return "(builtins.readFile ./data.txt)"
        if kind == 11: return "(builtins.attrNames (builtins.readDir ./dir))"
        if kind == 12: return f"(builtins.pathExists ./dir/{r.choice(['one', 'two'])})"
        if kind == 13: return f"(builtins.mapAttrs (n: x: [ n x {sub(['x'])} ]) {{ k = {sub()}; l = {sub()}; }})"
        if kind == 14: return f"(builtins.filter (x: num x > {r.randint(0, 4)}) (list {sub()}))"
        if kind == 15: return f"(builtins.foldl' (x: y: num x + num y) 0 (list {sub()}))"
        if kind == 16: return f"(rec {{ m = {sub()}; n = [ m m ]; }})"
        if kind == 17: return f"(let s = {{ e = {sub()}; }}; in with s; [ e {sub(['e'])} ])"
        if kind == 18: return f'"s${{toString (num {sub()})}}"'
        if kind == 19: return f"(builtins.seq {sub()} {sub()})"
        if kind == 20: return f"(({{ f ? {sub()}, g ? f }}: [ f g ]) {{ {r.choice(['f', 'g'])} = {sub()}; }})"
        if kind == 21: return f'"${{./{r.choice(["dir", "dir/one", "data.txt"])}}}"'
        if kind == 22: return f"(builtins.path {{ path = ./dir; name = \"n${{toString (num {sub()})}}\"; }})"
        if kind == 23:
            return f"(derivation {{ name = \"d\"; system = \"s\"; builder = \"b\"; n = num {sub()}; f = ./data.txt; }}).drvPath"
        return f"(builtins.elemAt (list {sub()} ++ [ {sub()} {sub()} ]) {r.randint(0, 2)})"

    def module(self, i):
        dep = f"import ./m{i + 1}.nix" if i < 2 else "{ a = 1; b = [ 1 2 ]; }"
        fields = "\n".join(f"    {n} = {self.expr(i, self.rng.randint(0, 3), [])};" for n in NAMES)
        return f"""let
  num = x: if builtins.isInt x then x else if builtins.isList x then builtins.length x else 7;
  list = x: if builtins.isList x then x else [ x 2 ];
  foldr = op: nul: list:
    let len = builtins.length list;
        fold' = n: if n == len then nul else op (builtins.elemAt list n) (fold' (n + 1));
    in fold' 0;
  dep = {dep};
  self = {{
{fields}
  }};
in self
"""

    def edit(self):
        """Change one thing, as a person would. Sometimes nothing changes."""
        r = self.rng
        if self.mistake and r.random() < .7:
            name, text = self.mistake
            self.files[name], self.mistake = text, None
            return
        kind = r.randrange(14)
        if kind == 0: self.files["data.txt"] = self.text()
        elif kind in (1, 2): self.files["list.nix"] = self.numbers()
        elif kind == 3: self.files["dir/two"] = "2"
        elif kind == 4: self.files.pop("dir/two", None)
        elif kind == 5:
            name = f"m{r.randrange(3)}.nix"
            self.files[name] = "# moved\n" + self.files[name]
        elif kind == 6 and r.random() < .3: self.files["list.nix"] = "[ ( ]"
        elif kind == 13:
            # A syntax error or an undefined name, usually corrected next.
            name = r.choice(["m0.nix", "m1.nix", "m2.nix", "list.nix"])
            text = self.files[name]
            self.mistake = name, text
            self.files[name] = r.choice([text + ")", text.replace("]", "] ++ [ nowhere ]", 1), text.replace("=", "= =", 1)])
        elif kind == 12: self.executable = not self.executable
        elif kind == 7:
            i = r.randrange(3)
            self.files[f"m{i}.nix"] = self.module(i)
        else:
            i = r.randrange(3)
            lines = self.files[f"m{i}.nix"].split("\n")
            at = [k for k, line in enumerate(lines) if line.startswith("    ") and line[4:5] in NAMES and line[5:8] == " = "]
            name = lines[r.choice(at)][4]
            at = next(k for k in at if lines[k][4] == name)
            lines[at] = f"    {name} = {self.expr(i, r.randint(0, 3), [])};"
            self.files[f"m{i}.nix"] = "\n".join(lines)

    def write(self):
        (self.root / "dir").mkdir(exist_ok=True)
        for name in ["dir/two"]:
            if name not in self.files: (self.root / name).unlink(missing_ok=True)
        for name, text in self.files.items(): (self.root / name).write_text(text)
        (self.root / "dir/one").chmod(0o755 if self.executable else 0o644)


def run_case(binary, seed, edits):
    counts = {"incremental": 0, "full": 0, "errors": 0, "reran": 0}
    with tempfile.TemporaryDirectory(prefix="nixlean-incremental-") as folder:
        root = pathlib.Path(folder).resolve()
        program = Program(random.Random(seed), root)
        program.write()
        common = ["--stats", "--read-only", "--source-view", "--root", str(root), "--max-depth", "300", "--fuel", "300000", str(root / "m0.nix")]
        with open(root / "log", "w+") as sink, open(root / "log") as log, subprocess.Popen(
                [binary, "session", *common], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=sink, text=True) as live:
            history = []
            for step in range(edits + 1):
                if step:
                    before = dict(program.files)
                    program.edit()
                    program.write()
                    history.append(sorted(k for k in {*before, *program.files} if before.get(k) != program.files.get(k)))
                    live.stdin.write("\n")
                    live.stdin.flush()
                answer = live.stdout.readline().rstrip("\n")
                fresh = subprocess.run([binary, "eval", *common], capture_output=True, text=True, timeout=60)
                expected = fresh.stdout.rstrip("\n") if fresh.returncode == 0 else "error: " + fresh.stderr.split("\n")[0]
                if answer != expected:
                    live.kill()
                    return seed, f"seed {seed}, edit {step}, changed {history[-1:]}:\n  fresh       {expected}\n  incremental {answer}", counts
                # The statistics line follows the answer.
                while True:
                    line = log.readline()
                    if line.startswith("{") and line.endswith("\n"): break
                    if live.poll() is not None: return seed, f"seed {seed}: session ended early", counts
                stats = json.loads(line)
                counts["errors"] += fresh.returncode != 0
                counts["full" if stats["full"] else "incremental"] += 1
                reason = "full " + stats["full"].split(":")[0]
                if stats["full"]: counts[reason] = counts.get(reason, 0) + 1
                if not stats["full"]: counts["reran"] += stats["reran"]
            live.stdin.close()
            if live.wait(timeout=30): return seed, f"seed {seed}: exit {live.returncode}", counts
    return seed, None, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=".lake/build/bin/nixlean")
    parser.add_argument("--cases", type=int, default=60)
    parser.add_argument("--edits", type=int, default=12)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    binary = str(pathlib.Path(args.binary).resolve())
    total, failed = {}, []
    with ThreadPoolExecutor(args.jobs) as pool:
        for _, problem, counts in pool.map(lambda s: run_case(binary, s, args.edits), range(args.seed, args.seed + args.cases)):
            for key, n in counts.items(): total[key] = total.get(key, 0) + n
            if problem: failed.append(problem)
    for problem in failed[:5]: print(problem, file=sys.stderr)
    print(json.dumps({"cases": args.cases, "failed": len(failed), **total}))
    if not total["incremental"]: sys.exit("no incremental answer was tested")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
