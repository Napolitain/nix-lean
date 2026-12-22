#!/usr/bin/env python3
"""Time a live session on a small NixOS server and check every answer.

Each edit starts from the original file and is undone again. All answers must
equal those of Nix for the same file. Nix is a new process each time."""
import argparse
import json
import pathlib
import platform
import statistics
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
EDITS = {
    "Change the host name": ('"demo"', '"demo2"'),
    "Add a package": ("pkgs.git ]", "pkgs.git pkgs.jq ]"),
    "Add a user to a group": ('"wheel" ]', '"wheel" "video" ]'),
    "Open a firewall port, on a new line": (
        "  users.users", "  networking.firewall.allowedTCPPorts = [ 80 ];\n  users.users"),
    "Add a comment line, moving every position": ("{ config", "# a comment\n{ config"),
    "Disable nginx": ("nginx.enable = true", "nginx.enable = false"),
}
LIMITS = ["--read-only", "--nixpkgs-compat", "--source-view", "--root", "/", "--max-depth", "2048",
          "--max-cells", "200000000", "--fuel", "1000000000", "--max-nar-bytes", "268435456",
          "--max-derivation-bytes", "33554432"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=".lake/build/bin/nixlean")
    parser.add_argument("--nixpkgs", required=True)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    base = (HERE / "server.nix").read_text()
    with tempfile.TemporaryDirectory(prefix="nixlean-session-") as folder:
        conf = pathlib.Path(folder).resolve() / "server.nix"
        expr = (f'(import {args.nixpkgs}/nixos/lib/eval-config.nix {{ system = null; modules = [ {conf} '
                '{ nixpkgs.hostPlatform = "x86_64-linux"; } ]; }).config.system.build.toplevel.drvPath')
        texts = {"base": base}
        for name, (old, new) in EDITS.items():
            assert base.count(old) == 1, name
            texts[name] = base.replace(old, new)
        expected, nix = {}, []
        for name, text in texts.items():
            conf.write_text(text)
            start = time.monotonic()
            expected[name] = subprocess.run(["nix-instantiate", "--eval", "--readonly-mode", "--expr", expr],
                                            check=True, capture_output=True, text=True).stdout
            nix.append(time.monotonic() - start)
        times = {name: [] for name in EDITS}
        undo, prepare, reran = [], [], {}
        conf.write_text(base)
        with open(pathlib.Path(folder) / "log", "w+") as sink, open(sink.name) as log, subprocess.Popen(
                [args.binary, "session", "--stats", *LIMITS, "--expr", expr], stdin=subprocess.PIPE,
                stdout=subprocess.PIPE, stderr=sink, text=True) as live:
            def answer(name):
                """Seconds from the request to the answer, and the statistics written after it."""
                start = time.monotonic()
                if name:
                    live.stdin.write("\n")
                    live.stdin.flush()
                text = live.stdout.readline()
                spent = time.monotonic() - start
                if text != expected[name or "base"]: sys.exit(f"{name}: expected {expected[name or 'base']} got {text}")
                line = ""
                while not (line.startswith("{") and line.endswith("\n")):
                    line = log.readline()
                    if live.poll() is not None: sys.exit("the session ended early")
                    time.sleep(.001)
                stats = json.loads(line)
                if name and stats["full"]: sys.exit(f"{name}: evaluated everything: {stats['full']}")
                prepare.append(stats["prepareNs"] / 1e9)
                return spent, stats
            first, _ = answer(None)
            for _ in range(args.rounds):
                for name in EDITS:
                    conf.write_text(texts[name])
                    spent, stats = answer(name)
                    times[name].append(spent)
                    reran[name] = stats["reran"]
                    conf.write_text(base)
                    undo.append(answer("base")[0])
            live.stdin.close()
    ms = lambda xs: {"median": round(statistics.median(xs) * 1000, 1), "max": round(max(xs) * 1000, 1)}
    print(json.dumps({"system": platform.platform(), "firstMs": round(first * 1000), "nixMs": ms(nix),
                      "prepareMs": ms(prepare), "undoMs": ms(undo),
                      "edits": {name: {**ms(xs), "reran": reran[name]} for name, xs in times.items()}}, indent=1))


if __name__ == "__main__":
    main()
