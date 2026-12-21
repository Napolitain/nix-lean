#!/usr/bin/env python3
"""Replay library declarations and enforce an allowlist on #print axioms output."""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
VENDOR = ROOT / "vendor/lean4-hash"


def replay_library():
    sources = [ROOT / "NixLean.lean", *sorted((ROOT / "NixLean").rglob("*.lean"))]
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources]
    dependency = [".".join(p.relative_to(VENDOR).with_suffix("").parts)
                  for p in sorted(VENDOR.rglob("*.lean"))]
    if not dependency:
        raise ValueError("no vendored Lean modules to check")
    subprocess.run(["lake", "build", *modules, *dependency], cwd=ROOT, check=True)
    # Each concurrent replay loads an import environment. Bound the number
    # of workers even when Lake has access to a large build machine.
    result = subprocess.run(
        ["lake", "env", "leanchecker", "--verbose", "NixLean", "Hash.Sha256"], cwd=ROOT,
        env=dict(os.environ, LEAN_NUM_THREADS="2"), text=True,
        stdout=subprocess.PIPE, check=True)
    checked = set(re.findall(r"^replaying (\S+)$", result.stdout, re.M))
    missing = set(modules + dependency) - checked
    if missing:
        raise ValueError(f"leanchecker did not replay {sorted(missing)}")
    print(f"Kernel replay checked all {len(modules)} NixLean library modules and {len(dependency)} dependencies")


def audit():
    audits = sorted((ROOT / "Tests").glob("*Audit.lean"))
    proof_modules = sorted((ROOT / "NixLean/Proofs").rglob("*.lean"))
    if not audits or not proof_modules:
        raise ValueError("no proofs to check")
    # Reject known proof escape hatches throughout the project, even in
    # declarations that the explicit dependency reports do not reach.
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("NixLean/**/*.lean"),
               *ROOT.glob("Tests/**/*.lean"), *ROOT.glob("Benchmarks/**/*.lean"),
               *ROOT.glob("vendor/**/*.lean")]
    for path in sources:
        for n, line in enumerate(path.read_text().splitlines(), 1):
            if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|ofReduceNat)\b", line):
                raise ValueError(f"{path}:{n} contains a forbidden proof mechanism")
    replay_library()
    total = 0
    for path in audits:
        count = len(re.findall(r"^#print axioms ", path.read_text(), re.M))
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path.relative_to(ROOT))],
            cwd=ROOT, text=True, stdout=subprocess.PIPE)
        output = result.stdout
        print(output, end="")
        result.check_returncode()
        reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output)
        if not count or len(reports) != count:
            raise ValueError(f"{path} expected {count} reports, found {len(reports)}")
        for theorem, deps in reports:
            unexpected = {d.strip() for d in deps.split(",") if d.strip()} - ALLOWED
            if unexpected:
                raise ValueError(f"{theorem} has unexpected dependencies {unexpected}")
        total += count
    print(f"{total} axiom reports checked across {len(audits)} audit files")


if __name__ == "__main__":
    try:
        audit()
    except (ValueError, subprocess.CalledProcessError) as err:
        sys.exit(str(err))
