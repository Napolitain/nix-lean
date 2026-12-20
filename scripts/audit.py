#!/usr/bin/env python3
"""Check all proof modules and enforce an allowlist on #print axioms output."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def audit():
    audits = sorted((ROOT / "Tests").glob("*Audit.lean"))
    proof_modules = sorted((ROOT / "NixLean/Proofs").rglob("*.lean"))
    if not audits or not proof_modules:
        raise ValueError("no proofs to check")
    # Reject known proof escape hatches throughout the project, even in
    # declarations that the explicit dependency reports do not reach.
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("NixLean/**/*.lean"),
               *ROOT.glob("Tests/**/*.lean"), *ROOT.glob("Benchmarks/**/*.lean")]
    for path in sources:
        for n, line in enumerate(path.read_text().splitlines(), 1):
            if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|ofReduceNat)\b", line):
                raise ValueError(f"{path}:{n} contains a forbidden proof mechanism")
    modules = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in proof_modules]
    subprocess.run(["lake", "build", *modules], cwd=ROOT, check=True)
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
