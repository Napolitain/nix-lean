"""Observe warning order, memoization and error boundaries independently of the JSON result."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import ANSI, Engine, ROOT, normalized, snapshot

CASES = (
    ('builtins.warn "notice" 42', ["evaluation warning: notice"]),
    ('let x = builtins.warn "once" 21; in x + x', ["evaluation warning: once"]),
    ('if false then builtins.warn "unused" 1 else 2', []),
    ('builtins.warn "a" (builtins.trace "b" (builtins.warn "c" 1))',
     ["evaluation warning: a", "trace: b", "evaluation warning: c"]),
    ('builtins.warn "same" (builtins.warn "same" true)',
     ["evaluation warning: same", "evaluation warning: same"]),
    ('builtins.warn (builtins.trace "evaluated first" "m") 7',
     ["trace: evaluated first", "evaluation warning: m"]),
    ('builtins.warn "before throw" (throw "bad")', ["evaluation warning: before throw"]),
    ('builtins.warn (throw "bad") (builtins.warn "late" 0)', []),
    ('builtins.warn 1 (builtins.trace "late" false)', []),
    ('builtins.warn "雪" [ 1 2 ]', ["evaluation warning: 雪"]),
)


def events(proc, upstream):
    lines = proc.err.splitlines()
    if upstream:
        lines = [ANSI.sub("", json.loads(s[5:]).get("msg", "")) for s in lines if s.startswith("@nix ")]
    return [s for s in lines if s.startswith(("evaluation warning: ", "trace: "))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 6)
    with snapshot(args.binary) as binary:
        lean = Engine("interpreter", binary, 6)
        for expr, expected in CASES:
            ref, left = nix.eval(expr)
            observed, right = lean.eval(expr)
            if (left.failure or right.failure or normalized(ref) != normalized(observed)
                    or events(left, True) != expected or events(right, False) != expected):
                raise ValueError(f"{expr} produced different messages or outcome: {left} vs {right}")
    print(f"{len(CASES)} ordered warning and trace comparisons passed")


if __name__ == "__main__":
    main()
