"""Differential checks for Nix extended regular expressions and execution limits."""

import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from differential import verify_nixpkgs
from nix_oracle import Engine, FIXTURES, ROOT, normalized, snapshot


PATTERNS = (
    "a", "ab", "a?", "a*", "a+", "a{0}", "a{1,2}", "a{2,}", "a{0,3}", "a{01}",
    "^", "$", "^$", "^a", "a$", "(^|$)", "a|b", "a|aa", "(a|aa)", "(a)|(b)",
    "(a|aa)(a?)", "(aa|a)(a*)", "((a|b)+)", "((a)|(b))+", "(a(b)?)+", "(a(b)?){2}",
    "(a*)(a*)", "(a?)(a?)", "(a?){2}", "(a*){0}", "(a*){2}", "(a)?", "(ab)?(c*)",
    "(a)?(b)", "a*|b", ".*", ".+", "(.*)", "([ac])", "(a)b", "([^b]*)", "[a-cA-C]+",
    "[^.]*[.][^.]*-.*", "[-+]", "[a-]", "[^-]", "[]a]", "[[]", "[[:space:]]+|([',.!?])",
    "[[:alpha:]_][[:alnum:]_]*", "[[:digit:]]+", "[[:upper:]]+", "[[:lower:]]+",
    "[[:punct:]]", "[[:cntrl:]]", "[[:xdigit:]]+", "[[:graph:]]+", "[[:print:]]+",
    "[[:blank:]]+", "[^[:space:]]+", "(^|.*/)a", "(.*)/([^/]*)", r"\.", r"\+",
    r"\(", r"\)", r"\[", r"\{", r"\|", r"\\", r"\^", r"\$", r"\?", r"\*",
)
SUBJECTS = (
    "", "a", "b", "c", "ab", "bc", "aa", "aaa", "aab", "ba", "baa", "aba", "bba", "abb",
    "aabb", "a/b/a", "a.b-c", "Aa", "AZ09", "1a0", "_9", "a b", "a\nb", "\t", "\r\n",
    "'!,.?", "+-*", "()[]{}", "^$|", "\\.",
)
INVALID = ("[", "(", "[a-", "[z-a]", "[[:notaclass:]]", "a{", "a{3,1}", "\\", "(?=x)")
LIBRARY = (
    '(import ./lib).splitString "." "a..b."',
    '(import ./lib).splitString "+" "a++b"',
    '(import ./lib).splitString "/" "/usr/local/bin"',
    '(import ./lib).splitString "::" "a::b::c"',
    '(import ./lib).strings.trim "  42 \\n\\t"',
    '(import ./lib).strings.toInt "  -42  "',
    '(import ./lib).hasInfix "[a]" "prefix[a]suffix"',
)


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def examples():
    for op, pattern, subject in product(("match", "split"), PATTERNS, SUBJECTS):
        yield f"builtins.{op} {quote(pattern)} {quote(subject)}"
    yield from [
        'builtins.match "." "é"', 'builtins.match ".." "é"', 'builtins.match "(..)" "é"',
        'builtins.match "(.+)" "☃"', 'builtins.match "([[:alpha:]]+)" "é"',
        'builtins.split "(é)" "aéb"', 'builtins.split "." "é"',
        '__match "(foo)" "foo"', '__split "(foo)" "xfooy"',
    ]


def captures():
    """Cross ambiguous alternatives, quantifiers and repeated nested captures."""
    patterns = set()
    atoms = (
        "a", "b", "[ab]", "ab", "ba", "aa", "[a-b]", "^a", "a$", ".", "a(b)?", "b(a)?",
        "(a)|(b)", "(a)+", "(a|aa)", "(aa|a)", "(b|ab)", "(a|b)+", "(a+)(a*)", "(b?)(a+)",
    )
    for atom, suffix in product(atoms, ("*", "+", "?", "{1,2}", "{2}", "{0,2}")):
        patterns.add(f"({atom}){suffix}")
    left = (
        "a*", "a?", "a{0,1}", "^", "a+", "a|b", "aa|a", "(a*)?", "(a+)", "a|aa",
        "(a?)", "(a|aa)", "(ab|a)",
    )
    right = (
        "a*", "b?", "a{0,1}", "a$", "a+", "a|b", "aa|a", "(b*)?", "(a+)", "a|aa",
        "(a?)", "(a|aa)", "(ab|a)",
    )
    for lhs, rhs, operator in product(left, right, ("", "|")):
        patterns.add(f"({lhs}){operator}({rhs})")
    subjects = ["".join(t) for i in range(5) for t in product("ab", repeat=i)]
    for op, pattern, subject in product(("match", "split"), sorted(patterns), subjects):
        yield f"builtins.{op} {quote(pattern)} {quote(subject)}"


def failures():
    for op in ("match", "split"):
        for bad in INVALID:
            yield f'builtins.{op} {quote(bad)} (throw "must not run")'
        yield f'builtins.{op} true (abort "must not run")'
        yield f'builtins.{op} "ab" 12'
        yield f'builtins.{op} (throw "first") (abort "second")'
        yield f'builtins.{op} "[" "x"'
        yield f'builtins.{op} "a" (abort "subject")'
        yield f'builtins.{op} (builtins.trace "pattern" "a") (builtins.trace "subject" "a")'
        yield f'builtins.seq (builtins.{op} "[") 42'


def check_pair(engines, source, root=FIXTURES, require_value=False):
    a, b = [e.eval(source, root, root != FIXTURES)[0] for e in engines]
    if "failure" in a or normalized(a) != normalized(b) or (require_value and "value" not in a):
        raise RuntimeError(f"{source} expected {a!r}, got {b!r}")


def check_batch(engines, cases):
    expr = "[ " + " ".join(f"({s})" for s in cases) + " ]"
    observations = [e.eval(expr)[0] for e in engines]
    if any(set(o) != {"exit", "value"} or o["exit"] != 0 or len(o["value"]) != len(cases)
           for o in observations):
        # Keep the failing input small, including when a single bad pattern
        # prevents the entire batch from returning a list.
        if len(cases) == 1:
            raise RuntimeError(f"{expr} produced {observations!r}")
        mid = len(cases) // 2
        check_batch(engines, cases[:mid])
        check_batch(engines, cases[mid:])
        raise RuntimeError(f"batch-level failure at {cases[0]}")
    for source, expected, actual in zip(cases, *(o["value"] for o in observations)):
        if normalized(expected) != normalized(actual):
            raise RuntimeError(f"{source} expected {expected!r}, got {actual!r}")


def limits():
    # Keep pathological programs away from backtracking implementations.
    unsupported = {"exit": 2, "error": "unsupported"}
    resource = {"exit": 3, "error": "resource"}
    for pattern in ("(a*)*", r"(a)\1", "[[=a=]]", "[[.a.]]"):
        yield f'builtins.match {quote(pattern)} "aa"', unsupported, "feature"
    yield 'builtins.match "(.)(.)" "é"', unsupported, "UTF-8"
    yield 'builtins.split "(.)" "é"', unsupported, "UTF-8"
    for pattern, reason in (
        ("a" * 4097, "4096 bytes"),
        ("(a)" * 65, "capture groups"),
        ("a{4097}", "repetition count"),
        ("(a{1024}){8}", "instructions"),
        ("(" + "a{0}" * 64 + "){1024}", "expansion"),
    ):
        yield f'builtins.match {quote(pattern)} ""', resource, reason
    many = 'let s0 = "a"; ' + "".join(f's{i+1} = s{i} + s{i}; ' for i in range(21)) + 'in '
    overlap = "(" * 64 + ".+$" + ")" * 64
    yield many + 'builtins.match "(a|aa)*b" s13', {"exit": 0, "value": None}, ""
    yield many + 'builtins.match ".*" s21', resource, "1 MiB"
    yield many + 'builtins.split ".*z|a" s13', resource, "work limit"
    yield many + 'builtins.split "x*" s15', resource, "fields"
    yield many + f'builtins.match {quote(overlap)} s19', resource, "16 MiB"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--nixpkgs", type=Path, help="optionally include the pinned library")
    parser.add_argument("--captures", action="store_true", help="include the capture ambiguity matrix")
    args = parser.parse_args()
    with snapshot(args.binary) as path:
        nix = Engine("nix", args.nix, 4)
        lean = Engine("interpreter", path, 4)
        print(f"{nix.version} interpreter sha256={hashlib.sha256(path.read_bytes()).hexdigest()}", flush=True)
        cases = list(examples())
        for i in range(0, len(cases), 200):
            check_batch((nix, lean), cases[i:i + 200])
        print(f"{len(cases)} value comparisons passed", flush=True)
        if args.captures:
            matrix = list(captures())
            for i in range(0, len(matrix), 300):
                check_batch((nix, lean), matrix[i:i + 300])
            print(f"{len(matrix)} capture matrix comparisons passed", flush=True)
        errors = list(failures())
        for expr in errors:
            check_pair((nix, lean), expr)
        print(f"{len(errors)} error and demand probes passed", flush=True)
        bounded = list(limits())
        for expr, expected, reason in bounded:
            actual, proc = lean.eval(expr)
            if normalized(expected) != normalized(actual) or reason not in proc.err:
                raise RuntimeError(f"{expr[:200]} expected {expected!r} ({reason}), "
                                   f"got {actual!r} {proc.err[:300]}")
        print(f"{len(bounded)} NixLean-only boundary probes passed", flush=True)
        if args.nixpkgs:
            pkgs = args.nixpkgs.resolve()
            verify_nixpkgs(nix, pkgs)
            for expr in LIBRARY:
                check_pair((nix, lean), expr, pkgs, require_value=True)
            print(f"{len(LIBRARY)} nixpkgs library calls passed", flush=True)


if __name__ == "__main__":
    main()
