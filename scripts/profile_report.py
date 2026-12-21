#!/usr/bin/env python3
"""Check aggregated user-mode call-chain evidence and reproduce the tables."""
import argparse
from collections import Counter
import json
from pathlib import Path

import benchmark as b
import feature_profile as f
from feature_report import check_revisions
from linux_report import require, sha


def labels(rules):
    helpers = ["helper"] if rules is f.PROJECT else []
    return [label for label, _ in rules] + helpers + ["unknown"]


def check_profile(profile, revision=None):
    lock = json.loads((b.ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    require(all(profile["nixpkgs"][k] == lock[k] for k in ("rev", "narHash")), "different nixpkgs")
    require(type(profile["cpu"]) is int and profile["cpu"] >= 0, "missing CPU")
    require(profile["machine"]["os"] == "Linux" and profile["settings"], "missing Linux configuration")
    require(sha(profile["binary"]) and sha(profile["perfSha256"]) and
            profile["perf"].startswith("perf version "), "missing binary metadata")
    require(sha(profile["build"]["releaseSha256"]) and "-O3" in profile["build"]["flags"]
            and "-DNDEBUG" in profile["build"]["flags"], "missing release build")
    scripts = profile["harness"]
    extras = {"feature_profile.py", "linux_profile.py"}
    require(set(scripts) == set(f.fb.HARNESSES) | extras and all(sha(s) for s in scripts.values()),
            "missing collector provenance")
    if revision:
        check_revisions(dict(builds={"current": profile["build"]}, harness=scripts), {"current": revision})
        for name in extras:
            require(scripts[name] == f.fb.file_hash(b.ROOT / "scripts" / name), "different collector")
    require(type(profile["rounds"]) is int and profile["rounds"] >= 3, "missing repetitions")
    require(profile["stack"] == f.STACK, "stack depth changed")
    rows = profile["rows"]
    require(set(rows) == {case for _, case in f.CASES}, "incomplete profile set")
    categories = {a + "/" + c for a in labels(f.LEAF) for c in labels(f.PROJECT)}
    for suite, name in f.CASES:
        case, info = f.data(suite, name)
        row = rows[name]
        require(row["case"] == f.fb.manifest({name: case}, {name: info})[name], "case differs")
        require(row["period"] == f.period(suite, name), "sampling frequency differs")
        require(len(row["samples"]) == profile["rounds"], "missing sample")
        for record in row["samples"]:
            require(set(record) == {"lost", "total", "joint"} and record["lost"] == 0,
                    "incomplete record or sample loss")
            require(set(record["joint"]) <= categories, "unknown category")
            require(all(type(n) is int and n > 0 for n in record["joint"].values()), "invalid count")
            require(type(record["total"]) is int and record["total"] >= 100 and
                    record["total"] == sum(record["joint"].values()), "invalid total")


def marginal(row, level, leaves=None):
    result = Counter()
    for trial in row["samples"]:
        for label, count in trial["joint"].items():
            pair = label.split("/")
            if leaves is None or pair[0] in leaves:
                result[pair[level]] += count
    return result


def table(profile):
    lines = ["# User-mode cycle samples", "",
             f'CPU {profile["cpu"]} · {profile["rounds"]} captures per case · {profile["perf"]}',
             "", "Pooled percentages within each column. Each sample has one leaf and one",
             "nearest recognized project frame, which can be the leaf itself. The last",
             "table conditions on the leaf. Unrecognized or truncated stacks remain in the totals."]
    names = [name for _, name in f.CASES]
    for title, index, rules, leaves in (
            ("Sampled symbol", 0, f.LEAF, None),
            ("Nearest project frame", 1, f.PROJECT, None),
            ("Nearest project frame for allocation or reference counting", 1, f.PROJECT,
             {"allocation", "referenceCounting"})):
        cols = [marginal(profile["rows"][name], index, leaves) for name in names]
        totals = [sum(col.values()) for col in cols]
        lines += ["", "## " + title, "", "| Category | " + " | ".join(names) + " |",
                  "|---|" + "---:|" * len(names), "| Samples | " + " | ".join(map(str, totals)) + " |"]
        for key in labels(rules):
            if any(col[key] for col in cols):
                values = [f"{100*col[key]/total:.2f}" if total else "n/a"
                          for col, total in zip(cols, totals)]
                lines.append("| " + key + " | " + " | ".join(values) + " |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True)
    parser.add_argument("--revision", help="also check the archived sources against Git")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    profile = json.loads(args.prefix.with_suffix(".json").read_bytes(), object_pairs_hook=b.unique_keys)
    check_profile(profile, args.revision)
    target = args.prefix.with_suffix(".md")
    text = table(profile)
    if args.check:
        require(text == target.read_text(), "stale profile table")
    else:
        target.write_text(text)
    print("Verified", len(f.CASES)*profile["rounds"], "captures")


if __name__ == "__main__":
    main()
