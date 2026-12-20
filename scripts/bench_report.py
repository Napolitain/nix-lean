"""Generate or check a summary from a completed NixLean benchmark run."""
import argparse
import csv
import hashlib
import io
import json
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles


def distribution(values):
    """Median plus interpolated quartiles, including endpoints in the sample."""
    if len(values) == 1:  # smoke test
        return values * 3
    low, _, high = quantiles(values, n=4, method="inclusive")
    return [low, median(values), high]


def summary(rows, cases, trials):
    groups = defaultdict(list)
    for row in rows:
        groups[row["phase"], row["case"], row["engine"]].append(row)
    if not groups:
        raise ValueError("empty benchmark")
    fields = ["phase", "case", "engine", "trials", "runs"]
    metrics = ["wallMs", "cpuMs", "rssMiB", "parseUs", "validateUs", "compileUs",
               "evalUsPerRun", "parseMiBPerSec"]
    fields.extend(f"{metric}_{pct}" for metric in metrics for pct in ("p25", "p50", "p75"))
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    for (phase, case, engine), samples in sorted(groups.items()):
        if sorted(int(r["trial"]) for r in samples) != list(range(1, trials+1)):
            raise ValueError(f"{phase} {case} {engine} has missing or duplicate trials")
        runs, = {int(r["runs"]) for r in samples}
        record = dict(phase=phase, case=case, engine=engine, trials=trials, runs=runs)
        data = {
            "wallMs": [int(r["wallNs"])/1e6 for r in samples],
            "cpuMs": [(int(r["userUs"]) + int(r["systemUs"]))/1e3 for r in samples],
            "rssMiB": [int(r["rssBytes"])/2**20 for r in samples],
        }
        if phase in ("parse", "stages", "batch"):
            data["parseUs"] = [int(r["parseNs"])/1e3 for r in samples]
            data["validateUs"] = [int(r["validateNs"])/1e3 for r in samples]
            if engine.startswith("vm"):
                data["compileUs"] = [int(r["compileNs"])/1e3 for r in samples]
            if phase != "parse":
                data["evalUsPerRun"] = [int(r["evalNs"])/runs/1e3 for r in samples]
            else:
                size = cases[case]["bytes"]
                data["parseMiBPerSec"] = [size * 1e9 / int(r["parseNs"]) / 2**20 for r in samples]
        for metric, values in data.items():
            for pct, value in zip(("p25", "p50", "p75"), distribution(values)):
                record[f"{metric}_{pct}"] = f"{value:.3f}"
        writer.writerow(record)
    return buf.getvalue()


def regenerate(prefix):
    meta = json.loads(prefix.with_suffix(".json").read_text())
    raw = prefix.with_suffix(".csv").read_bytes()
    if hashlib.sha256(raw).hexdigest() != meta["rawSha256"]:
        raise ValueError("raw data digest mismatch")
    rows = list(csv.DictReader(io.StringIO(raw.decode("utf-8"))))
    if len(rows) != meta["samples"]:
        raise ValueError("unexpected sample count")
    return summary(rows, meta["cases"], meta["trials"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path, help="result path without the .csv suffix")
    parser.add_argument("--check", action="store_true", help="compare against stored summary")
    args = parser.parse_args()
    output = regenerate(args.prefix)
    if args.check:
        if output != args.prefix.with_suffix(".summary.csv").read_text():
            raise SystemExit("summary does not match the recorded samples")
        print(f"Checked {args.prefix}.summary.csv")
    else:
        print(output, end="")
