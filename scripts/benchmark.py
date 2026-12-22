#!/usr/bin/env python3
"""Measure a fixed workload on pinned Nix, NixLean and optional Lix and Snix."""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import signal
import subprocess
import sys
import tempfile
import time

from bench_cases import ExpectedDigest, suite
from bench_report import regenerate
from nix_oracle import (NIX_VERSION, ROOT, Process, executable, normalized,
                        snapshot, snix_observation, unique_keys)

SNIX_REV = "a05e4a25ebd76e6995d4fe43f204157c63e114f4"
VM_FLAGS = {"vm": [], "vm-no-opt": ["--no-opt"],
            "vm-no-fold": ["--no-fold"], "vm-no-prune": ["--no-prune"]}
INTERPRETER_FLAGS = {"interpreter": [], "interpreter-no-globals": ["--no-globals-cache"],
                     "interpreter-scan": ["--no-fast-intersect"]}
NIX_FLAGS = ["--extra-experimental-features", "nix-command flakes",
             "--store", "dummy://", "--offline"]
VERSIONS = {"nix": f"nix (Nix) {NIX_VERSION}", "lix": "nix (Lix, like Nix) 2.95.4",
            "snix": "snix-cli-eval 0.1.0", "nixlean": "nixlean 0.1.0"}
FIELDS = ("trial phase case engine runs wallNs userUs systemUs rssBytes parseNs "
          "validateNs compileNs evalNs fold prune globalsCache fastIntersect expressions forced "
          "readyReads applications cells imports importHits sharedOps compactFields linearFields").split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expected_hash(case):
    if isinstance(case.expected, ExpectedDigest):
        return case.expected.sha256
    return digest(normalized(case.expected).encode())


def command_line(*args):
    return subprocess.check_output(args, text=True).splitlines()[0]


def machine():
    data = dict(os=platform.system(), kernel=platform.release(), arch=platform.machine(),
                python=platform.python_version(), logicalCPUs=os.cpu_count(),
                ramBytes=os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE"))
    if sys.platform == "darwin":
        data.update(cpu=command_line("sysctl", "-n", "machdep.cpu.brand_string"),
                    macOS=command_line("sw_vers", "-productVersion"),
                    build=command_line("sw_vers", "-buildVersion"))
    else:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith(("model name", "Hardware")):
                data["cpu"] = line.split(":", 1)[-1].strip()
                break
    return data


def toolchain():
    lean = command_line("lean", "--version")
    if (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1] + "," not in lean:
        raise ValueError("run in the pinned Lean development shell")
    data = {"lean": lean, "lake": command_line("lake", "--version"),
            "cc": command_line("cc", "--version")}
    trace = ROOT / ".lake/build/ir/Main.c.o.export.trace"
    if trace.exists():
        args = shlex.split(json.loads(trace.read_text())["log"][0]["message"])
        data["lakeCCFlags"] = [a for a in args if a.startswith(("-f", "-m", "-O", "-D", "-W"))
                               and "/" not in a]
    return data


def hashes(binaries):
    return {name: digest(Path(path).read_bytes()) for name, path in binaries.items()}


def source_hash():
    sources = [ROOT / s for s in ("Main.lean", "lean-toolchain", "lakefile.toml", "flake.lock")]
    sources += sorted((ROOT / "NixLean").rglob("*.lean"))
    return digest(b"".join(str(p.relative_to(ROOT)).encode() + b"\0" + p.read_bytes() + b"\0"
                           for p in sources))


def source_commit():
    if not (ROOT / ".git").exists():
        return None
    files = ("NixLean", "Main.lean", "lean-toolchain", "lakefile.toml", "flake.lock")
    if subprocess.check_output(["git", "-C", ROOT, "status", "--porcelain", "--", *files]):
        return None
    return command_line("git", "-C", ROOT, "rev-parse", "HEAD")


def script_hashes():
    return hashes({s: ROOT / "scripts" / s for s in
                   ("benchmark.py", "bench_cases.py", "bench_report.py", "nix_oracle.py")})


def environment(tmp):
    # No user config, persistent evaluator cache, daemon, fetches or builds.
    return dict(PATH="/usr/bin:/bin", HOME=str(tmp), TMPDIR=str(tmp), NIX_PATH="",
                NIX_CONF_DIR=str(tmp), NIX_STATE_DIR=str(tmp), NIX_USER_CONF_FILES="/dev/null",
                LC_ALL="C", TZ="UTC", NO_COLOR="1", USER="nixlean", LOGNAME="nixlean")


def check_lib(nix, root, env):
    lock = json.loads((ROOT / "flake.lock").read_text())["nodes"]["nixpkgs"]["locked"]
    if root.parent != Path("/nix/store") or not (root / "lib/default.nix").is_file():
        raise ValueError("expected the pinned nixpkgs source in /nix/store")
    cmd = [nix, *NIX_FLAGS, "hash", "path", "--type", "sha256", "--sri", str(root)]
    actual = subprocess.check_output(cmd, env=env, text=True, timeout=180).strip()
    if actual != lock["narHash"]:
        raise ValueError("nixpkgs NAR differs from flake.lock")
    return {"rev": lock["rev"], "narHash": actual}


def check_snix(src):
    rev = command_line("git", "-C", src, "rev-parse", "HEAD")
    if rev != SNIX_REV or subprocess.check_output(["git", "-C", src, "status", "--porcelain"]):
        raise ValueError(f"expected a clean Snix checkout at {SNIX_REV}")
    return rev


def on_timeout(*_):
    raise TimeoutError("benchmark subprocess timed out")


def measure(cmd, cwd, env, timeout):
    # Prepare unlinked files before the clock. Pipes can deadlock on long outputs.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=out, stderr=err, start_new_session=True) as proc:
            signal.setitimer(signal.ITIMER_REAL, timeout)
            try:
                # A Popen.wait/poll call would consume this child's rusage.
                _, status, usage = os.wait4(proc.pid, 0)
                end = time.perf_counter_ns()
                proc.returncode = os.waitstatus_to_exitcode(status)
            except BaseException:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                raise
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            out.seek(0)
            err.seek(0)
            result = Process(proc.returncode, out.read().decode(), err.read().decode())
    timings = {"wallNs": end - start, "userUs": round(usage.ru_utime * 1e6),
               "systemUs": round(usage.ru_stime * 1e6),
               "rssBytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)}
    if result.exit:
        raise RuntimeError(f"{Path(cmd[0]).name} exited {result.exit}: {result.err[:1000]}")
    return result, timings


def program(engine):
    return "nixlean" if engine in INTERPRETER_FLAGS or engine in VM_FLAGS else engine


def command(engine, binary, case, phase, runs):
    if phase == "launch":
        return [binary, "--version"]
    if engine in ("nix", "lix"):
        cmd = [binary, *NIX_FLAGS, "eval", "--no-eval-cache", "--json"]
        if case.lib or case.seed is not None:
            cmd += ["--impure"]
    elif engine == "snix":
        cmd = [binary, "--no-warnings", "--raw"]
    elif phase == "parse":
        cmd = [binary, "parse", "--stats", "--quiet"]
    else:
        cmd = [binary, "eval", "--json", "--engine", engine.split("-")[0], *VM_FLAGS.get(engine, INTERPRETER_FLAGS.get(engine, []))]
        if case.lib or case.seed is not None:
            cmd += ["--impure"]
        if phase in ("stages", "batch"):
            cmd += ["--stats", "--repeat", str(runs)]
    return cmd + ["--expr", case.expr]


def check(result, phase, engine, case, runs):
    if phase == "launch":
        if not result.out or result.out.splitlines()[0] != VERSIONS[engine]:
            raise ValueError(f"expected {VERSIONS[engine]}")
        return {}
    if phase == "parse":
        if result.out:
            raise ValueError("unexpected output from quiet parser")
    else:
        if case.encoded and engine == "snix":
            observed = snix_observation(result)
        else:
            value = json.loads(result.out, object_pairs_hook=unique_keys)
            if case.encoded:
                if not isinstance(value, str):
                    raise ValueError("expected a quoted JSON string")
                value = json.loads(value, object_pairs_hook=unique_keys)
            observed = {"exit": result.exit, "value": value}
        if isinstance(case.expected, ExpectedDigest):
            matches = (observed.get("exit") == 0 and "value" in observed
                       and digest(normalized(observed["value"]).encode()) == expected_hash(case))
        else:
            matches = normalized(observed) == normalized({"exit": 0, "value": case.expected})
        if not matches:
            raise ValueError(f"{engine} {case.name} returned a different result: {str(observed)[:300]}")
    if phase not in ("stages", "batch", "parse"):
        return {}
    stats = json.loads(result.err, object_pairs_hook=unique_keys)
    if (stats.pop("engine") != engine.split("-")[0] or type(stats["runs"]) is not int
            or stats.pop("runs") != runs):
        raise ValueError(f"{engine} reported the wrong engine or iteration count")
    for field in ("parseNs", "validateNs", "compileNs", "evalNs"):
        if type(stats[field]) is not int or stats[field] < 0:
            raise ValueError(f"invalid {field}")
    if phase == "parse":
        del stats["compileNs"], stats["evalNs"]
    elif engine in VM_FLAGS:
        if (stats["fold"] is not (engine in ("vm", "vm-no-prune")) or
                stats["prune"] is not (engine in ("vm", "vm-no-fold"))):
            raise ValueError("unexpected VM optimization flags")
    else:
        if (stats["globalsCache"] is not (engine != "interpreter-no-globals")
                or stats["fastIntersect"] is not (engine != "interpreter-scan")):
            raise ValueError("unexpected interpreter optimization flags")
        # Older binaries report neither switch. The historical CSV compares
        # only defaults for unary calls and has no columns for these flags.
        # The default changed from direct to staged imports. Both report a Boolean.
        if type(stats.pop("stagedSymbols", False)) is not bool:
            raise ValueError("unexpected import parser variant")
        if "compactCalls" in stats or "batchCalls" in stats:
            if stats.pop("compactCalls", None) is not True or stats.pop("batchCalls", None) is not True:
                raise ValueError("unexpected interpreter call optimization flags")
        # Historical runs predate directFrames and have no CSV column for it.
        if stats.pop("directFrames", True) is not True:
            raise ValueError("unexpected interpreter frame optimization flag")
        for field in ("sparseSites", "seedZip", "alterZip"):
            if stats.pop(field, True) is not True:
                raise ValueError("unexpected attribute update optimization flags")
        for field in ("cells", "applications", "forced", "expressions", "imports", "importHits",
                      "readyReads"):
            if type(stats[field]) is not int or stats[field] < 0:
                raise ValueError(f"invalid {field}")
    return stats


def batch_size(engine, case):
    # Fully folded arithmetic and literals need longer loops for a useful signal.
    if engine in VM_FLAGS and (case.name == "literal" or
                               (case.name == "dead-arms" and engine == "vm") or
                               (case.name == "arithmetic" and engine in ("vm", "vm-no-prune"))):
        return 20000
    return case.repeat


def plan(binaries, cases):
    for name in binaries:
        yield "launch", name, [None]
    for case in cases:
        if case.name == "after-edit":
            continue
        group = [c for c in cases if c.seed is not None] if case.seed is not None else [case]
        for name in binaries:
            if name != "nixlean":
                yield "process", name, group
        for engine in ["interpreter"] + (list(VM_FLAGS) if case.vm else []):
            for phase in ("process", "stages", "batch"):
                yield phase, engine, group
        if case.name == "parse-list":
            yield "parse", "interpreter", group
        if case.name in ("literal", "recursion"):
            yield "batch", "interpreter-no-globals", group
        if case.name.startswith("hello-") or case.name == "sparse-intersection":
            yield "batch", "interpreter-scan", group


def inputs(args):
    chosen = set(args.case or ())
    if args.smoke and not chosen:
        chosen = {"literal", "dead-arms", "recursion", "parse-list"}
    if chosen.intersection({"before-edit", "after-edit"}):
        chosen.update({"before-edit", "after-edit"})
    cases = [c for c in suite() if (not chosen or c.name in chosen) and (not c.lib or args.nixpkgs)]
    missing = chosen - {c.name for c in cases}
    if missing:
        raise ValueError(f"unknown or unavailable cases {sorted(missing)}, lib needs --nixpkgs")
    return cases


def run(args, binaries, tmp):
    env = environment(tmp)
    cases = inputs(args)
    jobs = list(plan(binaries, cases))
    hashes_before = hashes(binaries)
    sources = source_hash()
    meta = {
        "timestampUTC": datetime.now(timezone.utc).isoformat(),
        "loadAverageStart": os.getloadavg(),
        "machine": machine(), "toolchain": toolchain(), "trials": args.trials,
        "smoke": args.smoke, "shuffleSeed": args.shuffle, "timeoutSeconds": args.timeout,
        "versions": {e: VERSIONS[e] for e in binaries}, "binarySha256": hashes_before,
        "storeBinaries": {e: p for e, p in binaries.items() if str(p).startswith("/nix/store/")},
        "sourceSha256": sources, "sourceCommit": source_commit(),
        "scripts": script_hashes(),
        "cases": {c.name: dict(bytes=len(c.expr.encode()), sha256=digest(c.expr.encode()),
                               expectedSha256=expected_hash(c), vm=c.vm,
                               seed=c.seed, lib=c.lib, encoded=c.encoded) for c in cases},
        "cache": "fresh processes, one preflight, no cache flush or CPU isolation, "
                 "no Nix/Lix eval cache, NixLean batch reuses parse and VM program",
        "nixShowStats": {},
    }
    if args.snix:
        meta["snixSource"] = check_snix(args.snix_source)
    if any(c.lib for c in cases):
        meta["nixpkgs"] = check_lib(binaries["nix"], args.nixpkgs, env)
    rows = []
    rng = random.Random(args.shuffle)
    for trial in range(args.trials+1):
        if trial:
            rng.shuffle(jobs)
        for phase, engine, group in jobs:
            # One untimed validation pass, also collecting Nix/Lix counters.
            if not trial and phase not in ("launch", "process"):
                continue
            for case in group:
                name = case.name if case else "version"
                runs = 1
                if phase == "batch":
                    runs = 2 if args.smoke else batch_size(engine, case)
                cmd = command(engine, binaries[program(engine)], case, phase, runs)
                cwd = args.nixpkgs if case and case.lib else tmp
                if case and case.seed is not None:
                    (tmp / "seed.nix").write_text(f"{case.seed}\n")
                counters = not trial and phase == "process" and engine in ("nix", "lix")
                try:
                    child_env = dict(env, NIX_SHOW_STATS="1") if counters else env
                    result, timing = measure(cmd, cwd, child_env, args.timeout)
                    stats = check(result, phase, engine, case, runs)
                    if counters:
                        info = json.loads(result.err, object_pairs_hook=unique_keys)
                        meta["nixShowStats"].setdefault(engine, {})[name] = {
                            k: info[k] for k in ("nrThunks", "nrFunctionCalls", "nrPrimOpCalls",
                                                "envs", "sets", "values", "list", "gc") if k in info
                        }
                except Exception as error:
                    raise RuntimeError(f"trial {trial} {engine} {name} {phase}: {error}") from error
                if trial:
                    rows.append(dict(trial=trial, phase=phase, case=name, engine=engine,
                                     runs=runs, **timing, **stats))
        print(f"{'preflight' if not trial else f'trial {trial}/{args.trials}'} OK", flush=True)
    if hashes(binaries) != hashes_before or sources != source_hash() or script_hashes() != meta["scripts"]:
        raise RuntimeError("benchmark binary, scripts or evaluator sources changed during run")
    meta["loadAverageEnd"] = os.getloadavg()
    return rows, meta


def save(prefix, rows, meta):
    prefix.parent.mkdir(parents=True, exist_ok=True)
    raw = prefix.with_suffix(".csv")
    with raw.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    meta.update(rawSha256=digest(raw.read_bytes()), samples=len(rows))
    prefix.with_suffix(".json").write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n")
    prefix.with_suffix(".summary.csv").write_text(regenerate(prefix))
    print(f"Verified {len(rows)} samples. Wrote {prefix}.{{csv,json,summary.csv}}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=9)
    parser.add_argument("--shuffle", type=int, default=7321)
    parser.add_argument("--timeout", type=int, default=30, help="seconds per process")
    parser.add_argument("--smoke", action="store_true", help="short functional check with one trial")
    parser.add_argument("--case", action="append", help="case name (repeatable)")
    parser.add_argument("--output", type=Path, default=ROOT / ".work/benchmarks/latest",
                        help="results prefix without extension")
    parser.add_argument("--binary", default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--lix", default=os.environ.get("LIX"))
    parser.add_argument("--snix", help="path to pinned snix-eval")
    parser.add_argument("--snix-source", type=Path, default=ROOT / ".work/snix")
    parser.add_argument("--nixpkgs", type=Path, default=os.environ.get("NIXLEAN_NIXPKGS"))
    args = parser.parse_args()
    if args.smoke:
        args.trials = 1
    if args.trials < 1 or args.timeout < 1:
        parser.error("trial count and timeout must be positive")
    if args.output.suffix or args.output.is_dir():
        parser.error("--output requires a filename prefix without an extension")
    if args.nixpkgs:
        args.nixpkgs = args.nixpkgs.resolve()
    if sys.platform not in ("darwin", "linux"):
        parser.error("wait4 accounting supported on Darwin or Linux")
    signal.signal(signal.SIGALRM, on_timeout)
    binaries = {"nix": executable(args.nix)}
    if args.lix:
        binaries["lix"] = executable(args.lix)
    if args.snix:
        binaries["snix"] = executable(args.snix)
    with snapshot(executable(args.binary)) as lean, tempfile.TemporaryDirectory() as tmp:
        binaries["nixlean"] = str(lean)
        rows, meta = run(args, binaries, Path(tmp).resolve())
    save(args.output, rows, meta)


if __name__ == "__main__":
    main()
