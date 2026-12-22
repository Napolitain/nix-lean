"""Constrained process runner and observable Nix outcomes for differential tests."""
from contextlib import contextmanager
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "Tests" / "fixtures"
NIX_VERSION = "2.35.6"
MAX_OUTPUT = 1024 * 1024
MEMORY = 1024 * 1024 * 1024

# The host supplies the loader rules. Lix forks during startup on macOS.
DARWIN_PROFILE = """
(version 1)
(deny default)
(import "system.sb")
(allow file-read* file-map-executable (subpath "/nix/store") (literal (param "EXE")))
(allow file-read* (subpath (param "INPUT")) (subpath (param "FIXTURES")))
(allow file-read-metadata (path-ancestors (param "INPUT")) (path-ancestors (param "EXE")))
(allow process-exec (literal (param "EXE")))
(allow sysctl-read)
(deny network*)
"""


def executable(name):
    path = shutil.which(os.fspath(name))
    if not path:
        raise ValueError(f"executable not found: {name}")
    return str(Path(path).resolve())


@contextmanager
def snapshot(binary):
    """Keep the same native executable throughout a run, even as Lake relinks."""
    with tempfile.TemporaryDirectory(prefix="nixlean-") as directory:
        path = Path(directory) / "nixlean"
        for attempt in range(11):
            try:
                shutil.copy2(binary, path)
                break
            except FileNotFoundError:
                # A concurrent Lake build briefly removes the old executable.
                if attempt == 10 or not Path(str(binary) + ".rsp").exists():
                    raise
                time.sleep(0.25)
        yield path.resolve()


def sandbox(binary, cwd, engine):
    """No unconfined fallback. The generated grammar never emits IO builtins."""
    if sys.platform == "darwin":
        profile = DARWIN_PROFILE + ("(allow process-fork)" if engine == "lix" else "")
        return [executable("sandbox-exec"), "-D", f"EXE={binary}", "-D", f"INPUT={cwd}",
                "-D", f"FIXTURES={FIXTURES}", "-p", profile, binary]
    if sys.platform.startswith("linux"):
        # --unshare-all includes network, IPC, PID and user namespaces.
        command = [executable("bwrap"), "--unshare-all", "--die-with-parent",
                   "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
        for directory in ("/nix/store", "/usr/lib", "/lib", "/lib64", "/usr/lib64"):
            if Path(directory).is_dir():
                command += ["--ro-bind", directory, directory]
        for path in dict.fromkeys((str(cwd), str(FIXTURES), binary)):
            if not path.startswith("/nix/store/"):
                command += ["--ro-bind", path, path]
        return command + ["--chdir", str(cwd), "--", binary]
    raise ValueError("the differential suite requires macOS sandbox-exec or Linux bubblewrap")


def lean_process(command):
    """Recognize the direct or bubblewrapped native snapshot, never an expression argument."""
    i = 0
    if Path(command[0]).name == "bwrap":
        if "--" not in command:
            return False
        i = command.index("--") + 1
    return i < len(command) and Path(command[i]).name == "nixlean"


def runtime_env():
    # A Linux Lean 4.35 executable reserves a 1 GiB thread stack before main.
    # Limit the *second* stack and arena reservation within the same 2 GiB AS cap.
    if sys.platform.startswith("linux"):
        return {"LEAN_STACK_SIZE_KB": "65536", "MIMALLOC_ARENA_RESERVE": "32768"}
    return {}


def limits(timeout, *, lean=False, output=MAX_OUTPUT):
    """Only invoked by subprocess from this single-threaded test runner."""
    def bound(kind, limit):
        _, hard = resource.getrlimit(kind)
        n = limit if hard == resource.RLIM_INFINITY else min(limit, hard)
        resource.setrlimit(kind, (n, n))

    bound(resource.RLIMIT_CORE, 0)
    bound(resource.RLIMIT_CPU, math.ceil(timeout) + 1)
    bound(resource.RLIMIT_FSIZE, output)
    bound(resource.RLIMIT_NOFILE, 256)
    if sys.platform.startswith("linux"):
        # Linux charges anonymous pthread stacks to DATA. The extra GiB is
        # already reserved before the evaluator starts. Keep the AS cap fixed.
        bound(resource.RLIMIT_DATA, 2 * MEMORY if lean else MEMORY)
        bound(resource.RLIMIT_AS, 2 * MEMORY)


def darwin_resident(pid):
    """Sample a child directly using the macOS sys/proc_info.h task ABI."""
    import ctypes

    # struct proc_taskinfo starts with six uint64_t counters (virtual size,
    # then resident bytes) followed by twelve int32_t fields. Check bytes read.
    task = (ctypes.c_uint64 * 12)()
    pidinfo = ctypes.CDLL(None, use_errno=True).proc_pidinfo
    pidinfo.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_int)
    pidinfo.restype = ctypes.c_int
    proc_pidtaskinfo = 4
    if pidinfo(pid, proc_pidtaskinfo, 0, task, ctypes.sizeof(task)) != ctypes.sizeof(task):
        code = ctypes.get_errno()
        raise OSError(code, "could not sample child memory")
    return task[1]


def wait(proc, timeout):
    deadline = time.monotonic() + timeout
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            failure = "timeout"
            break
        try:
            return proc.wait(min(remaining, 0.1)), ""
        except subprocess.TimeoutExpired:
            # Darwin rejects RLIMIT_AS and RLIMIT_DATA. Sample RSS instead.
            if sys.platform == "darwin" and remaining > 0.1:
                try:
                    rss = darwin_resident(proc.pid)
                except (OSError, AttributeError):
                    # A process can disappear from the task table a little
                    # before waitpid can reap it. Keep the original deadline.
                    grace = max(0, min(0.05, deadline - time.monotonic()))
                    try:
                        return proc.wait(grace), ""
                    except subprocess.TimeoutExpired:
                        failure = "timeout" if time.monotonic() >= deadline else "memory-monitor"
                        break
                if rss > MEMORY:
                    failure = "memory-limit"
                    break
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    except PermissionError:
        # Darwin reports EPERM once every process in the group has exited,
        # even before the child is reaped. A child that ended by itself while
        # the sampler was failing keeps its own result. Never wait unbounded:
        # EPERM could also mean that a live process refused the signal.
        if sys.platform != "darwin":
            raise
        code = proc.wait(max(0, deadline - time.monotonic()) + 1)
        return code, "" if failure == "memory-monitor" else failure
    return proc.wait(), failure


@dataclass
class Process:
    exit: int
    out: str
    err: str
    failure: str = ""


def run(command, cwd, timeout):
    env = {
        "HOME": str(FIXTURES), "TMPDIR": str(FIXTURES), "USER": "nixlean", "LOGNAME": "nixlean",
        "NIX_STATE_DIR": str(FIXTURES), "NIX_CONF_DIR": str(FIXTURES),
        "NIX_USER_CONF_FILES": "/dev/null", "NIX_PATH": "",
        "PATH": "/usr/bin:/bin", "LC_ALL": "C", "TZ": "UTC", "NO_COLOR": "1",
    }
    env.update(runtime_env())
    lean = lean_process(command)
    # Parent-owned, unlinked files also bound the amount of output we buffer.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        with subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=out, stderr=err, start_new_session=True,
                              preexec_fn=lambda: limits(timeout, lean=lean)) as proc:
            code, failure = wait(proc, timeout)
            if not failure:
                if max(out.tell(), err.tell()) >= MAX_OUTPUT or code == -signal.SIGXFSZ:
                    failure = "output-limit"
                elif code < 0:
                    failure = "signal"
            out.seek(0)
            err.seek(0)
            stdout = out.read(MAX_OUTPUT)
            try:
                text = stdout.decode("utf-8")
            except UnicodeDecodeError:
                failure = failure or "invalid-utf8"
                text = stdout.decode("utf-8", "replace")
            return Process(code, text, err.read(MAX_OUTPUT).decode("utf-8", "replace"), failure)


ANSI = re.compile(r"\x1b\[[0-9;]*m")
CATEGORIES = [
    ("regex", r"^invalid regular expression"),
    ("context", r"^context key .* is not a store path$|"
                r"^tried to add (?:all-outputs|derivation output) context of .*|"
                r"^context of string (?s:.*) must have exactly one element|"
                r"^path .* is not a derivation$|"
                r"^`adddrvoutputdependencies` can only act on derivations"),
    ("type", r"^the string (?s:.*) is not allowed to refer to a store path|"
             r"^a string that refers to a store path cannot be appended to a path"),
    ("unsupported", r"shadowing symbol .* used in internal expressions is not allowed|"
                    r"^__overrides attributes are deprecated .*rec-set-overrides"),
    ("serialization", r"cannot convert .* to json|json\.exception|cannot seriali[sz]e|"
                      r"unsigned json number .* outside of nix integer range|"
                      r"cannot be represented as nix string because it contains null bytes"),
    ("duplicate", r"already defined|duplicate formal|duplicate attribute"),
    ("syntax", r"syntax error|invalid integer|invalid float|unexpected (?:end|character)|"
               r"dynamic attributes not allowed in (?:inherit|let)|path has a trailing slash"),
    ("undefined", r"undefined variable"),
    ("missing", r"attribute .* missing|attribute .* not found"),
    ("recursion", r"infinite recursion"),
    ("overflow", r"integer overflow|nixfloat argument .* is not in the range of nixint|"
                 r"nixint argument .* (?:was rounded to|caused undefined behavior)"),
    ("division", r"division by zero"),
    ("assertion", r"assertion .*failed"),
    ("abort", r"evaluation aborted"),
    ("argument", r"called (?:without required|with unexpected) argument|have different lengths"),
    ("index", r"called on an empty list|called with index|index .* out of bounds|"
              r"negative start position|cannot create list of size"),
    ("search", r"^file .* was not found in the nix search path|"
               r"^cannot look up .* in pure evaluation mode"),
    ("io", r"does not exist|no such file or directory|cannot read file|"
           r"doesn't represent an absolute path|not a directory|can not be resolved in pure mode"),
    ("type", r"requires a function|expected |cannot (?:add|coerce|compare|concatenate|subtract|multiply|divide)|"
             r"not a function|cannot update|not comparable|cannot convert"),
]


def nix_messages(stderr):
    """Read pinned Nix's diagnostic stream without matching source excerpts."""
    traces = []
    error = "other"
    for line in stderr.splitlines():
        if not line.startswith("@nix "):
            continue
        entry = json.loads(line[5:])
        message = ANSI.sub("", entry.get("msg", ""))
        if message.startswith("trace: "):
            traces.append(message[len("trace: "):])
        elif "raw_msg" in entry and entry.get("level") == 0:
            text = ANSI.sub("", entry["raw_msg"]).lower()
            # Explicit throws are unlocated. Check the innermost structured
            # trace frame for failure in the argument too. Ignore user
            # message contents and outer frames for this decision.
            frames = entry.get("trace", [])
            frame = ANSI.sub("", frames[0]["raw_msg"]) if frames else ""
            if "stack overflow" in text and "throw" not in frame:
                error = "resource"
            elif entry.get("line") is None and frame in (
                    "while calling the 'throw' builtin", "caused by explicit throw"):
                error = "throw"
            elif (re.search(r"is not equal to|differs from attribute set|compare as unequal|"
                            r"attribute name .* is contained in .* but not in", text)
                  and any(f["raw_msg"].startswith("while evaluating the condition of the assertion")
                          for f in frames)):
                error = "assertion"
            else:
                error = next((name for name, regex in CATEGORIES if re.search(regex, text)), "other")
    return traces, error


def nixlean_messages(stderr):
    traces = re.findall(r"^trace: (.*)$", stderr, re.MULTILINE)
    found = re.findall(r"^(?!trace: ).*?:\d+:\d+: error\[([a-z-]+)\]:", stderr, re.MULTILINE)
    return traces, found[0] if found else "other"


def unique_keys(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON key")
    return result


def normalized(outcome):
    # Python equates True with 1 and 1 with 1.0, unlike typed observations.
    return json.dumps(outcome, sort_keys=True, ensure_ascii=False, allow_nan=False)


def observe(proc, upstream):
    observation = {"exit": proc.exit}
    if proc.failure:
        return dict(observation, failure=proc.failure)
    try:
        traces, error = (nix_messages if upstream else nixlean_messages)(proc.err)
        if traces:
            observation["trace"] = traces
        if proc.exit == 0:
            observation["value"] = json.loads(proc.out, object_pairs_hook=unique_keys)
            normalized(observation)  # Reject non-finite numbers.
        elif proc.exit in (1, 2, 3) and error != "other":
            observation["error"] = error
        else:
            observation["failure"] = "unclassified"
    except (ValueError, RecursionError):
        return {"exit": proc.exit, "failure": "invalid-json"}
    return observation


def snix_observation(proc):
    """The Snix --raw printer still applies Nix string quoting to toJSON."""
    if proc.failure or proc.exit not in (0, 1):
        return {"exit": proc.exit, "failure": proc.failure or "unexpected-exit"}
    if proc.exit:
        # Only successful reference values are submitted to Snix.
        return {"exit": proc.exit, "error": "snix-evaluation"}
    try:
        # Display's sole additional escape over JSON for these inputs is
        # a backslash before a dollar followed by a left brace.
        inner = json.loads(proc.out.replace(r"\${", "${"))
        if not isinstance(inner, str):
            raise ValueError("Snix did not print a quoted string")
    except (ValueError, RecursionError):
        return {"exit": proc.exit, "failure": "invalid-snix-output"}
    return observe(Process(proc.exit, inner, proc.err), False)


class Engine:
    def __init__(self, name, path, timeout):
        self.name = name
        self.binary = executable(path)
        self.timeout = timeout
        self.upstream = name in ("nix", "lix", "snix")
        self.version = ""
        if self.upstream:
            proc = run(sandbox(self.binary, FIXTURES, name) + ["--version"], FIXTURES, timeout)
            if proc.exit or not proc.out.strip():
                raise RuntimeError(f"{name} sandbox failed to start (exit {proc.exit}): {proc.err}")
            self.version = proc.out.splitlines()[0]
            if name == "nix" and self.version != f"nix (Nix) {NIX_VERSION}":
                raise ValueError(f"expected upstream Nix {NIX_VERSION}, got {self.version}")
            if name == "snix" and "snix" not in self.version.lower():
                raise ValueError(f"expected snix-eval, got {self.version}")
            if name == "lix" and "Lix" not in self.version:
                raise ValueError(f"expected Lix, got {self.version}")

    def eval(self, expr, cwd=FIXTURES, impure=False, *, from_file=False, read_only=False):
        command = sandbox(self.binary, cwd, self.name)
        if self.name == "snix":
            if from_file or read_only:
                raise ValueError("the Snix adapter only handles pure expressions")
            command += ["--no-warnings", "--raw", "--expr", f"builtins.toJSON (\n{expr}\n)"]
            proc = run(command, cwd, self.timeout)
            return snix_observation(proc), proc
        if self.upstream:
            command += ["--extra-experimental-features", "nix-command flakes",
                        "--store", "dummy://", "--offline", "--show-trace", "--log-format", "internal-json",
                        "eval", "--no-eval-cache", "--json"]
            if impure:
                command += ["--impure"]
        else:
            command += ["eval", "--json", "--engine", self.name.split("-")[0]]
            if impure:
                command.append("--impure")
            if self.name in ("vm-no-opt", "vm-no-fold", "vm-no-prune"):
                command += ["--" + self.name[3:]]
            if from_file:
                command += ["--root", str(cwd)]
        if read_only:
            command.append("--read-only")
        proc = run(command + ["--file" if from_file else "--expr", expr], cwd, self.timeout)
        return observe(proc, self.upstream), proc
