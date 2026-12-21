"""Check projected imports against real Nix copies in disposable, offline local stores."""
import argparse
from pathlib import Path
import tempfile
from urllib.parse import quote

from Graph import (Engine, OPTIONS, ROOT, execute, executable, isolated_local, require, run,
                   snapshot, source_sandbox, temporary_root)
from nix_oracle import normalized


def oracle(nix, cwd, expr):
    with temporary_root() as root:
        cmd = isolated_local(nix, cwd, root)
        cmd += ["--extra-experimental-features", "nix-command flakes", "--offline",
                "--store", "local?root=" + quote(str(root))]
        for key, setting in OPTIONS:
            cmd += ["--option", key, setting]
        cmd += ["eval", "--impure", "--no-eval-cache", "--json", "--expr", expr]
        value = execute(cmd, cwd, "isolated source copy", root)
        require(any((root / "nix/store").glob("*-project")), "oracle did not register a source")
        return value


def fixture(cwd):
    project = cwd / "project"
    nested = project / "nested"
    nested.mkdir(parents=True)
    (project / "default.nix").write_text(
        '{ answer = (import ./nested/answer.nix) 40; here = toString ./.; '
        'value = builtins.readFile ./text; f = x: x; }\n')
    (nested / "answer.nix").write_text("x: x + (import ../two.nix)\n")
    (project / "two.nix").write_text("2\n")
    (project / "text").write_text("héllo\n", encoding="utf-8")
    (project / "empty").mkdir()
    (project / "dangling").symlink_to("missing")
    (project / "link").symlink_to("text")
    (project / "indirect").symlink_to("nested")
    (project / "alias").mkdir()
    (project / "alias/default.nix").symlink_to("../two.nix")
    (cwd / "sibling").write_text("neighbor\n")


def expressions():
    yield "archive", "[ p (builtins.getContext p) ]"
    yield "import", "{ inherit (m) here answer value; }"
    yield "position", 'builtins.unsafeGetAttrPos "answer" m'
    yield "relative", '(import (p + "/nested/answer.nix")) 40'
    yield "cache", 'let b = import (p + "/default.nix"); in [ (m == b) (m.f 42) ]'
    yield "wrapped", '(import { __toString = _: p; }).here'
    yield "unwrapped", '(import (builtins.unsafeDiscardStringContext p)).answer'
    yield "directory", "builtins.readDir p"
    yield "metadata", ('map (n: [ (builtins.pathExists (p + n)) (builtins.readFileType (p + n)) ]) '
                       '[ "/nested" "/text" "/link" "/dangling" ]')
    yield "missing", 'map (n: builtins.pathExists (p + n)) [ "/missing" "/missing/sub" "/text/" "/empty/" ]'
    yield "normalize", 'builtins.readFile (p + "/nested/../text")'
    yield "hash", 'builtins.hashFile "sha256" (p + "/text")'
    yield "file", '[ (import (p + "/two.nix")) (builtins.readFile (p + "/text")) ]'
    yield "lazy", 'builtins.seq p (if true then 42 else import (p + "/missing.nix"))'


def refusals():
    yield "no profile", 'import p', [], 2, "unsupported"
    yield "link", 'builtins.readFile (p + "/link")', ["--source-view"], 2, "unsupported"
    yield "indirect", 'import (p + "/indirect/answer.nix")', ["--source-view"], 2, "unsupported"
    yield "implicit link", 'import (p + "/alias")', ["--source-view"], 2, "unsupported"
    yield "escape", 'builtins.readFile (p + "/../sibling")', ["--source-view"], 2, "unsupported"
    yield "near prefix", 'builtins.pathExists (p + "-extra")', ["--source-view"], 2, "unsupported"
    yield "wrong dependency", ('builtins.readFile (builtins.appendContext (p + "/text") '
                               '(builtins.getContext "$' + '{./sibling}"))'), ["--source-view"], 2, "unsupported"
    yield "budget", 'import p', ["--source-view", "--max-nar-bytes", "128"], 3, "resource"
    yield "plain missing", 'import (p + "/no.nix")', ["--source-view"], 1, "io"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 10)
    with snapshot(args.binary) as path, tempfile.TemporaryDirectory() as tmp:
        cwd = Path(tmp).resolve()
        fixture(cwd)
        binary = executable(path)
        cmd = source_sandbox(binary, cwd) + ["eval", "--impure", "--json", "--read-only"]
        start = 'let p = "$' + '{./project}"; m = import p; in '
        count = rejected = 0
        for label, body in expressions():
            expr = start + body
            reference = oracle(nix.binary, cwd, expr)
            actual = execute(cmd + ["--source-view", "--expr", expr], cwd, label)
            require(normalized(reference) == normalized(actual),
                    f"{label} mismatch: {reference!r} vs {actual!r}")
            count += 1
        for label, body, args, code, category in refusals():
            proc = run(cmd + args + ["--expr", start + body], cwd, 10)
            require(not proc.failure and not proc.out and proc.exit == code and
                    f"error[{category}]" in proc.err, f"bad diagnostic {label}: {proc.err}")
            rejected += 1
        print(f"{count} projected source observations and {rejected} boundary checks passed")


if __name__ == "__main__":
    main()
