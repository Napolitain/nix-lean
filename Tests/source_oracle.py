"""Interpreter sandbox for fixture cases requiring source metadata only."""
from pathlib import Path
import sys

from nix_oracle import sandbox


def source_sandbox(binary, cwd):
    """Keep the original sandbox and grant the two host metadata queries."""
    command = sandbox(str(binary), cwd, "interpreter")
    if sys.platform == "darwin":
        command[command.index("-p") + 1] += """
(allow process-fork)
(allow process-exec file-read* file-map-executable
       (literal "/usr/bin/stat") (literal "/usr/bin/readlink"))
"""
    else:
        # Match NixLean.CLI.Files.metadataBytes in search order. Bind just
        # the two resolved binaries, never the entire host binary directory.
        for name in ("stat", "readlink"):
            for directory in ("/run/current-system/sw/bin", "/usr/bin", "/bin"):
                tool = Path(directory) / name
                if tool.is_file():
                    i = command.index("--chdir")
                    command[i:i] = ["--ro-bind", str(tool.resolve()), str(tool)]
                    break
    return command
