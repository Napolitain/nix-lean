# CLI profiles and the standard nixpkgs entry

The native executable identifies itself as `nixlean 0.1.0`.
`nixlean --version` reports that release independently of any expression.
The compatibility tests target upstream Nix 2.35.6.

## Choosing an interpreter profile

| Option | Effect | Boundaries |
| --- | --- | --- |
| Default | The interpreter reserves the builtins and their global aliases. Unsupported entries can remain lazy. | Forcing `builtins.nixVersion`, `builtins.langVersion`, `builtins.derivationStrict` or `builtins.toFile` gives exit 2 with an unsupported diagnostic. |
| `--nixpkgs-compat` | Sets `builtins.nixVersion` and `__nixVersion` to `2.18-compat-nixlean-0.1.0`. Sets `builtins.langVersion` and `__langVersion` to 6. | This label passes the [pinned version check](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/default.nix). The dialect number matches Nix 2.35.6. Neither value establishes conformance. |
| `--read-only` | Enables [read-only derivation planning](DESCRIPTION.md), text objects, supported source operations and string contexts. | Objects remain unregistered. There is no daemon, download, build, substitution or activation step. The version gate stays closed. |
| `--impure` | Exposes host system, clock and process environment. | Independent of the other options. The tests supply a controlled environment and check only the presence of the system and clock. |
| `--source-view` | Projects complete unfiltered local sources after the current evaluation encoded them. | Requires read-only evaluation. No store lookup or following projected symlinks. See [source views](SOURCE-PATHS.md#projected-local-sources). |

These switches apply to the interpreter. `describe` and `graph` already enable
read-only evaluation. Only `--nixpkgs-compat` enables `langVersion`.
Without `--impure`, references to undeclared globals such as
`__currentSystem` fail static validation, even in an unused branch.
`builtins.getEnv` returns the empty string in that profile. Explicit local
reads under the configured root remain available. This read policy differs
from upstream Nix's pure evaluation mode.

The version label can change behavior in any expression that branches on
the reported version. Use it only when that tradeoff is intentional.

## Reproducing the checks

Run these commands from the repository root in the pinned development shell.

```sh
nix develop
lake build nixlean
python3 Tests/Profiles.py --smoke
python3 Tests/Profiles.py --nixpkgs "$NIXLEAN_NIXPKGS" --report .work/profiles.json
```

[The suite](../Tests/Profiles.py) accepts `--binary` and `--nix` overrides.
The package smoke check uses fixed expressions and temporary fixtures. It
runs the local executable directly under the surrounding build's isolation
without invoking upstream Nix or opening nixpkgs.

The full check requires the locked public nixpkgs source already present in
the store, plus macOS sandbox-exec or Linux bubblewrap. It verifies the
source NAR against [flake.lock](../flake.lock) once before using the package
expressions. It applies the same hash command as the benchmark runner inside
the [network-denied sandbox](DIFFERENTIAL.md). Upstream evaluation uses
`--store dummy:// --offline`, `--read-only` and `--no-eval-cache`. Local
file access and search entries require `--impure` on the upstream side.
The runner clears the ambient Nix search path and user configuration and
sets a small fixed process environment. The [source helper](../Tests/source_oracle.py)
grants NixLean permission to run the two fixed metadata utilities for
strict package evaluation.

On the macOS run, all 58 local smoke checks passed. The full run passed
52 profile and CLI checks and 71 comparisons with Nix 2.35.6. Those 71
include 20 hash cases, seven placeholder cases, 13 text objects, 17
embedded-library observations, six Hello metadata results and six Hello
derivation results. The final two check the dialect and its use by
`closureInfo`. The two runs overlap. See the [recorded observations](results/profiles.json).

## GNU Hello 2.12.3

Both entry points receive an explicit system, an empty overlay list and an
empty configuration. For example, from the development shell one can query
both paths and the two string dependency contexts.

```sh
.lake/build/bin/nixlean eval --json --nixpkgs-compat --read-only --impure \
  --root "$NIXLEAN_NIXPKGS" -I "nixpkgs=$NIXLEAN_NIXPKGS" \
  --max-cells 5000000 --fuel 9000000 --max-depth 2048 \
  --expr '
    let pkgs = import <nixpkgs> {
      system = "x86_64-linux";
      overlays = [];
      config = {};
    };
    h = pkgs.hello;
    in {
      drv = h.drvPath;
      output = h.outPath;
      drvContext = builtins.getContext h.drvPath;
      outputContext = builtins.getContext h.outPath;
    }'
```

The `output` field name matters. A top-level `outPath` attribute would cause
JSON serialization to coerce the entire result to a string. The suite
checks the four-field record, including `allOutputs = true` for the
derivation and `outputs = [ "out" ]` for its output.

The suite compares `import <nixpkgs>` with an explicit `-I` entry and
`import ./default.nix` with the locked source as working directory.
Metadata checks use only `--nixpkgs-compat` on NixLean and force the name,
version, description, homepage, system, outputs and type. Forcing both
paths also uses `--read-only`. The lookup variant of that check adds
`--impure`, while the relative entry evaluates with host inputs disabled.

The following path hash components were observed on macOS against
nixpkgs revision `1e69be93f90631933f1b6cb823bc985c152d2575`. Each target
identifies the package system passed to the evaluator.

| Target | `hello-2.12.3.drv` | `hello-2.12.3` |
| --- | --- | --- |
| `aarch64-linux` | `ag2db9fk12s5920v791m5dk8bkh2f4p8` | `b318wvblm7d6g1w0srl85di4jx9w2an3` |
| `x86_64-linux` | `224sbami7hh556i3wf4rli2y8jk7ws29` | `s8pga4pj15p7yhx2ksgcy12rif9xqbrc` |
| `aarch64-darwin` | `y6g87dbx0w3k1jjkljfrvj63vmlvh73z` | `lr49dm9w8x7yxsagx9jgb0slp69dbik1` |

The runner recomputes the upstream observations and compares the complete
JSON values. The recorded paths are evaluation results. Neither the
existence of those objects nor the ability to build them has been checked.

## Dialect-sensitive evaluation

The [pinned closure-info expression](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/pkgs/build-support/closure-info.nix)
requires `builtins.langVersion >= 5`. It sets structured attributes and
populates `exportReferencesGraph.closure` with the supplied roots. The
suite compares this additional expression under the same read-only flags
and controlled lookup path as the strict Hello example.

```nix
let
  pkgs = import <nixpkgs> {
    system = "x86_64-linux";
    config = {};
    overlays = [];
  };
in (pkgs.closureInfo { rootPaths = [ pkgs.hello ]; }).drvPath
```

Both evaluators produced
`/nix/store/cn21bqim2a6rcn8zfbda1ddia00xcak6-closure-info.drv`.
The comparison ends at the path. Generating closure information would
require an actual build.

## Additional observations

- The SHA-256 probes compare UTF-8 strings and raw files, including NUL and
  invalid UTF-8 bytes, with Python's standard library and pinned Nix. They
  cover missing files, bad algorithms, strict argument order and dependency
  contexts. `hashString` drops payload context. An algorithm name must be
  context-free.
- The placeholder probes independently encode the SHA-256 digest of
  `nix-output:` followed by the output name using Nix32. The result has
  no dependency context. The tests include empty and Unicode names.
- `toFile` is checked with text, nested opaque dependencies, direct and
  deep derivation references, invalid names and lazy errors. The resulting
  string carries only the new text object's opaque reference.
- The [embedded library](../vendor/nix/README.md) supplies
  `<nix/fetchurl.nix>`. Its 1,351 bytes include the leading newline
  observed in Nix 2.35.6. `toString` yields `/fetchurl.nix` while the path
  value has a distinct identity from the host path of the same spelling.
  Concatenating a string to the path switches back to host path semantics.
  A local search entry takes precedence. Tests of flat, executable and
  unpacked fetches evaluate the derivation metadata and paths with a
  reserved `.invalid` URL and network access disabled.

These observations are differential tests. They do not prove compatibility
for other packages, configurations, platform features or store operations.
