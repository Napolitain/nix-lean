# Registering public plans in disposable stores

[Tests/Registration.py](../Tests/Registration.py) tests whether the
existing Nix 2.35.6 CLI can register a [NixLean graph](GRAPH.md).
The test converts each NixLean derivation to the JSON accepted by
[`nix derivation add`](https://github.com/NixOS/nix/blob/2.35.6/src/nix/derivation-add.cc).
Nix validates the declared paths, writes each derivation and updates
its own database. The native NixLean executable remains read-only.

## Reproduction

Use the repository development shell and an existing release executable.
The first command exercises ten synthetic graphs. The second also checks
GNU Hello for three systems from the locked public nixpkgs input.

```sh
python3 Tests/Registration.py
python3 Tests/Registration.py --nixpkgs "$NIXLEAN_NIXPKGS" --report .work/registration.json
```

The runner accepts paths to the Nix and NixLean executables through
`--nix` and `--binary`. It accepts no arbitrary Nix expression, graph,
destination store or build target. It verifies the upstream version and
the optional nixpkgs NAR hash in [flake.lock](../flake.lock). Each case
prints its counts and graph fingerprint only after removing both stores.

## What crosses the store boundary

1. NixLean produces the graph with `--read-only`. Nix independently
   evaluates the root through a read-only dummy store and then evaluates
   the same expression in a new private local store. The runner compares
   the roots, the reachable graph and the raw bytes in that first store.
2. A second private directory starts empty. A graph contains source
   names but lacks the source bytes. The runner walks source references in
   the settled oracle database and aborts on any missing object, derivation
   or non-content-addressed input. Only those source objects may cross to
   the destination via `nix copy`. The source store uses
   `read-only-local-store` on a read-only input mount or sandbox path.
   The runner checks the exact set of copied paths, content addresses,
   NAR hashes, sizes and references. It also checks that there is no
   physical `.drv` in the destination.
3. The runner deletes the oracle store. It decodes the seven fields of
   each NixLean `Derive(...)` term, checks its references and output
   declarations against the graph, and converts it to Nix derivation
   JSON version 4. This preserves opaque inputs separately from producer
   outputs, handles structured attributes and converts fixed-output
   hashes to SRI. The adapter only accepts the static derivation format
   emitted by this evaluator. It does not import the oracle's derivations
   or write the database itself.
4. In dependency order, the runner feeds one document at a time to
   `nix derivation add` through bounded standard input. Every returned
   path must match the predicted path. Nix's
   [validation code](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L1260-L1427)
   checks output paths and environment bindings. A negative fixture
   changes one argument while keeping the original output path. The
   test requires exit code 1 and an unchanged valid-path inventory.
5. The runner checks the settled SQLite database in immutable read-only
   mode. The `ValidPaths` set must consist of exactly the supplied
   sources and planned derivations. The [graph reader](../Tests/Graph.py)
   checks the physical files under the destination's `nix/store`, all
   direct `Refs` edges and every `DerivationOutputs` entry. It compares
   the actual bytes directly to NixLean's UTF-8 ATerm strings.
   `nix derivation show --recursive` must reproduce the input documents.
   Finally, `nix store verify --all` runs with its normal content and
   trust checks.

## Isolation and limits

Each writable command explicitly selects `local?root=<scratch>`. The
[shared runner](../Tests/Graph.py) gives it one fresh, owner-only
directory with mode `0700` and a controlled environment. The operating
system sandbox denies network access and confines host writes to that
directory. Darwin uses sandbox-exec. Linux requires bubblewrap with
unshared namespaces. There is no unconfined fallback. The copy child can
read the settled source and write only the destination. The source copy
retains the default signature and content-address checks.

The test uses offline mode, empty substituter and builder lists, zero
build jobs, disabled import from derivation and no build users group.
It neither connects to the host daemon nor registers objects in the host
store. It uses no build, activation or garbage-collection command.

The runner requires 2 GiB free before creating each scratch directory.
Each child has a 90-second deadline and a 64 MiB limit per file or
captured stream. The admitted graph has at most 1,024 derivations and
8 MiB of ATerm bytes. Before copying, the source closure must fit within
512 objects and 4 MiB of NAR data. Each settled store inventory must
have at most 2,048 paths and 16 MiB of registered NAR data. These are
checks on observed data. They do not impose a filesystem quota. The
test checks cleanup on exit, including Python exceptions.

## Observations

The [Darwin run](results/registration.json) used Nix 2.35.6, the executable with SHA-256
`f5c86b50ac1c684a54a62a8fb3089004cde448b37d17547e9db431fd2274db4e`,
and nixpkgs `1e69be93f90631933f1b6cb823bc985c152d2575`.
The table counts observations per graph, including repeated dependencies
across targets. Source bytes are NAR sizes. ATerm bytes are the literal
contents of the registered derivation files.

| Fixture | Additions | ATerm bytes | Direct references | Outputs | Sources | Source bytes |
|---|---:|---:|---:|---:|---:|---:|
| Ten synthetic graphs | 19 | 9,084 | 14 | 29 | 4 | 952 |
| Hello on aarch64-linux | 229 | 654,248 | 1,568 | 406 | 116 | 785,800 |
| Hello on x86_64-linux | 621 | 1,366,712 | 4,033 | 800 | 157 | 856,704 |
| Hello on aarch64-darwin | 548 | 2,244,350 | 4,725 | 796 | 259 | 1,054,864 |

All 1,398 GNU Hello additions passed the byte, reference, output,
validity and cleanup checks. The graphs had the same fingerprints as
the [earlier comparison](results/graph.json). The synthetic cases also
covered shared producers, escapes, nested text objects, structured
attributes, opaque references, multiple outputs, fixed outputs and a
forced but unreachable producer.

These checks establish interoperability for the tested plans with
pre-seeded source inputs. Independent source materialization, production
store registration, daemon integration, realization of outputs and build
correctness remain open. The ten synthetic graphs also passed on
x86-64 Linux. The full GNU Hello registration counts above are from
macOS.
