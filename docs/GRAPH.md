# Comparing derivation graphs

`nixlean graph` reports a derivation and the derivations it references,
transitively. It evaluates in read-only mode. It never writes a store
object or contacts a daemon. The separate comparison test lets **upstream
Nix only** register its own derivations in a temporary local store.
A [second test](REGISTRATION.md) hands the NixLean plans to upstream
Nix for registration and read-back in another disposable store.

## Inspecting a graph

Use the repository development shell and build the native binary.

```sh
nix develop
lake build nixlean
.lake/build/bin/nixlean graph --expr '
  let
    mk = name: args: derivation {
      inherit name args;
      system = "x86_64-linux";
      builder = "not-invoked";
    };
    producer = mk "producer" [];
  in mk "consumer" [ producer.outPath ]
'
```

The command takes a derivation attribute set. It requires a `drvPath`
with a matching all-outputs string context. The same context can be
reconstructed, so this check cannot establish a value's provenance. The JSON object contains
a `root` path and a `nodes` object keyed by derivation path. Each node
holds three fields.

| Field | Observation |
| --- | --- |
| `aterm` | UTF-8 string containing the complete unmasked derivation bytes |
| `references` | Sorted unique direct references to derivations and opaque sources |
| `outputs` | Output names mapped to their computed store paths |

[Graph traversal](../NixLean/Store/Graph.lean) visits each reachable
derivation once. A source contributes its path to the referencing node.
Only `.drv` references are followed, including opaque references to known
derivations. An unknown referenced `.drv`, a bare string or a discarded
root context results in an unsupported diagnostic. Plans must have been
computed within the current evaluation. An unrelated derivation forced by
`builtins.seq` stays out of the result. The interpreter limits captured
ATerm data to 64 MiB per graph evaluation. A separate 64 MiB limit
on the complete encoded JSON includes escape sequences, paths and
references. It is checked before each node is appended.

For a real package, this example uses the same explicit inputs as the
[profile checks](PROFILES.md). Redirect the JSON to a local file if desired.

```sh
.lake/build/bin/nixlean graph --impure --nixpkgs-compat \
  --root "$NIXLEAN_NIXPKGS" -I "nixpkgs=$NIXLEAN_NIXPKGS" \
  --max-cells 5000000 --fuel 9000000 --max-depth 2048 \
  --expr '(import <nixpkgs> {
    system = "x86_64-linux";
    config = {};
    overlays = [];
  }).hello'
```

## Reproducing the comparison

Run the first command for synthetic fixtures only. The second runs those
fixtures and checks the public GNU Hello expressions on three targets.
It requires the source already present in the store and verifies its
archive hash against [flake.lock](../flake.lock) before evaluation.

```sh
python3 Tests/Graph.py
python3 Tests/Graph.py --nixpkgs "$NIXLEAN_NIXPKGS" --report .work/graph.json
```

[The test](../Tests/Graph.py) pins the oracle to Nix 2.35.6. For each
expression it takes the following independent observations.

1. With `--store dummy:// --read-only`, Nix evaluates the root
   `drvPath` without registering any object.
2. Nix evaluates the same expression with `--store local?root=<scratch>`.
   This writes upstream `.drv` files, text and source inputs and a local
   SQLite database under a fresh temporary directory. Both Nix runs must
   agree on the root.
3. After Nix exits, the test opens the settled database in read-only,
   immutable mode and checks its integrity. It reads `ValidPaths`,
   `Refs` and `DerivationOutputs` using the
   [pinned store schema](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/schema.sql).
   Starting from the root, it reads each reachable `.drv` from the
   physical `<scratch>/nix/store` directory. Only ordinary files inside
   that tree are accepted.
4. The test removes its own temporary directory before it invokes
   NixLean. It checks the complete node set, every ATerm byte, each direct
   reference list and every output name and path. JSON object order is
   immaterial. The test rejects duplicate object keys. It neither
   reserializes the upstream ATerms nor registers NixLean plans.

Every evaluation uses a controlled environment and the operating system
network sandbox. The only writable host tree granted to the upstream local
store process is its newly created, empty, owner-only directory with mode
`0700`. On macOS the test uses sandbox-exec. On Linux it uses bubblewrap
with unshared namespaces and a writable bind for that directory. There
is no unconfined fallback. The runner requires 2 GiB free before creating
each scratch store. It bounds evaluation time to 90 seconds per process
and individual files and captured output streams to 64 MiB.

Upstream evaluation uses `--offline`, disables import from derivation,
empties substituters and builders, sets `max-jobs` to zero and disables
automatic store optimization. It uses no build users group. SQLite WAL
and the garbage-collector space reservation are disabled for the isolated
oracle. Neither evaluator builds, downloads, substitutes or activates
anything.

## Observed results

The [macOS comparison](results/graph.json) passed on ten synthetic graphs and three GNU Hello
2.12.3 graphs using nixpkgs revision
`1e69be93f90631933f1b6cb823bc985c152d2575`. The table shows counts per
target. References include derivation edges and source references.
Sources count distinct direct source paths across the graph.

| Package target | Derivations | ATerm bytes | References | Derivation edges | Sources | Outputs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `aarch64-linux` | 229 | 654,248 | 1,568 | 850 | 116 | 406 |
| `x86_64-linux` | 621 | 1,366,712 | 4,033 | 3,073 | 157 | 800 |
| `aarch64-darwin` | 548 | 2,244,350 | 4,725 | 2,590 | 259 | 796 |

The three runs compared 4,265,310 literal derivation bytes in 1,398
derivation observations. A derivation shared by multiple targets is
counted separately in each graph. The optional JSON report contains the
counts, root names and SHA-256 fingerprints of the complete graphs. It
encodes each graph as compact UTF-8 JSON with sorted object keys for the
fingerprint. The test performs direct byte comparisons before computing
these fingerprints.

The synthetic graphs covered 19 reachable derivations and 9,084 bytes.
Cases include escaped arguments, structured attributes, source trees,
nested text objects, shared producers, multiple outputs, named and opaque
references, an unrelated forced derivation and distinct fixed-output
producers of the same output. Four additional checks rejected missing
producer information or invalid root contexts.

These observations apply to the pinned inputs and the graph fields above.
They do not establish correctness for arbitrary Nix programs, realization
of outputs, build-time references, complete source closures or integration
with a running daemon.
