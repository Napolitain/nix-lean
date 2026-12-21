# Read-only derivation descriptions

NixLean can evaluate the strict attributes of a derivation and report the
bytes and paths it would produce. This is an evaluation experiment.
**No object is registered, built, substituted or checked for existence.**
A path in a plan therefore carries no promise that another program can
open or build it.

## Try it

Use the repository development shell and build the native executable.
The example specifies a builder string. Nothing invokes that builder.

```sh
nix develop
lake build nixlean
attrs='{ name = "demo"; system = "x86_64-linux"; builder = "/bin/sh"; }'
.lake/build/bin/nixlean describe --expr "$attrs"
.lake/build/bin/nixlean describe --paths --expr "$attrs"
.lake/build/bin/nixlean eval --read-only --json --expr "builtins.derivationStrict $attrs"
nix --extra-experimental-features nix-command --store dummy:// --offline \
  eval --read-only --no-eval-cache --json --expr "builtins.derivationStrict $attrs"
```

`describe` takes the **input attribute set**. Giving it the already wrapped
result of `derivation` changes the fields it would force. For a wrapper
`d` use `d.drvAttrs`. The interpreter evaluates the expression once and
forces fields on demand in the same machine.

## What the description means

[The collector](../NixLean/Store/Description.lean) follows the
[Nix 2.35.6 strict evaluation order](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc#L1415-L1885).
It requires a context-free name, checks the two control flags
`__structuredAttrs` and `__ignoreNulls`, then visits attributes in
lexicographic order. Arguments are coerced individually, separately from
the environment. Ordinary outputs are tokenized after coercion. Structured
outputs must be a list of context-free strings. The collector retains
dependencies even when an output variable will overwrite an environment
binding. The input budget defaults to 2 MiB including repeated data
and context entries. `--max-derivation-bytes N` allows up to 32 MiB.
Descriptions have a 4,096-output limit and a 16 MiB final JSON limit.

| JSON field | Meaning |
| --- | --- |
| `schema`, `addressing` | `nixlean.derivation-description.v1` and either `input-addressed` or `fixed-output` |
| `fixedOutput` | Only for fixed outputs. Contains `algorithm` (`sha256`, `sha512`, `sha1` or `md5`), `method` (`flat` or `nar`) and `hash` (lowercase hexadecimal). |
| `name`, `builder`, `system`, `args` | Derivation name, builder, target platform and ordered argument strings |
| `outputs`, `env` | Sorted output names and the masked environment with empty values for output variables |
| `structuredAttrs` | Whether structured attributes were packed into the `__json` environment variable |
| `inputSrcs` | Sorted unique opaque store paths |
| `inputDrvs` | Producer derivation path to sorted unique output names |
| `references` | Sorted union of opaque paths and producer paths |
| `maskedATerm` | [ATerm bytes](../NixLean/Store/ATerm.lean) as a UTF-8 string before filling output paths, retaining the actual producer path keys |
| `drvPath`, `outputPaths`, `aterm`, `registered` | Extra fields with `--paths`. The full ATerm uses computed output paths. `registered` is false because the command did not register the result. |

[The planner](../NixLean/Store/Plan.lean) computes input-addressed outputs
from the hash of a masked term. For that hash it substitutes each producer's
recursively computed digest for its path. This intermediate term can differ
from `maskedATerm`. The derivation file name uses the **unmasked** term,
original paths and complete direct reference set. The implementation
follows [Nix serialization](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L643-L780),
[producer substitution](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L900-L969)
and [Nix store name construction](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/store-dir-config.cc#L66-L151).

A string can carry a named output dependency without giving the evaluator
a way to compute its producer digest. A plain description preserves that
reference. Planning conservatively requires the producer to have been
evaluated in the same read-only machine, even for a fixed-output consumer.
The machine retains each producer's computed digest and a fixed-output
flag. An input attribute cannot supply its own producer digest.
A dependency on **all outputs** calls for transitive store closure
expansion, which is unsupported. Explicitly discarding an output dependency
changes its meaning and is never done automatically.

For local source values, the [source encoder](../NixLean/Source/Archive.lean)
reads files under the configured root and computes their archive bytes.
An interpolated or coerced path contributes an opaque source reference.
The tree must remain stable while metadata and bytes are read. Source names
in a plan do not imply those files are available in any store.

## Fixed outputs

For example, the following computes paths given a declared SHA-256 digest.
It performs no fetch or content verification.

```sh
.lake/build/bin/nixlean describe --paths --expr '{
  name = "demo";
  system = "x86_64-linux";
  builder = "/bin/sh";
  outputHash = "sha256-AE6ck/uonbL4TvPTw9lPUDHb6t/9ZmXCqT03R7BfMxE=";
  outputHashMode = "recursive";
}'
```

An `outputHash` that survives `__ignoreNulls` selects fixed-output
planning. Its sole output must be `out`. A mode or algorithm by itself
does not select fixed-output planning. The default mode is `flat`.
`recursive` and `nar` select the same archive method. The environment
retains the original spelling, including in structured attributes. Thus
two spellings can yield the same output path and different derivation
paths. The [fixed-output name calculation](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/store-dir-config.cc#L106-L129)
uses the archive digest directly for SHA-256 with `nar`. Every other
combination uses a SHA-256 fingerprint of the method, algorithm and
declared digest. Consumers of a fixed producer identify it by a hash of the method,
algorithm, declared digest and output path. Asking for an output other
than `out` fails once the producer has been resolved.

[The decoder](../NixLean/Store/Fixed.lean) accepts a declared digest in
SRI format (for example `sha512-` followed by Base64), or with a colon
prefix (for example `sha1:` followed by hexadecimal, Nix32 or Base64).
With an explicit `outputHashAlgo`, the digest may also be unprefixed.
The table gives the accepted lengths for unprefixed inputs.

| Declaration | Digest bytes | Hexadecimal digits | Nix32 digits | Base64 characters |
| --- | ---: | ---: | ---: | ---: |
| `sha256` | 32 | 64 | 52 | 44 |
| `sha512` | 64 | 128 | 103 | 88 |
| `sha1` | 20 | 40 | 32 | 28 |
| `md5` | 16 | 32 | 26 | 24 |

These are **predeclared metadata**. The planner neither downloads an
object nor hashes its contents. It uses SHA-256 for Nix path construction.
Support for other declaration formats does not extend `builtins.hashFile`,
`builtins.hashString` or the expected SHA-256 field of `builtins.path`.

The decoder follows the [pinned parser](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/hash.cc#L171-L304),
including its permissive SRI handling of missing padding, line feeds and
trailing text after the first padding character. An unrecognized algorithm
hint has no effect on a self-identifying hash. A conflicting recognized
hint yields an error. An empty hash with a supported explicit hint warns
and uses the corresponding all-zero digest, as in the pinned evaluator.

The implementation declines experimental BLAKE3, hash spellings longer
than 4,096 bytes, `git` and `text` ingestion, dynamic derivations, impure
derivations, floating content-addressed derivations and legacy `__json`
attributes. It also declines platform strings containing quotes,
backslashes or ASCII control bytes below 32.

## Evidence

```sh
lake build NixLean.Proofs.Description NixLean.Proofs.DescriptionPlan
lake env lean -DwarningAsError=true Tests/DescriptionAudit.lean
lake env lean -DwarningAsError=true --run Tests/Description.lean
python3 Tests/Description.py --report .work/descriptions.json
```

[The differential suite](../Tests/Description.py) uses the
[isolated runner](DIFFERENTIAL.md), Nix 2.35.6 and a dummy store in
read-only mode. It obtains real computed output names and `.drv` names
from Nix, then independently serializes the reported fields and validates
each name against Python's standard SHA-256 implementation. It also checks
the returned unmasked bytes against the independent encoder with the
oracle's paths. This compares exact bytes against a second encoder and
fingerprints against Nix. It does not read an upstream `.drv` file.
Captured context tests reconstruct strings only from observations in that
run. The strict tests exercise live producer evaluation, including chains
and multiple outputs. For local fixture cases both evaluators additionally
receive `--impure`. The [source sandbox](../Tests/source_oracle.py)
permits the interpreter to invoke only the two extra metadata utilities
`stat` and `readlink`. Network access remains disabled.

On macOS, the [recorded suite](results/descriptions.json) matched the pinned oracle for 177 successful
inputs across all three observations (description, plan and strict result)
and 95 invalid inputs. The 100 fixed-output inputs cover 43 SHA-256
declarations and 19 each for SHA-512, SHA-1 and MD5. Other cases include
consumers of fixed producers, 11 local sources and three output
placeholder examples. One fixed-output case also uses a local source.
Separate tests exercised 11 captured contexts,
including nine refusals to plan with an unknown producer, one invalid
fixed-output reference, seven wrapper and context observations, and 11
explicit unsupported diagnoses. The unsupported checks assert the
documented NixLean boundary and do not count as upstream matches.

[Seven theorems](../NixLean/Proofs/Description.lean) characterize masking
and the context projection. Masked lookups replace exactly the output
variables. The JSON and ATerm environment constructions produce identical
ordered bindings. Projecting a dependency list rejects exactly the lists
containing a deep dependency. On success it retains precisely the original
and newly requested sources, producer outputs and references.
[The decoder theorem](../NixLean/Proofs/DescriptionPlan.lean) shows
that every successfully parsed digest agrees with a recognized algorithm
hint and has the exact width for its algorithm in lowercase hexadecimal.
Two planner theorems hold for any deterministic digest function.
Every successful plan returns
exactly the declared output names, each with a nonempty path. Two
successful fixed-output plans with the same name, method, algorithm
and decoded digest have
equal output maps and consumer hashes even when their builder,
environment or producer tables differ. Their derivation paths can differ.

[The ten dependency audits](../Tests/DescriptionAudit.lean) report only
`propext`, `Classical.choice` and `Quot.sound`. The CLI uses the
[vendored SHA-256 implementation](../NixLean/Proofs/Hash.lean), whose
agreement with its Lean specification assumes the specification faithfully
transcribes SHA-256. The planner theorems leave the interpreter, ATerm
encoding, Nix32 encoding, producer substitution algorithm and agreement
with Nix's path computation to separate tests.
