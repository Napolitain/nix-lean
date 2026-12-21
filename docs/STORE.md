# Store interoperability study

The current binary reads local source trees through an injected interface.
It has no store or daemon client. Development commands use Nix to obtain
the pinned tools, build this project and execute independent tests. None of
the expressions evaluated by NixLean request a build, register a
derivation, write to the system profile or activate a configuration.

## Read-only planning

The opt-in [nixpkgs profile](PROFILES.md) and [strict planning](DESCRIPTION.md)
support ordinary input-addressed derivations and selected fixed-output
modes. The [source provider](SOURCE-PATHS.md) computes local NARs.
The [graph comparison](GRAPH.md) measured the complete derivation graph
of GNU Hello on three pinned targets against a disposable Nix oracle.
NixLean never receives write access to that store.

## Default profile boundaries

```sh
nix develop
lake build nixlean
bin=.lake/build/bin/nixlean
root="$NIXLEAN_NIXPKGS"
"$bin" eval --impure --raw --root "$root" -I "nixpkgs=$root" \
  --expr '(import <nixpkgs> {}).hello.drvPath'
```

The standard package entry checks evaluator capabilities in
[lib/minfeatures.nix](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/lib/minfeatures.nix).
Without `--nixpkgs-compat`, evaluation stops at `builtins.nixVersion`. The pinned **oracle** version
identifies the intended compatibility target. Advertising it as NixLean's
own version would mislead consumers about available features.

For a separate metadata experiment, the following expression calls the
unmodified [package entry](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/pkgs/top-level/impure.nix)
directly. It bypasses the version gate and sets the platform, overlay list
and package configuration explicitly.

```sh
expr='let pkgs = import <nixpkgs/pkgs/top-level/impure.nix> {
  system = "x86_64-linux"; overlays = []; config = {};
}; in pkgs.hello.'
"$bin" eval --impure --json --root "$root" -I "nixpkgs=$root" --expr "$expr"pname
"$bin" eval --impure --json --root "$root" -I "nixpkgs=$root" --expr "$expr"drvPath
```

The first evaluation returns `"hello"`. The second requires the
`--read-only` profile to enable `builtins.derivationStrict`. The [Lean constructor](../NixLean/Eval/Builtins/Derivation.lean)
models the lazy wrapper in [Nix's derivation.nix](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/derivation.nix).
All output sets share a delayed strict operation. Fields such as the
package name, output names and ordinary metadata can be observed without
running that operation. `drvPath` and `outPath` require it.

The [metadata benchmark](../Benchmarks/hello.nix) forces nine fields. The
[NixOS IDs benchmark](../Benchmarks/nixos-ids.nix) uses a real module
through `lib.evalModules`. Neither experiment requests a system toplevel.
The repository contains no user configuration flake.

## What must be preserved

* The pinned [derivation primitive](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc)
  evaluates the inputs to the builder. Compatibility requires preserving
  the required fields, arguments, environment, structured attributes,
  outputs, null handling, paths, context-bearing values and failure order.
  The supported subset rejects unmodeled addressing modes explicitly.
* A string's context can introduce source paths, particular outputs of
  other derivations or a dependency on an entire derivation. The
  [context tests](CONTEXTS.md) check representations and transformations.
  Existence, copy-to-store operations and resolution of derived paths
  still require a provider.
* Nix determines output paths using the derivation kind and input graph.
  [The store implementation](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L900)
  distinguishes hash-modulo computation and output-path construction.
  The bytes that identify the derivation itself are a separate observation.
  [infoForDerivation](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/derivations.cc#L111-L137)
  collects source and input-derivation references, serializes the derivation
  and computes the store path for that text. Outputs are excluded from this
  reference set. The [ATerm format](https://nix.dev/manual/nix/2.35/protocols/derivation-aterm)
  specifies the file representation. Matching display JSON alone cannot
  establish byte identity.

## Reuse the existing store client

Nix 2.35.6 exposes [libstore C entry points](https://github.com/NixOS/nix/blob/2.35.6/src/libstore-c/nix_api_store.h).
The [C API manual](https://nix.dev/manual/nix/2.35/c-api.html) describes an
interface still under development. Pin the ABI with the implementation,
manage ownership and error contexts, and keep the evaluator independent of
the separate expression API.

A prospective adapter could open an explicitly selected store using
`nix_store_open`, check its directory and version, parse derivation JSON
with `nix_derivation_from_json` and use `nix_add_derivation` only in an
authorized write operation. An important edge case is visible in
[the implementation](https://github.com/NixOS/nix/blob/2.35.6/src/libstore-c/nix_api_store.cc#L306-L321).
In read-only mode the add operation can return a computed path without
writing the object. A usable result must be checked with
`nix_store_is_valid_path` and a read-back of the exact derivation,
references and closure. Check each failure code and free each owned
object. A path string on stdout is insufficient evidence of registration.

A custom daemon implementation would have to reproduce
[connection negotiation](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/remote-store.cc#L83-L131),
[worker serialization and operations](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/include/nix/store/worker-protocol.hh)
and the [daemon's trust decisions](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/daemon.cc).
Version and feature negotiation, option forwarding, error transport,
streaming and store authorization would all become new compatibility
obligations. Prefer the pinned store library if it supplies the operations
needed. The [existing daemon](https://nix.dev/manual/nix/2.35/command-ref/new-cli/nix3-daemon.html)
retains its own policy.

## Validation order

1. Compare pure derivation descriptions under identical inputs, including
   negative cases, dependency contexts and output names.
2. In an isolated test store, compare canonical bytes, computed paths,
   direct references and recursive dependencies. Test read-only behavior
   and failures separately. Establish byte equality before using timings.
3. With authorization for that store, register and read back a small
   graph, verify validity and protect it from premature garbage collection.
   Then compare one complete package such as GNU Hello.
4. Only after these checks, investigate handing a registered derivation
   to the existing build client. Building and activation remain separate
   operations. The running evaluator, sandbox, caches, GC and activation
   remain under Nix control.

The first three steps have evidence for a restricted subset. See the
[direct comparison](results/graph.json) and the [registration
test](REGISTRATION.md) using Nix's CLI and disposable local stores
with no concurrent garbage collector. Only upstream Nix writes objects.
The registration test seeds authenticated source objects separately
and reads back the complete reachable derivations after registration.
Production use still needs source materialization, protection against
concurrent collection and an authorized destination. The executable
remains read-only.
