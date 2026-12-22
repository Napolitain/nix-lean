# Binding Hello measurements to graph evidence

The Linux [planner profile](../Benchmarks/results/planner-profile.json)
at `31593db` records the same executable SHA-256 as both its
[graph comparison](../Benchmarks/results/linux-graph-planner.json) and
[registration check](../Benchmarks/results/linux-graph-planner-register.json).
The executable produced the following three Hello inventories. **Only
x86_64-linux has derivation-path cycle samples in this profile.**

| Target | Derivations | ATerm bytes | Outputs | Derivation edges | Source closure |
|---|---:|---:|---:|---:|---:|
| x86_64-linux | 621 | 1,366,712 | 800 | 3,073 | 157 |
| aarch64-linux | 229 | 654,248 | 406 | 850 | 116 |
| aarch64-darwin | 548 | 2,244,350 | 796 | 2,590 | 259 |

The [checker](../scripts/graph_provenance.py) replays the profile or full
`hello` grid, validates release source and collector identities against
local Git objects, and checks the Linux graph and registration digests
against each native executable. The Nix 2.35.6 version, nixpkgs revision
and NAR hash, exact `.drv` roots and all inventory fields must match the
independently frozen [graph](results/graph.json) and
[registration](results/registration.json) records. Each canonical graph
hash covers the reachable ATerm strings, direct references and output
paths. Only the three Hello records enter this cross-platform check.
Synthetic fixtures may depend on their execution environment.

## Replay

Run from the repository root with the release and runner history available.

```sh
d=Benchmarks/results
python3 scripts/graph_provenance.py --report "$d/planner-profile.json" \
  --bind current 31593db "$d/linux-graph-planner.json" "$d/linux-graph-planner-register.json"
python3 scripts/graph_provenance_test.py -v
```

For a complete compressed `feature_bench.py --suite hello` report, supply
one `--bind ENGINE COMMIT GRAPH REGISTRATION` per native release, including
`previous` when present. A standalone pipeline checker can import
`check_engine(binary, systems, graph, registration, release_hash=..., revision=...)`
after validating its own measured targets, package revision and observations.
It returns only the requested targets after checking all three inventories.

The timed expression imports `./.` from the locked tree and observes
`.hello.drvPath`. The independent checks import `<nixpkgs>` with an explicit
mapping to that tree and verify the full graph and disposable registration.
A successful replay connects recorded identities. It cannot authenticate
the collector, infer the binary's origin from its digest, reconstruct omitted
raw graph bytes, or turn the separate registration check into a timing.
No builds or store access are required for replay.
