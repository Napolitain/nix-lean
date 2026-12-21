# Working on NixLean

Read [PROJECT.md](../PROJECT.md) for the full brief. Track the work in the
[public issues](https://github.com/Napolitain/nix-lean/issues). Coordinate changes
to the surface AST and runtime interfaces before editing dependent components.

* The compatibility oracle is upstream Nix 2.35.6. Use `nix develop` and
  `lake build`. Keep evaluation in Lean and test it independently of the oracle.
* Check the negative cases alongside successful observations. Keep errors,
  unsupported features, resource limits and mathematical divergence separate.
* Audit completed proofs with `#print axioms`. Never insert proof holes or custom
  axioms. Record the exact scope of proofs and disclose trusted components.
* Keep source inputs and benchmark environments reproducible. Report what
  was forced and separate startup, parsing and execution costs.
* Keep the experiment isolated from system Nix, configurations and activation.
  Never commit local toolchains, credentials, personal configurations or
  generated fuzzing logs.
