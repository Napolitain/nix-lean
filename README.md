# NixLean

An experimental implementation of the Nix expression language in Lean 4.
The compatibility target is **upstream Nix 2.35.6**. The project is under
development and is separate from system Nix.

See [the project brief](PROJECT.md), [research notes](docs/RESEARCH.md)
and [milestones](https://github.com/Napolitain/nix-lean/issues).

The development shell pins Lean 4.35.0, Nix and Lix through `flake.lock`.

```sh
nix develop
lake build NixLean.Syntax.AST
```
