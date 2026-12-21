# Nix expression library

[fetchurl.nix](fetchurl.nix) and [COPYING](COPYING) come from
[Nix 2.35.6](https://github.com/NixOS/nix/tree/2.35.6/src/libexpr).
The files are unmodified. Copyright belongs to Eelco Dolstra and the
Nix contributors. Upstream distributes them under the GNU LGPL 2.1.

The SHA-256 of the expression file is
`eff03ae0924388394bb95d62f8a013f1a7aa5d6c5bd5343022cd54fef6b35a59`.
As in the upstream build, the embedded text starts with an additional
newline. This affects source locations, `readFile` and the derived store name.

NixLean parses this expression as Nix input. It has no embedded upstream
evaluator, and does not execute the builder or retrieve URLs. To use a
different library file, supply `-I nix=/path/to/directory` within the read
root. To rebuild with modified library data, replace the file in this
directory and run `lake clean && lake build nixlean`.
