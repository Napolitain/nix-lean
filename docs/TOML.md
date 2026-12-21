# Reading TOML data

The reference interpreter exposes `builtins.fromTOML` in its default
profile. The input must be a string with no Nix dependency context.
For example, the following expression returns `["demo", "1.0", true]`.

```sh
.lake/build/bin/nixlean eval --json --expr '
  let manifest = builtins.fromTOML
        "[package]\nname = \"demo\"\nversion = \"1.0\"\npublish = true";
  in [ manifest.package.name manifest.package.version manifest.package.publish ]'
```

[The reader](../NixLean/Eval/Builtins/Toml.lean) is written in Lean
and imports only the runtime types. It uses standard Lean strings,
arrays and ordered maps. It has no project loader, file reader or
evaluation callbacks. It uses no parser or compiler APIs from Lake or
Lean. Source references and scripts in a manifest are inert data.

## Observable behavior

[Nix 2.35.6](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/fromTOML.cc#L90-L169)
targets TOML 1.0. The comparison uses its default feature set with
experimental `parse-toml-timestamps` disabled.

| TOML input | NixLean observation |
|---|---|
| Tables, inline tables, dotted keys | Nested attribute sets. Quoted dots belong to the key. |
| Arrays, arrays of tables | Lists in input order, including mixed-type arrays. |
| Basic and literal strings | UTF-8, including multiline forms. One initial BOM is accepted. CRLF bytes inside a multiline string are preserved. |
| Invalid Unicode escapes, NUL or disallowed controls | A serialization error. |
| Integers | Signed 64-bit, including the minimum value and valid binary, octal and hexadecimal forms. |
| Finite decimals | Binary64 with signed zero. Overflow and nonzero inputs that underflow to a subnormal or zero fail. |
| Explicit `inf`, `nan` and signed variants | Float values. Their JSON rendering is `null`. |
| Date, time, local or offset date-time | A serialization error in this profile. |
| Duplicate definitions or invalid syntax | A serialization error with a UTF-8 byte offset. |
| Non-string or contextual input | A type error before parsing. |

Reading the builtin remains lazy at the Nix expression level. Once
forced, it checks the entire document even if the caller selects only
one field. The reader validates digit separators and leading zeros
before calling NixLean's [decimal conversion](../NixLean/Runtime/Numbers.lean).
An explicit infinity and an overflowing decimal have different outcomes.

## Table construction

Headers start at the root. When a header passes through an array of
tables it selects the most recent element. An indexed array stores
each table, and each array of tables keeps the newest index at its
head. Materialization reverses that list once to restore input order.

The reader records how each table was introduced. A header such as
`[a.b]` creates an implicit parent that can later be claimed by `[a]`.
A dotted assignment such as `a.b = 1` permits `a.c = 2` and a new
subtable `[a.d]`, while an explicit `[a]` would redefine the table.
Inline tables are closed to later additions. These distinctions also
apply inside the most recent element of an array of tables.

## Local resource bounds

Resource exhaustion produces a separate diagnostic.

* The UTF-8 input can contain up to 4 MiB.
* A preflight scan allows up to 256 open delimiters, 256 dots in a key
  and 4,096 consecutive bare letters, digits, underscores or signs. It
  limits the combined count of opening brackets, opening braces, commas
  and assignments to 262,144. Comments and quoted data do not consume
  those structural budgets.
* There can be at most 262,144 tables, including the root and implicit
  parents. This also bounds expansion of many long dotted keys.
* The decoded tree allows at most 256 levels counting the root and
  scalar leaves. The interpreter's heap limit also applies.

A large document accepted upstream can exceed these limits. Parser
loops use the remaining input length as a bound. Recursive value
parsing and conversion have explicit depth budgets. These are local
guardrails and give no formal time or memory guarantee. No correctness
proof connects the reader to Nix. The tests compare values and error
categories. They leave diagnostic wording and internal symbol order
outside the compatibility claim.

## Reproduction

```sh
lake build nixlean
python3 Tests/Toml.py
# Add deterministic mutations and both sets of pinned external inputs.
python3 Tests/Toml.py --generated --nix-source .work/nix-src \
  --nixpkgs "$NIXLEAN_NIXPKGS"
```

[Tests/Toml.py](../Tests/Toml.py) runs both evaluators through the
[constrained oracle runner](../scripts/nix_oracle.py). Upstream runs
offline with a dummy store in read-only mode. The comparison checks
structured TOML error frames and typed observations of nonfinite values
because JSON alone loses those distinctions.

The three options work independently.

* `--generated` covers numeric, quoting and table boundaries, then
  generates table histories and single-character mutations with seed
  853159. The oracle decides whether each document is valid.
* `--nix-source` verifies the Nix language fixture hash and runs the
  six TOML fixtures that use the default timestamp profile.
* `--nixpkgs` verifies the source tree against `flake.lock`. It compares
  ten full Cargo and Python manifests through `lib.importTOML`, checks
  `lib.fromHexString`, and evaluates the name, version and binaries of
  `nixos-init` on `x86_64-linux`. Only the package entry point uses
  `--nixpkgs-compat`. The comparison stops at metadata without requesting
  a derivation or a build.

On Darwin with Nix 2.35.6, the full command passed 441 differential
comparisons and nine local resource checks. The differential total
includes 33 original values, 55 original failures, six upstream
fixtures, 12 public nixpkgs observations and 335 generated documents
(107 accepted and 228 rejected).
