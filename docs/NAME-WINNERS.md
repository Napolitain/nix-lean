# Which entry wins in listToAttrs

[The builtin](../NixLean/Eval/Builtins/Attrs.lean) reads entries in list
order. It forces the entry, obtains its `name` address, forces the name
using its source position when available, checks the resulting string
and interns it. Only then does [the pure step](../NixLean/Runtime/NamedFields.lean)
inspect the maps.

* For a fresh name, keep the address of `value` and its optional source
  position. The step never forces that address.
* Duplicates replace neither the address nor the position. A later source
  position cannot fill in an absent one.
* If the first entry for a name lacks `value`, set a flag. Subsequent
  steps leave the accumulator alone, but the builtin still inspects later
  names. A later name error takes precedence over the pending missing-value
  diagnostic. A duplicate with a value cannot repair the missing first value.

The loop carries two trees and the flag. The step is inline and takes
the current name and input maps directly. It requires no additional list
or traversal. The separate sequence of inspected rows below exists only
in the proof library.

## Verification

[The specification and proofs](../NixLean/Proofs/NamedFields.lean) use
`List.find?` to search from the start for each name. The specification
places no restrictions on the supplied finite stream. Addresses may
alias, positions may be absent and names may repeat.

| Theorem | Checked statement |
| --- | --- |
| `first_wins` | On success, both output lookups agree with the first matching row for every key, including absent keys. |
| `missing_iff` | The flag is set exactly when a first row lacks a value address. |
| `cannot_repair` | Once such a row occurs, any suffix still yields the error. |
| `listToAttrs_staged` | The actual evaluator action agrees with inspecting and interning names in order before applying the pure fold. |
| `listToAttrs_view` | The actual evaluator action observed through all address and site lookups and the set identity agrees with the direct first-row specification. |

The last two equalities include the evaluator state, all diagnostics and
the host IO action for arbitrary recursive operations. The independent
answer allocates an identity only for nonempty successful results.
It uses classical decidability of the missing-winner proposition in the
proof library. Neither tree shape nor intermediate maps after a missing
value are observations. The proofs share the evaluator's individual
name and entry operations and leave their agreement with Nix open.

[Kernel witnesses](../Tests/NamedFieldsAudit.lean) use two entries with
the same name and active value slots. Forcing a value would report
recursion. The witnesses cover first and absent sites, duplicate and first
entries lacking a value, and a later active name whose error supersedes
a pending missing value. They also check symbol state, counters, identity
allocation and the untouched heap.

```sh
lake build NixLean.Proofs.NamedFields NixLean.Eval.Interpreter
lake env lean -DwarningAsError=true Tests/NamedFieldsAudit.lean
lake build nixlean
python3 Tests/ListToAttrs.py
```

The [comparison](../Tests/ListToAttrs.py) checks nine outcomes and the
source positions reported for seven files against Nix 2.35.6. Reading the
expression from a file matters. Nix reports no attribute positions for
`--expr`, which hides a dropped position.
