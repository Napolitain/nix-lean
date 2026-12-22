# Updating and grouping attribute sets

`left // right` must forget the source position of every field that
`right` replaces. The original code filtered the complete position map of
`left`, so adding one field to a package set visited every existing
position. When `right` has at most a quarter as many fields as `left` has
positions, the [current code](../NixLean/Runtime/FieldUpdates.lean) erases
just the replaced names. Denser updates still filter.

`zipAttrsWith` builds a list of addresses per name. The first nonempty
input is already a sorted table with distinct keys, so it is mapped
directly. Later inputs update each group in one tree operation instead of
a lookup followed by an insertion.

| Switch | Restores |
|---|---|
| `--no-sparse-sites` | Filtering all positions on each update |
| `--no-seed-zip` | Inserting the first group key by key |
| `--no-alter-zip` | Separate lookup and insertion |

## What is proved

The [proofs](../NixLean/Proofs/FieldUpdates.lean) hold for all inputs and
settings.

* `update_read` gives the position of every name. The right operand's
  position wins, a replaced name without one has none, and all others keep
  the left position. `update_preserves` proves that both strategies list the
  same entries.
* `collect_order` proves that each group holds exactly the addresses found
  in the inputs, in source order with repeats. `collect_preserves` compares
  every combination of switches with the original algorithm.

Tree balance may differ and is not observable. The proofs leave the
agreement with Nix to the [comparison](../Tests/FieldUpdates.py), which
runs 35 cases in all eight settings, and 21 expressions and 40 source files
against Nix 2.35.6.

```sh
lake build nixlean NixLean.Proofs.FieldUpdates
lake env lean -DwarningAsError=true Tests/FieldUpdatesAudit.lean
python3 Tests/FieldUpdates.py --oracle
```
