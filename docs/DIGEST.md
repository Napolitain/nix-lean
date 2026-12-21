# Store digest layout

[`NixLean.Store.digest`](../NixLean/Store/Digest.lean) is a standalone
`ByteArray → ByteArray` provider for the read-only store planner. It
specializes the storage used by [The Fold Lab's lean4-hash](../vendor/lean4-hash/README.md)
at revision `ab7eda433f0390fde7aa240189761540c9744c79`. The adaptation
includes the original [MIT notice](../vendor/lean4-hash/LICENSE). The
vendored sources are unchanged.

## Implementation and proof

Eight scalar `UInt32` fields hold the working state. The first 16 input
words fill the initial 64-slot table directly, using the library's reader.
The provider keeps the library's padding, the remaining 48 table updates,
all 64 operations per block, constants, initial state and output serializer.
There is one conversion back to the library state before serialization.

The proof beside the private layout checks table entries, then shows that
reading back a step gives the library's step. The library's fold theorem
lifts this to a whole block. Induction covers any number of blocks. The
result has no input-size, alignment or contents precondition.

```lean
theorem digest_eq_fast (bytes : ByteArray) :
    digest bytes = Hash.Sha256.Fast.sha256 bytes
```

The [store proofs](../NixLean/Proofs/Digest.lean) use this equality to
preserve the dependency's byte-level specification, the entire
`Description.planUsing` result for arbitrary producer tables and the
`checkedPlan` action for arbitrary inputs and effectful table lookups.
This checks interchangeability with the pinned provider. Fidelity of the
dependency's specification, native execution and Nix path rules still have
the [existing trust boundary](../TRUSTED_COMPUTING_BASE.md).

## Evidence

```sh
lake build NixLean.Proofs.Digest
lake env leanchecker --verbose NixLean.Store.Digest NixLean.Proofs.Digest NixLean.Proofs.Hash Hash.Sha256
lake env lean -DwarningAsError=true Tests/DigestAudit.lean
lake env lean -DwarningAsError=true --run Tests/Digest.lean
```

The [five dependency reports](../Tests/DigestAudit.lean) use only
`propext` and `Quot.sound` for the provider equalities, with
`Classical.choice` also used by the two store results. The
[executable checks](../Tests/Digest.lean) verify a known answer and compare
266 inputs with the original provider, including empty input, binary data
and multi-block boundaries.

For a native test in the pinned release build, use the same test source.

```sh
lake build NixLean.Store.Digest:c.o Hash.Sha256.Fast:c.o Hash.Sha256.Lengths:c.o \
  Hash.Sha256.Impl:c.o Hash.Sha256.Spec:c.o Hash.Sha256.Vec:c.o
lake env lean -DwarningAsError=true -c .lake/digest-test.c Tests/Digest.lean
lake env leanc -O3 -DNDEBUG -o .lake/digest-test .lake/digest-test.c \
  .lake/build/ir/NixLean/Store/Digest.c.o.export .lake/build/ir/Hash/Sha256/*.c.o.export
.lake/digest-test
```

In Lean 4.35.0's generated C on arm64 Darwin, inspect the block fold in
`.lake/build/ir/NixLean/Store/Digest.c`. The state is a 32-byte scalar
payload, reused when exclusive. A shared record can still require a new
allocation. The linked loop has no array pushes for the working state.
The schedule retains boxed words and cross-module calls remain. These
observations describe emitted code only. No timing follows from them.
