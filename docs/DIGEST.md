# Store digest layout

[`NixLean.Store.digest`](../NixLean/Store/Digest.lean) is a standalone
`ByteArray → ByteArray` provider for the read-only store planner. It
specializes the storage used by [The Fold Lab's lean4-hash](../vendor/lean4-hash/README.md)
at revision `ab7eda433f0390fde7aa240189761540c9744c79`. The adaptation
includes the original [MIT notice](../vendor/lean4-hash/LICENSE). The
vendored sources are unchanged.

## Implementation and proof

A block runs its 64 rounds as four unrolled groups of 16. The schedule is a
window of 16 words, and each group computes the next window from the last.
Registers and windows are structures in the source. Inlining turns their
fields into local `UInt32` variables, so a block uses no array and no loop
counter. A record holds the registers only between blocks.

The word reader, rotations and logical functions are local definitions that
always inline. The library declares them as ordinary functions, so every
rotation used to be a native call. The provider keeps the library's padding,
constants, initial state and output serializer. There is one conversion back
to the library state before serialization.

The local word operations unfold to the library's terms, which Lean checks
by definitional equality. The proofs beside the private layout show that

* words below the current position no longer change, so the finished table
  satisfies the schedule recurrence at every later index,
* the first window and each following one are slices of that table,
* a group of 16 rounds extends a fold over single steps and
* reading back a step gives the library's step.

The library's fold theorem lifts this to a whole block. Induction covers any
number of blocks. The result has no input-size, alignment or contents
precondition.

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

In Lean 4.35.0's generated C, `.lake/build/ir/NixLean/Store/Digest.c`, the
block function has no calls to the library's word operations and allocates
only the resulting record. Round constants still come from the library's
boxed vector. Inlining the byte reader makes the function long. Calling the
reader once per word halved the C but took about 6% longer.

Hashing a 16,000,000-byte file with `builtins.hashFile` on an otherwise idle
M-series Mac gave the following user times for the whole command. Every run
of three interleaved rounds of three agreed to within 0.01 seconds.

| Implementation | User time |
|---|---:|
| Library word operations, record loop | 0.15 s |
| Inlined operations, 64-word table | 0.09 s |
| Unrolled rounds, 16-word window | 0.04 s |
