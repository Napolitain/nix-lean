# Structural safety of scalar bytecode

[`NixLean.VM.Safety.bytecode_safe`](../NixLean/Proofs/BytecodeSafety.lean)
holds for every scalar term and every optimizer configuration. Starting
with no slots and an empty operand stack, the compiled program has no
path to an invalid stack or slot access. The result of `VM.run` before
the final arity check is a singleton stack containing the denoted scalar
on success, or the exact denoted diagnostic on failure. There is no
typing, closedness or successful evaluation premise.

This distinction matters because a `Core.Term.fail` can carry the same
diagnostic as a malformed instruction. The
[`diagnostic_collision` witness](../Tests/BytecodeAudit.lean) gives two
programs with identical error results. One explicitly raises the error.
The other attempts unary negation on an empty stack. Only the latter
has a structural fault.

## Executable checker

[`shape code slots input output`](../NixLean/Proofs/Bytecode.lean)
checks lexical slot count and operand stack heights. For a standalone
program use `shape code 0 0 1`. The checker lives in the proof modules
and adds no work to CLI execution.

| Instruction | Rule on a successful path |
| --- | --- |
| Halt | Current height equals required output height |
| Fail | No continuation, any output height permitted |
| Push or load | Add one operand, with a valid index for load |
| Unary or binary | Consume one or two operands and return one |
| Branch | Consume a condition, check both arms for one added result, then check the continuation |
| Bind | Check the producer from empty to singleton, add a slot for the body, then restore the old scope |

The binding body must add one value to the incoming stack on success.
The checker is conservative. An invalid arm can fail the check even
when a constant condition prevents execution of that arm. A non-Boolean
condition can pass the structural check and raise a language type error.

## Why the guarantee applies to the actual VM

* `Derives` records legal executions. Each slot load requires a witness
  that an entry exists, and each operator requires enough stack operands.
  A producer must yield a singleton stack or fail. Its proof is available
  even if the body never forces the delayed slot.
* `Derives.agrees` connects this relation to the existing
  [`VM.run`](../NixLean/VM/Execute.lean). `Fault` describes paths to
  underflow, missing slots or an invalid producer result. It uses actual
  nested block results for continuation inputs and includes all installed
  producers conservatively. `shape_safe` excludes these faults and proves
  the required output height. `singleton_on_success` covers the final
  arity check at the program boundary.
* `emit_shape` proves that emitting a term before a continuation preserves
  the check when the continuation accepts one more operand. A missing
  source name becomes a failing instruction. `compile_shape` covers all
  optimizer settings by applying this proof to the resulting term.
* `slots_image` proves that every slot array of the correct length has a
  source environment with the chosen names, including repeated names.
  `emitted_safe` combines this fact with the [compiler theorem](COMPILER.md)
  to show that a successful emitted block preserves the entire incoming
  stack beneath its single result, for arbitrary slot contents.

These guarantees concern the structured scalar VM. External slots are
treated as thunks supplying scalar outcomes. The proof does not cover
native stack space, memory use, sharing costs or a bytecode file format.
The existing instruction and nesting limits remain separate.

```sh
lake build NixLean.Proofs.BytecodeSafety
lake env lean -DwarningAsError=true Tests/BytecodeAudit.lean
```
