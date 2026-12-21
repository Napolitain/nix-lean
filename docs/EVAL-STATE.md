# Evaluator state and diagnostics

[EvalState](../NixLean/Runtime/EvalState.lean) gives each evaluator action
the type `Machine → Void IO.RealWorld → EvalResult Diagnostic Machine α`.
A language result stores the value or diagnostic and the final machine in
one constructor. The third constructor propagates a host IO error. Each
branch returns the current world token. The `.run.run` observer recovers
the previous `IO (Except Diagnostic α × Machine)` interface.

This matters for lazy evaluation. For example, a job can finish a nested
thunk and then fail. A language handler starts with the machine containing
that completed thunk. A host failure bypasses that handler and returns no
machine, as in the previous transformer stack.

## Proof scope

The [conversion proofs](../NixLean/Proofs/EvalState.lean) quantify over
arbitrary state, error and result types at universe zero.

* `prior` targets `ExceptT ε (StateT σ IO)`. Its two inverse laws identify
  every action in either representation with exactly one in the other.
* Conversion preserves return, bind, map, throw, catch, get, set, modify,
  modifyGet and lifted IO. These equalities impose no purity or success
  premise.
* `run_world`, `bind_world`, `catch_world` and `lift_world` identify which
  token reaches each continuation or error path. `lift_bind` proves that
  lifting two dependent IO actions together or separately gives exactly
  the same evaluator action. `lift_error` covers an arbitrary host failure
  under a language handler.
* [`runWith_prior`](../NixLean/Proofs/InterpreterControl.lean) rewrites the
  actual interpreter entry point as a composition in the prior stack.
  The three converted subactions install globals, evaluate the expression
  and observe the value. The equality includes the observation's diagnostic
  or string, statistics, heap size and the complete outer IO action.

The last theorem uses the same subactions on both sides. A full comparison
of two independently compiled evaluators, system IO contracts and the
correctness of the Lean compiler remain outside these proofs.

## World token discipline

The representation follows the pinned Lean [EST definition](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/System/ST.lean).
The token arrives from the caller. Each path passes it to one action or
returns it immediately. When an action returns, only its successor token
continues. No primitive constructs, tests or retains a token for later use.
Keep that argument last, as in EST. In particular, never close over a token
in a suspended computation or store it in the heap.

Lean's types permit arbitrary functions of this shape. The conversion
theorems preserve supplied actions, including any defects in how those
actions use their inputs. Review every new primitive for linear token use.
The compiler erases the token in native code. Correct lowering and the
runtime's preservation of effect order are trusted. Recheck the generated
code and native IO tests after any toolchain update. See the
[trust boundary](../TRUSTED_COMPUTING_BASE.md).

## Check the representation

```sh
lake build nixlean NixLean.Proofs.InterpreterControl
lake env lean -DwarningAsError=true Tests/EvalStateAudit.lean
lake env lean -DwarningAsError=true --run Tests/Runtime.lean
python3 scripts/audit.py
```

[Kernel examples](../Tests/EvalStateAudit.lean) check mutation and recovery.
The [runtime test](../Tests/Runtime.lean) obtains two successive inputs
from the same lifted action across a real heap allocation. It checks for
7 and 8 in order, then reads 9 from the source. It also checks IO events
across a caught language diagnostic and an uncaught host failure.

To repeat the native check on the tested Darwin build, reuse the release
objects for the executable's dependencies and omit its main module.

```sh
lake env lean -DwarningAsError=true -c .lake/rt.c Tests/Runtime.lean
grep -E '/build/ir/(NixLean|Hash)/' .lake/build/bin/nixlean.rsp > .lake/rt-objects.rsp
lake env leanc -O3 -DNDEBUG -o .lake/rt .lake/rt.c @.lake/rt-objects.rsp
.lake/rt
```

## Emitted code

With the pinned Lean 4.35.0 release build on arm64 Darwin, inspect
`lp_nixlean_NixLean_Runtime_getCell` in
`.lake/build/ir/NixLean/Runtime/Types.c` and the matching binary symbol.

```sh
objdump -d --disassemble-symbols=_lp_nixlean_NixLean_Runtime_getCell .lake/build/bin/nixlean
objdump -d --disassemble-symbols=_l___private_Tests_Runtime_0__checkEffects .lake/rt
```

For a valid heap address, the generated C at `31593db` constructed
`Except.ok`, a pair and an IO result. The linked binary requested 16, 24
and 16 bytes from `lean_alloc_small_object_core` along this path. The
combined representation constructed one two-field success and requested
24 bytes. The invalid-address branch still constructs the diagnostic.
In the native IO test the first reference read and update precede
`Runtime.ready`, with the second read and update before `Runtime.getCell`.

These are static observations at specific call sites. They give no
execution count, allocation total or timing estimate. Inlining, reuse and
the consumer's control flow can change the cost elsewhere.
