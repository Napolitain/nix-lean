import NixLean.VM.Bytecode
import NixLean.Compiler.Optimizer

namespace NixLean.Compiler
open Core VM

/-- The nearest binder wins. The resulting level indexes slots numbered
    from the outermost scope, so a new binder only appends one element. -/
def resolve (name : String) : List String → Option Nat
  | [] => none
  | x :: xs => if name == x then some xs.length else resolve name xs

/-- Continuation-passing emission avoids a quadratic append on long programs.
    Unbound names become failing instructions, preserving errors under
    branches and delayed bindings even for open core terms. -/
def emit : Term → List String → Code → Code
  | .literal v, _, next => .push v next
  | .fail err, _, _ => .fail err
  | .var p x, scope, next =>
    match resolve x scope with
    | some i => .load i next
    | none => .fail ⟨"undefined", s!"undefined variable '{x}'", p⟩
  | .unary p op arg, scope, next =>
    emit arg scope (.unary p op next)
  | .binary p op lhs rhs, scope, next =>
    emit lhs scope (emit rhs scope (.binary p op next))
  | .branch p cond yes no, scope, next =>
    emit cond scope (.branch p (emit yes scope .halt) (emit no scope .halt) next)
  | .let1 x rhs body, scope, next =>
    .bind (emit rhs scope .halt) (emit body (x :: scope) .halt) next

def compile (term : Term) (opts : Optimizations) : Code :=
  let t := if opts.foldConstants || opts.pruneBranches then optimize opts term else term
  emit t [] .halt

end NixLean.Compiler
