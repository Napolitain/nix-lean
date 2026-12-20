import NixLean.Syntax.AST

namespace NixLean.Parser

/-- Only fields after the first get an implicit, non-recursive set. -/
def dotted (p : Pos) (headKey : Key Expr) (rest : List (Key Expr)) (rhs : Expr) : Binding Expr :=
  let nested := rest.foldr (fun k e => .loc p (.attrs false [.assign k e])) rhs
  .assign headKey nested

private def names : Binding Expr → List String
  | .assign (.named x) _ | .inheritName x => [x]
  | .inheritFrom _ xs => xs
  | .assign (.dynamic _) _ => []

private def fields : Binding Expr → Option (List (Binding Expr))
  | .assign (.named _) e => match e.unloc with
    | .attrs _ bs => some bs
    | _ => none
  | _ => none

/-- Combine definitions that share a static key, preserving the first
    set's rec flag. Group all contributions before descending to avoid
    repeatedly rebuilding a large prefix for sibling dotted definitions.
    Dynamic keys are left in order for the evaluator. -/
def mergeBindings (depth : Nat) (bs : Array (Pos × Binding Expr)) :
    Except Diagnostic (List (Binding Expr)) := do
  match depth with
  | 0 => throw ⟨"resource", "too many nested attribute definitions", (bs[0]?.map Prod.fst).getD {}⟩
  | d+1 =>
    let mut seen : Std.HashMap String (Pos × Bool) := {}
    let mut more : Std.HashMap String (List (Pos × List (Binding Expr))) := {}
    let mut unique := #[]
    for (p, b) in bs do
      let mut merged := false
      for name in names b do
        if let some (prev, isSet) := seen[name]? then
          let some other := fields b | throw ⟨"duplicate", s!"attribute '{name}' already defined at {prev}", p⟩
          unless isSet do throw ⟨"duplicate", s!"attribute '{name}' already defined at {prev}", p⟩
          more := more.insert name ((p, other) :: more.getD name [])
          merged := true
        else
          seen := seen.insert name (p, (fields b).isSome)
      unless merged do unique := unique.push b
    if more.isEmpty then return unique.toList
    let mut result := #[]
    for b in unique do
      if let .assign (.named x) rhs := b then
        if let some groups := more[x]? then
          if let .attrs r original := rhs.unloc then
            let mut children := original.toArray.map (rhs.pos, ·)
            for (p, group) in groups.reverse do
              for child in group do children := children.push (p, child)
            let nested ← mergeBindings d children
            result := result.push (.assign (.named x) (.loc rhs.pos (.attrs r nested)))
            continue
      result := result.push b
    return result.toList

end NixLean.Parser
