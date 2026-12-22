import NixLean.Syntax.ImportSymbols

namespace NixLean.Parser

def atKey (p : Pos) (key : Key Expr) (sites : FieldSites := {}) : FieldSites :=
  if p.source == "<expr>" then sites else
  match key with
  | .named name => { sites with named := sites.named.insertIfNew name p }
  | .dynamic _ => { sites with dynamic := p :: sites.dynamic }

/-- Only fields after the first get an implicit, non-recursive set. -/
def dotted (p : Pos) (headKey : Key Expr) (rest : List (Key Expr)) (rhs : Expr) : Binding Expr :=
  let nested := rest.foldr (fun k e => .loc p (.attrs false [.assign k e] (atKey p k))) rhs
  .assign headKey nested

private def names : Binding Expr → List String
  | .assign (.named x) _ | .inheritName x => [x]
  | .inheritFrom _ xs => xs
  | .assign (.dynamic _) _ => []

private def fields : Binding Expr → Option (List (Binding Expr) × FieldSites × Bool)
  | .assign (.named _) e => match e.unloc with
    | .attrs r bs sites => some (bs, sites, r)
    | _ => none
  | _ => none

/-- A grouped inherit-from keeps one shared source. Install the group at
    its last symbol, delaying direct aliases of *earlier* names with it.
    Such aliases see their target in the first ordering and follow it even
    on a tie after the second stable sort. An alias of a *later* name
    stays in place, so it still precedes that name. Each alias has at most
    one target, and delays propagate through chains in a single pass. -/
private def groupAliases (ids : SymbolView) (ordered : List (Nat × Binding Expr)) :
    List (Nat × Binding Expr) := Id.run do
  let mut delayed : Std.HashMap String Nat := {}
  let mut result := #[]
  for (r, b) in ordered do
    let mut slot := r
    match b with
    | .inheritFrom _ xs =>
      slot := xs.foldl (fun last x => max last (ids.rank x)) r
      for x in xs do delayed := delayed.insert x slot
    | .assign (.named x) e =>
      if let .var y := e.unloc then
        if ids.rank y < r then
          slot := max r (delayed.getD y r)
          if slot > r then delayed := delayed.insert x slot
    | _ => pure ()
    result := result.push (slot, b)
  return result.toList.mergeSort (·.1 ≤ ·.1)

/-- Reorder only the finished recursive group. Stable sorting keeps the
    evaluation order of dynamic keys. -/
def orderBindings (ids : SymbolView) (recursive : Bool) (bs : List (Binding Expr)) :
    List (Binding Expr) := Id.run do
  unless recursive && !ids.deferred do return bs
  let rank (b : Binding Expr) := match b with
    | .assign (.named x) _ | .inheritName x => ids.rank x
    | .inheritFrom _ xs => xs.foldl (fun r x => min r (ids.rank x)) ids.size
    | .assign (.dynamic _) _ => ids.size
  let ordered := (bs.map (fun b => (rank b, b))).mergeSort (·.1 ≤ ·.1)
  if bs.any (fun b => b matches .inheritFrom _ (_ :: _ :: _)) then
    return (groupAliases ids ordered).map Prod.snd
  return ordered.map Prod.snd

/-- Combine definitions that share a static key, preserving the first
    set's rec flag. Group all contributions before descending to avoid
    repeatedly rebuilding a large prefix for sibling dotted definitions.
    Dynamic keys are left in order for the evaluator. -/
def mergeBindings (ids : SymbolView) (recursive : Bool) (depth : Nat)
    (bs : Array (Pos × Binding Expr)) :
    Except Diagnostic (List (Binding Expr)) := do
  match depth with
  | 0 => throw ⟨"resource", "too many nested attribute definitions", (bs[0]?.map Prod.fst).getD {}⟩
  | d+1 =>
    let mut seen : Std.HashMap String (Pos × Bool) := {}
    let mut more : Std.HashMap String (List (Pos × List (Binding Expr) × FieldSites × Bool)) := {}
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
    if more.isEmpty then return orderBindings ids recursive unique.toList
    let mut result := #[]
    for b in unique do
      if let .assign (.named x) rhs := b then
        if let some groups := more[x]? then
          if let .attrs r original originalSites := rhs.unloc then
            -- Definitions of a recursive set are merged in their final order.
            if ids.deferred && (r || groups.any (·.2.2.2)) then
              throw ⟨"deferred", "merged recursive sets need the symbol table", rhs.pos⟩
            let mut children := original.toArray.map (rhs.pos, ·)
            let mut sites := originalSites
            for (p, group, extra, _) in groups.reverse do
              sites := ⟨extra.named ∪ sites.named, sites.dynamic ++ extra.dynamic⟩
              for child in group do children := children.push (p, child)
            let nested ← mergeBindings ids r d children
            result := result.push (.assign (.named x) (.loc rhs.pos (.attrs r nested sites)))
            continue
      result := result.push b
    return orderBindings ids recursive result.toList

end NixLean.Parser
