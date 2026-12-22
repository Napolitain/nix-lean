import NixLean.Syntax.Bindings

/-! The parser orders the names of recursive sets, `let` groups and patterns by
    their position in the symbol table of the whole evaluation. A file parsed
    ahead of its import does not know that table yet. -/
namespace NixLean.Parser

private def ascending (ids : SymbolView) : Nat → List (Binding Expr) → Bool
  | _, [] => true
  | low, .assign (.named x) _ :: rest | low, .inheritName x :: rest
  | low, .inheritFrom _ [x] :: rest => let r := ids.rank x; low ≤ r && ascending ids r rest
  | _, _ => false

/-- `none` means that nothing changes, so unchanged parts stay shared. -/
@[inline] private def both (x : Option α) (y : Option β) (a : α) (b : β) (f : α → β → γ) : Option γ :=
  match x, y with
  | none, none => none
  | _, _ => some (f (x.getD a) (y.getD b))

@[specialize] private def each (f : α → Option α) : List α → Option (List α)
  | [] => none
  | x :: xs => both (f x) (each f xs) x xs (· :: ·)

/-- Put a tree from `parseDeferred` into the order of the given table. -/
partial def settle? (ids : SymbolView) (e : Expr) : Option Expr :=
  let go := settle? ids
  let key : Key Expr → Option (Key Expr)
    | .named _ => none
    | .dynamic e => (go e).map .dynamic
  let binding : Binding Expr → Option (Binding Expr)
    | .assign k e => both (key k) (go e) k e .assign
    | .inheritName _ => none
    | .inheritFrom e names => (go e).map (.inheritFrom · names)
  let group (recursive : Bool) (bs : List (Binding Expr)) : Option (List (Binding Expr)) :=
    let inner := each binding bs
    if !recursive || ascending ids 0 bs then inner
    else some (orderBindings ids true (inner.getD bs))
  match e with
  | .loc p e => (go e).map (.loc p)
  | .int _ | .float _ | .str _ | .homePath _ | .var _ => none
  | .interpolate xs => (each go xs).map .interpolate
  | .path xs => (each go xs).map .path
  | .list xs => (each go xs).map .list
  | .attrs r bs sites => (group r bs).map (.attrs r · sites)
  | .letIn bs body => both (group true bs) (go body) bs body .letIn
  | .lambda param body =>
    let param' : Option (Param Expr) := match param with
      | .simple _ => none
      | .pattern fields ellipsis aliasName positions =>
        let inner := each (fun (x, alt) => match alt with
          | none => none
          | some e => (go e).map fun e => (x, some e)) fields
        let rec sorted : Nat → List (String × Option Expr) → Bool
          | _, [] => true
          | low, (x, _) :: rest => let r := ids.rank x; low ≤ r && sorted r rest
        if sorted 0 fields then inner.map (.pattern · ellipsis aliasName positions)
        else some (.pattern ((inner.getD fields).mergeSort fun a b => ids.rank a.1 ≤ ids.rank b.1)
          ellipsis aliasName positions)
    both param' (go body) param body .lambda
  | .app f a => both (go f) (go a) f a .app
  | .select base keys alt =>
    let alt' := alt.bind fun e => (go e).map some
    match go base, each key keys, alt' with
    | none, none, none => none
    | b, k, a => some (.select (b.getD base) (k.getD keys) (a.getD alt))
  | .hasAttr base keys => both (go base) (each key keys) base keys .hasAttr
  | .withIn a b => both (go a) (go b) a b .withIn
  | .assertIn a b => both (go a) (go b) a b .assertIn
  | .ifThenElse c a b =>
    match go c, go a, go b with
    | none, none, none => none
    | c', a', b' => some (.ifThenElse (c'.getD c) (a'.getD a) (b'.getD b))
  | .binary op a b => both (go a) (go b) a b (.binary op)
  | .unary op a => (go a).map (.unary op)

def settle (ids : Symbols) (e : Expr) : Expr := (settle? {ids} e).getD e

end NixLean.Parser
