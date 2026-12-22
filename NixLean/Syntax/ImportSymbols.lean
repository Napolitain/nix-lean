import NixLean.Syntax.Symbols

namespace NixLean.Parser

/-- A direct parse owns the whole table. A staged import borrows the
    inherited table and owns only the names introduced by this file.
    Their positions in `added` are their local IDs. -/
structure SymbolView where
  ids : Symbols := {}
  inherited : Option Symbols := none
  added : Array String := #[]
  /-- Leave recursive groups and patterns in source order. `settle` orders
      them once the table of the importer is known. -/
  deferred : Bool := false

namespace SymbolView

def intern (v : SymbolView) (name : String) : SymbolView :=
  match v.inherited with
  | none => { v with ids := v.ids.intern name }
  | some base =>
    if base.contains name || v.ids.contains name then v
    else { v with ids := v.ids.intern name, added := v.added.push name }

def size (v : SymbolView) : Nat :=
  match v.inherited with
  | none => v.ids.size
  | some base => base.size + v.ids.size

/-- Absent names, including the sentinel used to sort dynamic keys, have
    rank equal to the combined table size. -/
def rank (v : SymbolView) (name : String) : Nat :=
  match v.inherited with
  | none => v.ids.rank name
  | some base =>
    match base[name]? with
    | some i => i
    | none => base.size + v.ids.rank name

end SymbolView

/-- Replay the fresh names only once the parser has released its reference
    to the old table. In particular no hash iteration order enters the IDs. -/
def Symbols.commit (base : Symbols) (added : Array String) : Symbols :=
  added.foldl Symbols.intern base

end NixLean.Parser
