import NixLean.Builtins
import NixLean.Syntax.AST

namespace NixLean.Parser

/-- Only relative symbol IDs affect the order of recursive binding slots.
    The public AST keeps textual names for lookup and diagnostics. -/
abbrev Symbols := Std.HashMap String Nat

def Symbols.intern (ids : Symbols) (name : String) : Symbols :=
  ids.insertIfNew name ids.size

/-- StaticEvalSymbols in Nix 2.35.6, in allocation order (eval.hh). -/
private def staticNames : List String := [
  "<with>", "outPath", "drvPath", "type", "meta", "name", "value", "system",
  "__overrides", "outputs", "outputName", "__ignoreNulls", "file", "line",
  "column", "__functor", "__toString", "right", "wrong", "__structuredAttrs",
  "__json", "allowedReferences", "allowedRequisites", "disallowedReferences",
  "disallowedRequisites", "maxSize", "maxClosureSize", "builder", "args",
  "__contentAddressed", "__impure", "outputHash", "outputHashAlgo",
  "outputHashMode", "recurseForDerivations", "description", "self", "",
  "startSet", "operator", "key", "path", "prefix", "outputSpecified",
  "__sub", "__lessThan", "__mul", "__div", "or", "__findFile", "__nixPath", "body"
]

/-- Initial order for a fresh pure evaluator. createBaseEnv registers
    lexical names before their builtins attributes. The internal fetch
    primop reserves an ID without adding a user-accessible builtin.
    Parsing primops/derivation.nix then introduces six more identifiers. -/
def initialSymbols : Symbols := Id.run do
  let mut ids := staticNames.foldl Symbols.intern {}
  for entry in Runtime.catalogue do
    ids := (ids.intern entry.globalName).intern entry.name
    if entry.name == "fetchTree" then ids := ids.intern "fetchFinalTree"
  for name in ["strict", "drvAttrs", "commonAttrs", "outputsList", "x", "outputToAttrListElement"] do
    ids := ids.intern name
  return ids

def Symbols.rank (ids : Symbols) (name : String) : Nat := ids.getD name ids.size

end NixLean.Parser
