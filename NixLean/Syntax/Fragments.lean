import NixLean.Syntax.AST
import NixLean.Syntax.Scan

namespace NixLean.Parser

inductive Part where
  | text (s : String) (isEscape : Bool)
  | hole (e : Expr)

/-- Only a line containing content participates in the minimum indent.
    Interpolations and escape sequences also count as content. -/
def indentation (parts : Array Part) : Nat := Id.run do
  let mut smallest := none
  let mut atStart := true
  let mut spaces := 0
  for part in parts do
    if let .text s false := part then
      for c in s do
        if c == '\n' then
          atStart := true
          spaces := 0
        else if atStart then
          if c == ' ' then
            spaces := spaces + 1
          else
            smallest := some (min (smallest.getD spaces) spaces)
            atStart := false
    else if atStart then
      smallest := some (min (smallest.getD spaces) spaces)
      atStart := false
  return smallest.getD spaces

/-- Remove indentation without inspecting the runtime contents of a hole.
    `Tests/Fragments.lean` has a version that handles one character at a time. -/
def stripIndent (parts : Array Part) : Array Part := Id.run do
  let margin := indentation parts
  let mut result := #[]
  let mut dropping := true
  let mut remaining := margin
  for h : i in [:parts.size] do
    let part := parts[i]
    match part with
    | .hole _ =>
      dropping := false
      result := result.push part
    | .text s _ =>
      let mut out := ""
      let mut afterLF := false
      let mut j := 0
      -- Each round copies one line without its margin.
      for _ in [0:s.utf8ByteSize] do
        if j ≥ s.utf8ByteSize then break
        let content := if dropping then Lexer.Scan.skip s j (· == ' ') else j
        let dropped := if dropping then min remaining (content - j) else 0
        remaining := remaining - dropped
        let lineEnd := Lexer.Scan.skip s content (· != '\n')
        let stop := if lineEnd < s.utf8ByteSize then lineEnd + 1 else lineEnd
        if lineEnd < s.utf8ByteSize then
          dropping := true
          afterLF := true
          remaining := margin
        else if content < s.utf8ByteSize then
          dropping := false
          afterLF := false
        let line := String.Pos.Raw.extract s ⟨j + dropped⟩ ⟨stop⟩
        out := if out.isEmpty then line else out ++ line
        j := stop
      if i+1 == parts.size && afterLF then
        out := (out.dropEndWhile (· == ' ')).toString
      if !out.isEmpty then result := result.push (.text out false)
  return result

/-- In an indented string Nix preserves the nonempty token boundaries
    after removing indentation. Exactly one literal node (including one
    inside an interpolation) is static. This affects dynamic keys in let
    bindings and inherit, even when every token is literal text. -/
private def indentedString (parts : Array Part) : Expr :=
  let nodes := (stripIndent parts).toList.map fun
    | .text text _ => Expr.str text
    | .hole e => e
  match nodes with
  | [] => .str ""
  | [e] => match e.unloc with
    | .str text => .str text
    | _ => .interpolate nodes
  | _ => .interpolate nodes

/-- A quoted interpolation still coerces its argument, even when it is
    the only part in the string. Paths always keep a distinct node. -/
def fragments (parts : Array Part) (indented isPath : Bool) : Expr := Id.run do
  if indented then return indentedString parts
  let mut nodes := #[]
  let mut text := ""
  for part in parts do
    match part with
    | .text s _ => text := text ++ s
    | .hole e =>
      unless text.isEmpty do nodes := nodes.push (.str text)
      nodes := nodes.push e
      text := ""
  if nodes.isEmpty && !isPath then return .str text
  unless text.isEmpty do nodes := nodes.push (.str text)
  return if isPath then .path nodes.toList else .interpolate nodes.toList

end NixLean.Parser
