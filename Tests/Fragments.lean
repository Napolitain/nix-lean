import NixLean.Syntax.Fragments
import NixLean.Syntax.Lexer

/-! The lexer and the parser copy whole runs of string contents. Compare them
    with definitions that handle one character at a time. -/
open NixLean NixLean.Parser

private def stripReference (parts : Array Part) : Array Part := Id.run do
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
      for c in s do
        if c == '\n' then
          dropping := true
          afterLF := true
          remaining := margin
        else if c == ' ' && dropping then
          if remaining > 0 then
            remaining := remaining - 1
            continue
        else
          dropping := false
          afterLF := false
        out := out.push c
      if i+1 == parts.size && afterLF then
        out := (out.dropEndWhile (· == ' ')).toString
      if !out.isEmpty then result := result.push (.text out false)
  return result

private def show' (parts : Array Part) : List (Option (String × Bool)) :=
  parts.toList.map fun
    | .text s escape => some (s, escape)
    | .hole _ => none

/-- Every sequence of up to `n` items. -/
private def sequences (items : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: items.flatMap fun x => (sequences items n).map (x :: ·)

private def checkStrip (parts : Array Part) : IO Unit := do
  let expected := show' (stripReference parts)
  let got := show' (stripIndent parts)
  unless expected == got do
    throw (IO.userError s!"indentation of {repr (show' parts)}\nexpected {repr expected}\ngot {repr got}")

/-- Source text and the value it stands for. -/
private def pieces : List (String × String) :=
  [("a", "a"), ("é", "é"), ("\n", "\n"), ("\r", "\n"), ("\r\n", "\n"), ("$", "$"), ("$$", "$$"), ("{", "{"),
   ("\\n", "\n"), ("\\\"", "\""), ("\\$", "$"), ("\\\r", "\r"), ("\\é", "é"), ("''", "''")]

private def checkQuoted (items : List (String × String)) : IO Bool := do
  let raw := String.join (items.map Prod.fst)
  -- An unescaped hole ends the literal, and a line break may span two pieces.
  let ambiguous := (raw.splitOn "${").length > 1 ||
    (items.zip (items.drop 1)).any fun (x, y) => x.1 == "\r" && y.1.startsWith "\n"
  if raw.isEmpty || ambiguous then return false
  let expected := String.join (items.map Prod.snd)
  match Lexer.lex ("\"" ++ raw ++ "\"") with
  | .ok tokens => match tokens.toList.map Token.kind with
    | [.symbol "\"", .fragment got, .symbol "\"", .eof] => if got == expected then return true
    | _ => pure ()
  | .error _ => pure ()
  throw (IO.userError s!"quoted string {repr raw}, expected {repr expected}")

def main : IO UInt32 := do
  let mut quoted := 0
  for items in sequences pieces 4 do
    if ← checkQuoted items then quoted := quoted + 1
  let mut stripped := 0
  -- One token with every short text, then several tokens with fewer texts.
  for chars in sequences [' ', '\n', 'x', 'é', '\t'] 7 do
    checkStrip #[.text (String.ofList chars) false]
    stripped := stripped + 1
  let texts := ["", " ", "  ", "\n", "\n  ", "\n   x", "  x\n ", " x", "x ", "\n\n", "x\n  y\n   "]
  let parts := .hole (.int 1) :: texts.flatMap fun s => [Part.text s false, .text s true]
  for list in sequences parts 3 do
    checkStrip list.toArray
    stripped := stripped + 1
  unless quoted > 10000 && stripped > 100000 do throw (IO.userError "too few cases")
  IO.println s!"quoted={quoted} indented={stripped}"
  return 0
