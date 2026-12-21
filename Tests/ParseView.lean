import NixLean.Syntax.Parser
import NixLean.Eval.Resolve

/-! Test-only observation of the parser tree. Mirrors the public display
    conventions of Nix 2.35.6's src/libexpr/nixexpr.cc and parser.y.
    No expression is evaluated. -/
open NixLean

namespace ParseView

private def quoteText (s : String) : String :=
  let s := (s.replace "\\" "\\\\").replace "\"" "\\\""
  let s := ((s.replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t"
  "\"" ++ s.replace "${" "\\${" ++ "\""

private def identifier (name : String) : String := Id.run do
  let c :: rest := name.toList | return quoteText name
  if (c.isAlpha || c == '_') &&
      rest.all (fun r => r.isAlphanum || r == '-' || r == '_' || r == '\'') &&
      !["if", "then", "else", "assert", "with", "let", "in", "rec", "inherit"].contains name then
    return name
  return quoteText name

/-- Nix groups the left spine of an application, including an operator
    that parser.y desugars to a call. Keep arguments in reverse order. -/
private inductive View where
  | text (s : String)
  | call (fn : String) (args : List String)

private def View.out : View → String
  | .text s => s
  | .call fn args => "(" ++ String.intercalate " " (fn :: args.reverse) ++ ")"

private def View.apply (v : View) (arg : String) : View :=
  match v with
  | .text fn => .call fn [arg]
  | .call fn args => .call fn (arg :: args)

private def binary (op : BinOp) (a b : String) : View :=
  let inf := fun op => View.text ("(" ++ a ++ " " ++ op ++ " " ++ b ++ ")")
  let le := fun x y => View.text ("(! (__lessThan " ++ y ++ " " ++ x ++ "))")
  match op with
  | .sub => .call "__sub" [b, a]
  | .mul => .call "__mul" [b, a]
  | .div => .call "__div" [b, a]
  | .lt => .call "__lessThan" [b, a]
  | .gt => .call "__lessThan" [a, b]
  | .le => le a b
  | .ge => le b a
  | .add => inf "+"
  | .eq => inf "=="
  | .ne => inf "!="
  | .and => inf "&&"
  | .or => inf "||"
  | .impl => inf "->"
  | .update => inf "//"
  | .concat => inf "++"

private abbrev Child := Expr → Except String String

private def key (go : Child) : Key Expr → Except String String
  | .named name => pure (identifier name)
  | .dynamic e => do return "\"${" ++ (← go e) ++ "}\""

private def keys (go : Child) (ks : List (Key Expr)) : Except String String := do
  return String.intercalate "." (← ks.mapM (key go))

private def names (xs : List String) : String :=
  String.intercalate " " ((xs.mergeSort (· ≤ ·)).map identifier)

private def bindings (go : Child) (bs : List (Binding Expr)) : Except String String := do
  let mut bare := []
  let mut groups : List (Pos × String) := []
  let mut fixed : List (String × String) := []
  let mut dynamic := #[]
  for b in bs do
    match b with
    | .inheritName n => bare := n :: bare
    | .inheritFrom src ns =>
      if ns.isEmpty then continue
      groups := (src.pos, "inherit (" ++ (← go src) ++ ") " ++ names ns ++ "; ") :: groups
    | .assign (.named n) rhs => fixed := (n, identifier n ++ " = " ++ (← go rhs) ++ "; ") :: fixed
    | .assign (.dynamic e) rhs =>
      dynamic := dynamic.push ((← key go (.dynamic e)) ++ " = " ++ (← go rhs) ++ "; ")
  -- Recursive groups use symbol order internally. Nix shows inherit-from
  -- groups by source displacement, and plain attributes by name.
  groups := groups.mergeSort fun (p, _) (q, _) =>
      p.line < q.line || (p.line == q.line && p.column ≤ q.column)
  fixed := fixed.mergeSort (fun a b => a.1 ≤ b.1)
  let first := if bare.isEmpty then "" else "inherit " ++ names bare ++ "; "
  return first ++ String.join (groups.map Prod.snd) ++ String.join (fixed.map Prod.snd)
    ++ String.join dynamic.toList

private def parameter (go : Child) : Param Expr → Except String String
  | .simple n => pure (identifier n)
  | .pattern fs ellipsis aliasName _ => do
    let mut fields := #[]
    for (name, value) in fs.mergeSort (fun a b => a.1 ≤ b.1) do
      let extra ← match value with
        | none => pure ""
        | some e => do pure (" ? " ++ (← go e))
      fields := fields.push (identifier name ++ extra)
    if ellipsis then fields := fields.push "..."
    let alias := aliasName.map (fun n => " @ " ++ identifier n) |>.getD ""
    return "{ " ++ String.intercalate ", " fields.toList ++ " }" ++ alias

private def concat (parts : List String) : String := "(" ++ String.intercalate " + " parts ++ ")"

private def path (go : Child) (dir : String) (parts : List Expr) : Except String String := do
  let head :: tail := parts | throw "missing initial path segment"
  let (s, home) ← match head with
    | .str text => pure (text, false)
    | .homePath text => pure (text, true)
    | _ => throw "unknown initial path segment"
  -- The lexer may keep a continuation beginning at a doubled slash in
  -- the first fragment. Upstream displays it as a separate string node.
  let (initial, extra) ← match s.splitOn "//" with
    | [a] => pure (a, [])
    | [a, b] => pure (a ++ "/", [quoteText ("/" ++ b)])
    | _ => throw "ambiguous initial path segment"
  let first := if home then initial else
    Runtime.normalize dir initial ++ (if initial != "/" && initial.endsWith "/" then "/" else "")
  if tail.isEmpty then return first
  return concat (first :: (extra ++ (← tail.mapM go)))

private def render (dir : String) : Nat → Expr → Except String View
  | 0, _ => throw "AST display depth exceeded"
  | depth + 1, expr => do
    let go := fun e => (render dir depth e).map View.out
    match expr.unloc with
    | .loc .. => throw "unexpected nested location"
    | .int n => return .text (toString n)
    | .float n => return .text (Decimal.display n)
    | .str s => return .text (quoteText s)
    | .interpolate parts => return .text (concat (← parts.mapM go))
    | .path parts => return .text (← path go dir parts)
    | .homePath s => return .text s
    | .var n => return .text (identifier n)
    | .list xs =>
      let fields ← xs.mapM fun x => do pure ("(" ++ (← go x) ++ ") ")
      return .text ("[ " ++ String.join fields ++ "]")
    | .attrs recursive bs _ =>
      return .text ((if recursive then "rec " else "") ++ "{ " ++ (← bindings go bs) ++ "}")
    | .letIn bs body => return .text ("(let " ++ (← bindings go bs) ++ "in " ++ (← go body) ++ ")")
    | .lambda param body =>
      return .text ("(" ++ (← parameter go param) ++ ": " ++ (← go body) ++ ")")
    | .app fn arg =>
      let stem ← render dir depth fn
      if let .var "or" := arg.unloc then return .call stem.out ["or"]
      return stem.apply (← go arg)
    | .select base ks fallback =>
      let mut s := "(" ++ (← go base) ++ ")." ++ (← keys go ks)
      if let some other := fallback then s := s ++ " or (" ++ (← go other) ++ ")"
      return .text s
    | .hasAttr base ks => return .text ("((" ++ (← go base) ++ ") ? " ++ (← keys go ks) ++ ")")
    | .withIn attrs body => return .text ("(with " ++ (← go attrs) ++ "; " ++ (← go body) ++ ")")
    | .assertIn cond body => return .text ("assert " ++ (← go cond) ++ "; " ++ (← go body))
    | .ifThenElse c t f =>
      return .text ("(if " ++ (← go c) ++ " then " ++ (← go t) ++ " else " ++ (← go f) ++ ")")
    | .binary op lhs rhs => return binary op (← go lhs) (← go rhs)
    | .unary .neg arg => return .call "__sub" [← go arg, "0"]
    | .unary .not arg => return .text ("(! " ++ (← go arg) ++ ")")

def observe (input dir home : String) : Except Diagnostic String := do
  let (e, _) ← parseWithHome input "<expr>" Parser.impureSymbols (some home)
  Runtime.validateScoped e Runtime.hostNames
  match render dir 1024 e with
  | .error msg => throw ⟨"unsupported", msg, e.pos⟩
  | .ok result => return result.out

end ParseView

def main (args : List String) : IO UInt32 := do
  let "--expr" :: inputs := args | do
    IO.eprintln "usage: parse-view --expr EXPRESSION..."
    return 2
  let some home ← IO.getEnv "HOME" | return 2
  let dir := (← IO.currentDir).toString
  if inputs.isEmpty || !home.startsWith "/" then return 2
  for input in inputs do
    if input.utf8ByteSize > 65536 then
      IO.eprintln "parser display input exceeds 64 KiB"
      return 2
    match ParseView.observe input dir home with
    | .ok text => IO.println text
    | .error d =>
      IO.eprintln d
      return if d.category == "unsupported" || d.category == "resource" then 2 else 1
  return 0
