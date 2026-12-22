import NixLean.Syntax.Lexer
import NixLean.Syntax.Atom
import NixLean.Syntax.Bindings
import NixLean.Syntax.Fragments

namespace NixLean
namespace Parser

private structure Cursor where
  tokens : Array Token
  index : Nat := 0
  nesting : Nat := 0
  symbols : SymbolView
  home : Option String := none

private abbrev P := StateT Cursor (Except Diagnostic)

private def intern (name : String) : P Unit :=
  modify fun s => { s with symbols := s.symbols.intern name }

-- These cursor reads and updates occur repeatedly per token. Inlining
-- lets the compiler eliminate intermediate Except and state-pair values.
@[inline] private def tokenAt (s : Cursor) (offset : Nat) : Token :=
  s.tokens[s.index + offset]?.getD ⟨.eof, {}⟩

@[inline] private def peek (offset : Nat := 0) : P Token := do
  return tokenAt (← get) offset

@[inline] private def current : P TokenKind := do return (← peek).kind

@[inline] private def advance : P Unit :=
  modify fun s => { s with index := s.index + 1 }

/-- The token count bounds all loops that consume at least one token per iteration. -/
@[inline] private def remaining : P Nat := do
  let s ← get
  return s.tokens.size - s.index

private def expectError (what : String) : P α := do
  let t ← peek
  throw ⟨"syntax", s!"expected {what}, found {t.kind.describe}", t.pos⟩

private def tooDeep : P α := do
  throw ⟨"resource", "expression nesting limit exceeded", (← peek).pos⟩

/-- Structural recursion bounds each grammar production. This additional
    budget bounds the shared call stack when productions are interleaved.
    Specialize on each recursive callback to avoid allocating a wrapper
    closure around a partially applied production. -/
@[specialize] private def nested (parser : P Expr) : P Expr := do
  let n := (← get).nesting
  if n ≥ 511 then return ← tooDeep
  modify fun s => { s with nesting := n+1 }
  let term ← parser
  modify fun s => { s with nesting := n }
  return term

@[inline] private def eat (name : String) : P Bool := do
  if (← current) == .symbol name then
    advance
    return true
  return false

@[inline] private def expect (name : String) : P Unit := do
  unless ← eat name do expectError s!"'{name}'"

private def identifier : P String := do
  let .ident x ← current | expectError "an identifier"
  advance
  return x

private def parts (sub : P Expr) (closing : TokenKind) (initial : Array Part := #[]) : P Expr := do
  let mut items := initial
  for _ in [:(← remaining)] do
    let token ← current
    if token == closing then
      advance
      return fragments items (closing == .symbol "''") (closing == .pathEnd)
    advance
    match token with
    | .fragment s => items := items.push (.text s false)
    | .escape s => items := items.push (.text s true)
    | .symbol "${" =>
      items := items.push (.hole (← sub))
      expect "}"
    | _ => return ← expectError closing.describe
  expectError closing.describe

private def staticKey (name : String) : P (Key Expr) := do
  intern name
  return .named name

private def key (sub : P Expr) : P (Key Expr) := do
  let token ← peek
  match token.kind with
  | .ident x => advance; staticKey x
  | .symbol "or" => advance; staticKey "or"
  | .symbol "\"" | .symbol "${" =>
    advance
    let e ← if token.kind == .symbol "\"" then
        pure (.loc token.pos (← parts sub (.symbol "\"")))
      else do
        let e ← sub
        expect "}"
        pure e
    match e.unloc with
    | .str text => staticKey text
    | _ => return .dynamic e
  | _ => expectError "an attribute name"

private def keyTail (sub : P Expr) : P (List (Key Expr)) := do
  let mut result := #[]
  for _ in [:(← remaining)] do
    unless ← eat "." do break
    result := result.push (← key sub)
  return result.toList

private def attrPath (sub : P Expr) : P (List (Key Expr)) := do
  return (← key sub) :: (← keyTail sub)

private def bindings (sub : P Expr) (closing : String) (recursive : Bool) :
    P (List (Binding Expr) × FieldSites) := do
  let mut sites : FieldSites := {}
  let mut bs : Array (Pos × Binding Expr) := #[]
  for _ in [:(← remaining)] do
    if ← eat closing then
      match mergeBindings (← get).symbols recursive 512 bs with
      | .error e => throw e
      | .ok result => return (result, { sites with dynamic := sites.dynamic.reverse })
    let p := (← peek).pos
    if ← eat "inherit" then
      let src ← if ← eat "(" then do
          let e ← sub
          expect ")"
          pure (some e)
        else pure none
      let mut names := #[]
      for _ in [:(← remaining)] do
        if (← current) == .symbol ";" then break
        let here := (← peek).pos
        let .named x ← key sub
          | throw ⟨"syntax", "dynamic attributes not allowed in inherit", here⟩
        sites := atKey here (.named x) sites
        if src.isSome then names := names.push x
        else bs := bs.push (here, .inheritName x)
      if let some e := src then
        bs := bs.push (p, .inheritFrom e names.toList)
    else
      let headKey ← key sub
      sites := atKey p headKey sites
      if closing == "in" then
        if let .dynamic _ := headKey then
          throw ⟨"syntax", "dynamic attributes not allowed in let", p⟩
      let tailKeys ← keyTail sub
      expect "="
      bs := bs.push (p, dotted p headKey tailKeys (← sub))
    expect ";"
  expectError s!"'{closing}'"

private def formals (sub : P Expr) (aliasBefore : Option String) : P (Param Expr) := do
  expect "{"
  let mut fields := #[]
  let mut positions : Positions := {}
  let mut seen : Std.HashSet String := {}
  let mut ellipsis := false
  for _ in [:(← remaining)] do
    if (← current) == .symbol "}" then break
    if ← eat "..." then
      ellipsis := true
      break
    let p := (← peek).pos
    let x ← identifier
    if seen.contains x then throw ⟨"duplicate", s!"duplicate formal argument '{x}'", p⟩
    seen := seen.insert x
    if p.source != "<expr>" then positions := positions.insert x p
    let val ← if ← eat "?" then do pure (some (← sub)) else pure none
    -- parser.y reduces a formal only after its default expression.
    intern x
    fields := fields.push (x, val)
    unless ← eat "," do break
  expect "}"
  let aliasPos := (← peek).pos
  let mut aliasName := aliasBefore
  if aliasName.isNone then
    if ← eat "@" then aliasName := some (← identifier)
  if let some id := aliasName then
    if seen.contains id then throw ⟨"duplicate", s!"duplicate formal argument '{id}'", aliasPos⟩
  let ids := (← get).symbols
  let ordered := if ids.deferred then fields.toList else
    fields.toList.mergeSort fun a b => ids.rank a.1 ≤ ids.rank b.1
  return .pattern ordered ellipsis aliasName positions

/-- Two tokens after the opening brace distinguish a pattern from a set
    without speculative parsing of default expressions. -/
private def startsPattern : P Bool := do
  let following := (← peek 2).kind
  match (← peek 1).kind with
  | .symbol "..." => return true
  | .symbol "}" => return following == .symbol ":" || following == .symbol "@"
  | .ident _ => return [.symbol "?", .symbol ",", .symbol "}"].contains following
  | _ => return false

@[inline] private def atomHead (k : TokenKind) : P (Option Atom.Head) := do
  let s ← get
  return Atom.classify k fun _ => (tokenAt s 1).kind

@[inline] private def startsAtom : P Bool := do
  return (← atomHead (← current)).isSome

private def literal (sub : P Expr) (t : Token) : P Expr := do
  let p := t.pos
  match t.kind with
  | .ident x =>
    if x != "__curPos" then intern x
    return .loc p (.var x)
  | .integer n => return .loc p (.int n)
  | .decimal n => return .loc p (.float n)
  | .uri s => return .loc p (.str s)
  | .searchPath key =>
    let lookup := Expr.loc p (.app (.loc p (.var "__findFile")) (.loc p (.var "__nixPath")))
    return .loc p (.app lookup (.loc p (.str key)))
  | .homePath s =>
    -- Nix resolves HPATH while parsing, even in an unused expression.
    -- Only the literal prefix expands. Interpolations remain ordinary thunks.
    let some home := (← get).home
      | throw ⟨"io", s!"the path '{s}' can not be resolved in pure mode", p⟩
    unless home.startsWith "/" && !home.contains '\x00' do
      throw ⟨"unsupported", "home-relative paths require an absolute HOME", p⟩
    let initial := home ++ (s.drop 1).toString
    if initial.utf8ByteSize > 16777216 then throw ⟨"resource", "home path exceeds 16 MiB", p⟩
    if (← current) == .pathEnd then
      if s.endsWith "/" then throw ⟨"syntax", "path has a trailing slash", p⟩
      if s.contains "//" then throw ⟨"syntax", "unexpected repeated slash in home path", p⟩
      advance
      return .loc p (.homePath initial)
    if s.contains "///" || (s.splitOn "//").length > 2 then
      throw ⟨"syntax", "unexpected repeated slash before path interpolation", p⟩
    -- Keep HPATH distinct from a normal literal. Its initial spelling
    -- must survive until the interpolated result is normalized.
    return .loc p (← parts sub .pathEnd #[.hole (.homePath initial)])
  | .pathStart s => return .loc p (← parts sub .pathEnd #[.text s false])
  | _ => expectError "an expression"

private def list (p : Pos) (selected : P Expr) : P Expr := do
  let mut items := #[]
  for _ in [:(← remaining)] do
    if ← eat "]" then return .loc p (.list items.toList)
    items := items.push (← selected)
  expectError "']'"

/-- Lists consist of selections, not applications. The second recursive call
    also encodes the tight binding of the selection fallback. -/
private def selection (sub : P Expr) : Nat → P Expr
  | 0 => tooDeep
  | n+1 => do
    let t ← peek
    let p := t.pos
    let some head ← atomHead t.kind | expectError "an expression"
    advance
    -- Construct the recursive element parser only after an opening '['.
    let e ← match head with
      | .list => list p (nested (selection sub n))
      | .literal => literal sub t
      | .string => do pure (.loc p (← parts sub t.kind))
      | .group => do
        let e ← sub
        expect ")"
        pure e
      | .attrs => do
        let (bs, sites) ← bindings sub "}" false
        pure (.loc p (.attrs false bs sites))
      | .recursive | .legacy => do
        expect "{"
        let (bs, sites) ← bindings sub "}" true
        let set := Expr.loc p (.attrs true bs sites)
        if let .legacy := head then pure (.loc p (.select set [.named "body"] none))
        else pure set
    if ← eat "." then
      let path ← attrPath sub
      let fallback ← if ← eat "or" then do pure (some (← nested (selection sub n))) else pure none
      return .loc p (.select e path fallback)
    -- Historical syntax for applying a function to the variable named or.
    let orPos := (← peek).pos
    if ← eat "or" then return .loc p (.app e (.loc orPos (.var "or")))
    return e

private def application (sub : P Expr) (depth : Nat) : P Expr := do
  let p := (← peek).pos
  let mut fn ← selection sub depth
  for _ in [:(← remaining)] do
    unless ← startsAtom do break
    fn := .loc p (.app fn (← selection sub depth))
  return fn

private inductive Assoc where
  | left | right | neither
  deriving BEq

private def infixInfo : TokenKind → Option (BinOp × Nat × Assoc)
  | .symbol "->" => some (.impl, 1, .right)
  | .symbol "||" => some (.or, 2, .left)
  | .symbol "&&" => some (.and, 3, .left)
  | .symbol "==" => some (.eq, 4, .neither)
  | .symbol "!=" => some (.ne, 4, .neither)
  | .symbol "<" => some (.lt, 5, .neither)
  | .symbol "<=" => some (.le, 5, .neither)
  | .symbol ">" => some (.gt, 5, .neither)
  | .symbol ">=" => some (.ge, 5, .neither)
  | .symbol "//" => some (.update, 6, .right)
  | .symbol "+" => some (.add, 8, .left)
  | .symbol "-" => some (.sub, 8, .left)
  | .symbol "*" => some (.mul, 9, .left)
  | .symbol "/" => some (.div, 9, .left)
  | .symbol "++" => some (.concat, 10, .right)
  | _ => none

/-- Precedence climbing. Logical negation sits below addition and above
    set update. Arithmetic negation binds more tightly than '?' at 11. -/
private def operators (sub : P Expr) : Nat → Nat → P Expr
  | 0, _ => tooDeep
  | n+1, minimum => do
    let p := (← peek).pos
    let mut lhs ← if ← eat "-" then do
        pure (.loc p (.unary .neg (← nested (operators sub n 12))))
      else if ← eat "!" then do
        pure (.loc p (.unary .not (← nested (operators sub n 7))))
      else application sub (n+1)
    for _ in [:(← remaining)] do
      let token ← peek
      if minimum ≤ 11 && token.kind == .symbol "?" then
        advance
        lhs := .loc token.pos (.hasAttr lhs (← attrPath sub))
        continue
      let some (op, prec, assoc) := infixInfo token.kind | break
      if prec < minimum then break
      advance
      let rhs ← nested (operators sub n (if assoc == .right then prec else prec+1))
      lhs := .loc token.pos (.binary op lhs rhs)
      if assoc == .neither then
        if let some (_, nextPrec, _) := infixInfo (← current) then
          if prec == nextPrec then
            throw ⟨"syntax", "non-associative operators require parentheses", (← peek).pos⟩
    return lhs

/-- Upstream reduces a simple parameter or a pattern alias after the
    body. A formal inside the pattern was already interned separately. -/
private def lambda (p : Pos) (param : Param Expr) (sub : P Expr) : P Expr := do
  let body ← sub
  match param with
  | .simple name | .pattern _ _ (some name) _ => intern name
  | _ => pure ()
  return .loc p (.lambda param body)

private def expression : Nat → P Expr
  | 0 => tooDeep
  | n+1 => do
    let t ← peek
    let sub := nested (expression n)
    match t.kind with
    | .ident x =>
      match (← peek 1).kind with
      | .symbol ":" =>
        advance
        advance
        return ← lambda t.pos (.simple x) sub
      | .symbol "@" =>
        advance
        advance
        let param ← formals sub (some x)
        expect ":"
        return ← lambda t.pos param sub
      | _ => pure ()
    | .symbol "{" =>
      if ← startsPattern then
        let param ← formals sub none
        expect ":"
        return ← lambda t.pos param sub
    | .symbol "assert" | .symbol "with" =>
      advance
      let e ← sub
      expect ";"
      let body ← sub
      return .loc t.pos (if t.kind == .symbol "assert" then .assertIn e body else .withIn e body)
    | .symbol "let" =>
      if (← peek 1).kind != .symbol "{" then
        advance
        let (bs, _) ← bindings sub "in" true
        return .loc t.pos (.letIn bs (← sub))
    | .symbol "if" =>
      advance
      let c ← sub
      expect "then"
      let yes ← sub
      expect "else"
      return .loc t.pos (.ifThenElse c yes (← sub))
    | _ => pure ()
    operators sub (n+1) 0

private def parseFrame (tokens : Array Token) (symbols : SymbolView) (home : Option String) :
    Except Diagnostic (Expr × SymbolView) := do
  let parser : P Expr := do
    let result ← expression 512
    if (← current) != .eof then expectError "end of input"
    return result
  let (e, state) ← parser.run { tokens, symbols, home }
  return (e, state.symbols)

def parseTokensWith (tokens : Array Token) (symbols : Symbols) (home : Option String := none) :
    Except Diagnostic (Expr × Symbols) := do
  let (e, view) ← parseFrame tokens {ids := symbols} home
  return (e, view.ids)

/-- Return just the names added in grammar order. Nothing escapes on a
    failed parse. Importers commit these names before resolving the AST. -/
def parseImport (input source : String) (symbols : Symbols) (home : Option String := none) :
    Except Diagnostic (Expr × Array String) := do
  let (e, view) ← parseFrame (← Lexer.lex input source) {inherited := some symbols} home
  return (e, view.added)

/-- Parse without the table of the importer. The names are those of the file
    in grammar order, and `settle` must order the result. -/
def parseDeferred (input source : String) (home : Option String := none) :
    Except Diagnostic (Expr × Array String) := do
  let (e, view) ← parseFrame (← Lexer.lex input source) {inherited := some {}, deferred := true} home
  return (e, view.added)

def parseTokens (tokens : Array Token) : Except Diagnostic Expr := do
  return (← parseTokensWith tokens initialSymbols).1

end Parser

/-- Import parsing extends the current evaluator's symbol table. Relative
    IDs are observable when a strict operation visits several attributes. -/
def parseWithSymbols (input source : String) (symbols : Parser.Symbols) :
    Except Diagnostic (Expr × Parser.Symbols) := do
  Parser.parseTokensWith (← Lexer.lex input source) symbols

/-- An explicit absolute HOME permits the parser to resolve home-relative
    literals. No ambient environment or filesystem is read by the parser. -/
def parseWithHome (input source : String) (symbols : Parser.Symbols) (home : Option String) :
    Except Diagnostic (Expr × Parser.Symbols) := do
  if home.isNone then return ← parseWithSymbols input source symbols
  Parser.parseTokensWith (← Lexer.lex input source) symbols home

def parse (input : String) (source : String := "<expr>") : Except Diagnostic Expr := do
  Parser.parseTokens (← Lexer.lex input source)

end NixLean
