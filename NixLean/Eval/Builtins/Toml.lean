import NixLean.Runtime.Types

/-! A bounded TOML data reader for the default Nix 2.35.6 profile.
    It has no project loader, file reader or evaluation callbacks. -/
namespace NixLean.Runtime.TomlInput

private def maxDepth : Nat := 256
private def maxItems : Nat := 262144

/-- Count structural tokens before parsing. Comments and quoted strings
    may contain long runs of digits, brackets or dots without nesting. -/
private def withinLimits (text : String) : Bool := Id.run do
  let bytes := text.toUTF8
  let mut quote : UInt8 := 0
  let mut triple := false
  let mut comment := false
  let mut skip := 0
  let mut nesting := 0
  let mut dots := 0
  let mut run := 0
  let mut items := 0
  for h : i in [:bytes.size] do
    if i < skip then continue
    let b := bytes[i]
    let c := Char.ofNat b.toNat
    if comment then
      if c == '\n' then comment := false
      continue
    if quote != 0 then
      if quote == 34 && c == '\\' then
        skip := i + 2
      else if b == quote then
        if !triple then quote := 0
        else if bytes[i+1]? == some b && bytes[i+2]? == some b then
          quote := 0
          skip := i + 3
          -- TOML allows one or two literal quotes at the closing delimiter.
          if bytes[skip]? == some b then skip := skip + 1
          if bytes[skip]? == some b then skip := skip + 1
      continue
    if c.isAlphanum || c == '_' || c == '+' || c == '-' then
      run := run + 1
      if run > 4096 then return false
      continue
    run := 0
    match c with
    | '"' | '\'' =>
      quote := b
      triple := bytes[i+1]? == some b && bytes[i+2]? == some b
      if triple then skip := i + 3
    | '#' => comment := true; dots := 0
    | '[' | '{' => nesting := nesting + 1; items := items + 1; dots := 0
    | ']' | '}' => nesting := nesting - 1; dots := 0
    | '=' | ',' => items := items + 1; dots := 0
    | '.' => dots := dots + 1
    | '\n' => dots := 0
    | _ => pure ()
    if nesting > maxDepth || dots > maxDepth || items > maxItems then return false
  return true

/-- A header may claim an implicit parent once. A dotted definition may
    extend only a dotted branch. Inline tables are closed after parsing. -/
private inductive Origin where
  | implicitParent
  | header
  | dotted
  | inlineTable
  deriving BEq, Inhabited

/-- Header tables live in an append-only arena. Keeping the newest entry
    of an array of tables first lets nested headers find it in O(1). -/
private inductive Node where
  | scalar (value : Value)
  | array (values : Array Node)
  | table (index : Nat)
  | tableArray (latestFirst : List Nat)
  deriving Inhabited

private structure Table where
  origin : Origin
  fields : Std.TreeMap String Node := {}
  keys : List String := []

private structure Cursor where
  text : String
  pos : String.Pos.Raw := 0
  tables : Array Table := #[{ origin := .header }]

private inductive ReadError where
  | syntaxError (offset : Nat) (msg : String)
  | resource (msg : String)
  | internal (msg : String)

private abbrev Read := StateT Cursor (Except ReadError)

private def invalid (msg : String) : Read α := do
  throw (.syntaxError (← get).pos.byteIdx msg)

/-- Every loop consumes at least one UTF-8 byte per iteration. -/
private def remaining : Read Nat := do
  let s ← get
  return s.text.utf8ByteSize - s.pos.byteIdx

@[inline] private def peek : Read (Option Char) := do
  let s ← get
  return s.pos.get? s.text

@[inline] private def advance : Read Unit :=
  modify fun s => { s with pos := s.pos.next s.text }

private def takeChar : Read Char := do
  let some ch ← peek | invalid "unexpected end of input"
  advance
  return ch

private def eat (ch : Char) : Read Bool := do
  unless (← peek) == some ch do return false
  advance
  return true

private def expect (ch : Char) : Read Unit := do
  unless ← eat ch do invalid s!"expected '{ch}'"

private def word (accept : Char → Bool) : Read String := do
  let start := (← get).pos
  for _ in [:(← remaining)] do
    let some c ← peek | break
    unless accept c do break
    advance
  let s ← get
  return start.extract s.text s.pos

private def horizontal : Read Unit := do
  for _ in [:(← remaining)] do
    match ← peek with
    | some ' ' | some '\t' => advance
    | _ => break

private def lineEnding : Read Bool := do
  if ← eat '\n' then return true
  if ← eat '\r' then
    expect '\n'
    return true
  return false

private def permitted (c : Char) : Bool :=
  c == '\t' || (c.toNat ≥ 32 && c.toNat != 127)

/-- Skip spaces and comments through the next content byte. Unlike arrays
    and the document, inline tables cannot use this between entries. -/
private def whitespace : Read Unit := do
  for _ in [:(← remaining)] do
    horizontal
    if ← eat '#' then
      for _ in [:(← remaining)] do
        let some ch ← peek | break
        if ch == '\r' || ch == '\n' then break
        unless permitted ch do invalid "control byte in comment"
        advance
    unless ← lineEnding do break

private def digit (ch : Char) : Option Nat :=
  if ch.isDigit then some (ch.toNat - '0'.toNat)
  else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10)
  else if 'A' ≤ ch && ch ≤ 'F' then some (ch.toNat - 'A'.toNat + 10)
  else none

private def unicodeEscape (count : Nat) : Read Char := do
  let mut code := 0
  for _ in [:count] do
    let some d := digit (← takeChar) | invalid "invalid Unicode escape"
    code := 16 * code + d
  if code == 0 || code > 0x10ffff || (0xd800 ≤ code && code ≤ 0xdfff) then
    invalid "invalid Nix string character"
  return Char.ofNat code

private def escape (multi : Bool) : Read (Option Char) := do
  if multi then
    let next ← peek
    if next == some ' ' || next == some '\t' || next == some '\r' || next == some '\n' then
      horizontal
      unless ← lineEnding do invalid "expected line continuation"
      for _ in [:(← remaining)] do
        horizontal
        unless ← lineEnding do break
      return none
  let c ← takeChar
  match c with
  | '"' | '\\' => return some c
  | 't' => return some '\t'
  | 'r' => return some '\r'
  | 'n' => return some '\n'
  | 'b' => return some '\x08'
  | 'f' => return some '\x0c'
  | 'u' => return some (← unicodeEscape 4)
  | 'U' => return some (← unicodeEscape 8)
  | _ => invalid "unknown string escape"

private def quoted (allowMulti : Bool) : Read String := do
  let delim ← takeChar
  let mut multi := false
  if ← eat delim then
    unless ← eat delim do return ""
    unless allowMulti do invalid "multiline key"
    multi := true
    discard lineEnding
  let mut out := ""
  for _ in [:(← remaining)] do
    let c ← takeChar
    if c == delim then
      if !multi then return out
      if !(← eat delim) then
        out := out.push delim
      else if !(← eat delim) then
        out := (out.push delim).push delim
      else
        -- Four or five quotes may close a multiline string.
        if ← eat delim then
          out := out.push delim
          if ← eat delim then out := out.push delim
        return out
    else if c == '\\' && delim == '"' then
      if let some ch ← escape multi then out := out.push ch
    else if multi && c == '\r' then
      expect '\n'
      out := out ++ "\r\n"
    else if permitted c || (multi && c == '\n') then
      out := out.push c
    else invalid "control byte in string"
  invalid "unterminated string"

private def key : Read String := do
  match ← peek with
  | some '"' | some '\'' => quoted false
  | _ =>
    let part ← word fun c => c.isAlphanum || c == '_' || c == '-'
    if part.isEmpty then invalid "expected a key"
    return part

/-- A digit separator needs a valid digit on both sides. -/
private def validDigits (text : String) (base : Nat := 10) : Bool := Id.run do
  let mut prev := false
  for ch in text do
    if ch == '_' then
      if !prev then return false
      prev := false
    else
      let some d := digit ch | return false
      if d ≥ base then return false
      prev := true
  return prev

private def unsignedPart (text : String) : String :=
  if text.startsWith "-" || text.startsWith "+" then (text.drop 1).toString else text

private def number (raw : String) : Option Value := do
  let negative := raw.startsWith "-"
  let body := unsignedPart raw
  if body == "inf" || body == "nan" then
    let n := Float.ofBits (if body == "inf" then 0x7ff0000000000000 else 0x7ff8000000000000)
    return .float (if negative then -n else n)
  let base := if raw.startsWith "0x" then 16 else if raw.startsWith "0o" then 8
    else if raw.startsWith "0b" then 2 else 10
  if base != 10 then
    let digits := (raw.drop 2).toString
    guard (validDigits digits base)
    let mut n := 0
    for ch in digits do
      if ch == '_' then continue
      n := n * base + (← digit ch)
      guard (n < 2^63)
    return .int n
  let (mantissa, exponent) ← match (body.replace "E" "e").splitOn "e" with
    | [m] => some (m, false)
    | [m, e] => do
      guard (validDigits (unsignedPart e))
      pure (m, true)
    | _ => none
  let (integer, fraction) ← match mantissa.splitOn "." with
    | [n] => some (n, false)
    | [n, f] => do
      guard (validDigits f)
      pure (n, true)
    | _ => none
  guard (validDigits integer && (!integer.startsWith "0" || integer == "0"))
  let clean := body.replace "_" ""
  if exponent || fraction then
    let n ← parseDecimal clean
    return .float (if negative then -n else n)
  guard (clean.length ≤ 19)
  let n ← clean.toInt?
  let result := if negative then -n else n
  guard (inIntRange result)
  return .int result

private def scalar : Read Node := do
  let raw ← word fun c => c.isAlphanum || c == '_' || c == '+' || c == '-' || c == '.'
  match raw with
  | "true" => return .scalar (.bool true)
  | "false" => return .scalar (.bool false)
  | _ =>
    -- The default oracle disables parse-toml-timestamps. Reject a date
    -- prefix or time separator before interpreting a partial integer.
    let date := raw.utf8ByteSize ≥ 10 &&
      (raw.drop 4).startsWith "-" && (raw.drop 7).startsWith "-"
    if date || (← peek) == some ':' then invalid "TOML dates and times are disabled"
    let some v := number raw | invalid "invalid or out-of-range TOML scalar"
    return .scalar v

private def fresh (kind : Origin) : Read Nat := do
  let id := (← get).tables.size
  -- Dotted paths create implicit parents without extra delimiters.
  if id ≥ maxItems then throw (.resource "TOML table limit exceeded")
  modify fun s => { s with tables := s.tables.push { origin := kind } }
  return id

private def tableAt (id : Nat) : Read Table := do
  let some t := (← get).tables[id]? | throw (.internal "missing TOML table")
  return t

private def put (id : Nat) (key : String) (value : Node) : Read Unit :=
  modify fun s => { s with tables := s.tables.modify id fun t =>
    let keys := if t.fields.contains key then t.keys else key :: t.keys
    { t with keys, fields := t.fields.insert key value } }

/-- A header always starts from the root and can descend into an existing
    table or the last element of an array of tables. A dotted key starts
    in the current table and can descend through dotted branches only. -/
private def descend (id : Nat) (k : String) (header : Bool) : Read Nat := do
  match (← tableAt id).fields.get? k with
  | none =>
    let child ← fresh (if header then .implicitParent else .dotted)
    put id k (.table child)
    return child
  | some (.table child) =>
    let kind := (← tableAt child).origin
    if kind == .inlineTable || (!header && kind != .dotted) then invalid "closed table"
    return child
  | some (.tableArray (last :: _)) =>
    unless header do invalid "cannot extend an array with a dotted assignment"
    return last
  | _ => invalid "a value cannot be reopened as a table"

private def keyPath (start : Nat) (header : Bool) : Read (Nat × String) := do
  let mut id := start
  for _ in [:maxDepth + 1] do
    horizontal
    let k ← key
    horizontal
    unless ← eat '.' do return (id, k)
    id ← descend id k header
  throw (.resource "TOML key limit exceeded")

private def tableHeader : Read Nat := do
  let many ← eat '['
  let (parent, k) ← keyPath 0 true
  expect ']'
  if many then expect ']'
  let previous := (← tableAt parent).fields.get? k
  if many then
    let entries ← match previous with
      | none => pure []
      | some (.tableArray ids) => pure ids
      | _ => invalid "invalid array of tables"
    let id ← fresh .header
    put parent k (.tableArray (id :: entries))
    return id
  match previous with
  | none =>
    let id ← fresh .header
    put parent k (.table id)
    return id
  | some (.table id) =>
    unless (← tableAt id).origin == .implicitParent do invalid "duplicate table"
    modify fun s => { s with tables := s.tables.modify id fun t => { t with origin := .header } }
    return id
  | _ => invalid "conflicting table definition"

private def assignment (start : Nat) (readValue : Read Node) : Read Unit := do
  let (parent, k) ← keyPath start false
  expect '='
  horizontal
  if (← tableAt parent).fields.contains k then invalid "duplicate key"
  put parent k (← readValue)

private def listValue (readValue : Read Node) : Read Node := do
  let mut entries := #[]
  whitespace
  for _ in [:(← remaining)] do
    if ← eat ']' then return .array entries
    entries := entries.push (← readValue)
    whitespace
    if ← eat ']' then return .array entries
    expect ','
    whitespace
  invalid "unterminated array"

private def inlineValue (readValue : Read Node) : Read Node := do
  let id ← fresh .inlineTable
  horizontal
  if ← eat '}' then return .table id
  for _ in [:(← remaining)] do
    assignment id readValue
    horizontal
    if ← eat '}' then return .table id
    expect ','
  invalid "unterminated inline table"

private def value : Nat → Read Node
  | 0 => throw (.resource "TOML nesting limit exceeded")
  | n + 1 => do
    match ← peek with
    | some '[' => advance; listValue (value n)
    | some '{' => advance; inlineValue (value n)
    | some '"' | some '\'' => return .scalar (.string (← quoted true))
    | _ => scalar

private def document : Read Unit := do
  let mut current := 0
  discard <| eat '\uFEFF'
  whitespace
  for _ in [:(← remaining)] do
    if (← peek).isNone then break
    if ← eat '[' then current ← tableHeader
    else assignment current (value maxDepth)
    horizontal
    match ← peek with
    | none => break
    | some '#' | some '\n' | some '\r' => whitespace
    | _ => invalid "expected end of line"

private def materialize (p : Pos) (tables : Array Table) : Nat → Node → EvalM Value
  | 0, _ => failAt p "resource" "TOML nesting limit exceeded"
  | _ + 1, .scalar v => pure v
  | n + 1, .array items => do
    return .list (← items.mapM fun v => do ready (← materialize p tables n v))
  | n + 1, .tableArray ids => do
    let mut addrs := #[]
    for id in ids.reverse do
      addrs := addrs.push (← ready (← materialize p tables n (.table id)))
    return .list addrs
  | n + 1, .table id => do
    let some t := tables[id]? | failAt p "internal" "missing TOML table"
    let mut fields : Attrs := {}
    for k in t.keys.reverse do
      let some item := t.fields.get? k | failAt p "internal" "missing TOML field"
      internName k
      let addr ← ready (← materialize p tables n item)
      fields := fields.insert k addr
    return ← newAttrs fields

def fromTOML (p : Pos) (text : String) : EvalM Value := do
  if text.utf8ByteSize > 4194304 then failAt p "resource" "TOML input exceeds 4 MiB"
  unless withinLimits text do failAt p "resource" "TOML structural limit exceeded"
  match document.run { text } with
  | .error (.syntaxError offset msg) => failAt p "serialization" s!"invalid TOML at byte {offset}: {msg}"
  | .error (.resource msg) => failAt p "resource" msg
  | .error (.internal msg) => failAt p "internal" msg
  | .ok (_, s) => materialize p s.tables maxDepth (.table 0)

end NixLean.Runtime.TomlInput
