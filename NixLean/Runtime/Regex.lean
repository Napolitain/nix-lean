import Std

/-! A bounded, byte-oriented subset of the POSIX extended regular
    expressions used by Nix. The parser and machine are independent of
    both the host's regex library and NixLean's evaluation heap. -/
namespace NixLean.Regex

inductive Error where
  | invalid (detail : String)
  | unsupported (feature : String)
  | resource (limit : String)
  | internal (detail : String)
  deriving Repr

private def maxPattern := 4096
private def maxGroups := 64
private def maxCode := 4096
private def maxInput := 1048576
private def maxWork := 2000000
private def maxOutput := 16777216
private def maxFields := 65536

/-! ## Character classes -/

/-- Masks use one bit per byte, including the high half of UTF-8 bytes. -/
private def one (b : Char) : Nat := 1 <<< b.toNat
private def interval (a b : Char) : Nat := (1 <<< (b.toNat + 1)) - one a
private def allBytes : Nat := (1 <<< 256) - 1

private def namedClass (name : String) : Option Nat :=
  let lower := interval 'a' 'z'
  let upper := interval 'A' 'Z'
  let digit := interval '0' '9'
  let alpha := lower ||| upper
  let alnum := alpha ||| digit
  match name.toLower with
  | "alnum" => some alnum
  | "alpha" => some alpha
  | "blank" => some (one ' ' ||| one '\t')
  | "cntrl" => some (interval '\x00' '\x1f' ||| one '\x7f')
  | "digit" | "d" => some digit
  | "graph" => some (interval '!' '~')
  | "lower" => some lower
  | "print" => some (interval ' ' '~')
  | "punct" => some (interval '!' '~' ^^^ alnum)
  | "space" | "s" => some (one ' ' ||| interval '\t' '\r')
  | "upper" => some upper
  | "w" => some (alnum ||| one '_')
  | "xdigit" => some (digit ||| interval 'a' 'f' ||| interval 'A' 'F')
  | _ => none

private structure Cursor where
  bytes : ByteArray
  offset : Nat := 0
  groups : Nat := 0
  closed : Std.HashSet Nat := {}

private abbrev Parse := StateT Cursor (Except Error)

/-- Char represents one byte here. NUL is excluded from patterns at entry. -/
private def peek (ahead : Nat := 0) : Parse Char := do
  let c ← get
  let i := c.offset + ahead
  if h : i < c.bytes.size then return Char.ofNat c.bytes[i].toNat
  return '\x00'

private def advance : Parse Unit :=
  modify fun c => { c with offset := c.offset + 1 }

private def takeIf (expected : Char) : Parse Bool := do
  if (← peek) != expected then return false
  advance
  return true

private def remaining : Parse Nat := do
  let c ← get
  return c.bytes.size - c.offset

private def named : Parse Nat := do
  advance
  advance
  let mut name := ""
  for _ in [:(← remaining)] do
    let c ← peek
    if !c.isAlpha then break
    name := name.push c
    advance
  unless (← takeIf ':') && (← takeIf ']') do throw (.invalid "malformed character class")
  let some mask := namedClass name | throw (.invalid "unknown character class")
  return mask

private def bracket : Parse Nat := do
  let negative ← takeIf '^'
  let mut mask := 0
  let mut first := true
  for _ in [:(← remaining)] do
    let c ← peek
    if c == '\x00' then break
    if c == ']' && !first then
      advance
      return if negative then mask ^^^ allBytes else mask
    first := false
    if c == '[' && (← peek 1) == ':' then
      mask := mask ||| (← named)
      continue
    if c == '[' && (".=".contains (← peek 1)) then
      throw (.unsupported "collating symbols and equivalence classes")
    -- In extended bracket expressions the backslash denotes itself.
    advance
    if (← peek) == '-' && (← peek 1) != ']' then
      advance
      let last ← peek
      if last == '[' && (":.=".contains (← peek 1)) then
        throw (.invalid "class used as a range endpoint")
      if last == '\x00' || c > last then throw (.invalid "invalid character range")
      if last.toNat ≥ 128 then throw (.unsupported "non-ASCII character ranges")
      mask := mask ||| interval c last
      advance
    else
      mask := mask ||| one c
  throw (.invalid "unclosed bracket expression")

/-! ## Grammar -/

private inductive Tree where
  | bytes (mask : Nat)
  | bol
  | eol
  | seq (terms : Array Tree)
  | alt (branches : Array Tree)
  | group (slot stop : Nat) (body : Tree)
  | rep (lo : Nat) (hi : Option Nat) (body : Tree)
  deriving Inhabited

private def decimal : Parse Nat := do
  unless (← peek).isDigit do throw (.invalid "missing repetition count")
  let mut n := 0
  for _ in [:(← remaining)] do
    let c ← peek
    if !c.isDigit then break
    n := n * 10 + (c.toNat - 48)
    if n > maxCode then throw (.resource "repetition count exceeds 4096")
    advance
  return n

private def quantify (t : Tree) (nullable : Bool) : Parse (Tree × Bool) := do
  let c ← peek
  unless "*+?{".contains c do return (t, nullable)
  advance
  let (lo, hi) ← match c with
    | '*' => pure (0, none)
    | '+' => pure (1, none)
    | '?' => pure (0, some 1)
    | _ => do
      let lo ← decimal
      let hi ← if ← takeIf ',' then do
          if (← peek) == '}' then pure none else pure (some (← decimal))
        else pure (some lo)
      unless ← takeIf '}' do throw (.invalid "missing closing brace")
      if hi.any (· < lo) then throw (.invalid "reversed repetition bounds")
      pure (lo, hi)
  if nullable && hi.isNone then
    throw (.unsupported "unbounded repetition of an empty-matching expression")
  return (.rep lo hi t, lo == 0 || nullable)

private def simple (c : Char) : Parse (Tree × Bool) := do
  match c with
  | '^' => return (.bol, true)
  | '$' => return (.eol, true)
  | '.' => return (.bytes allBytes, false)
  | '[' => return (.bytes (← bracket), false)
  | '\\' =>
    let escaped ← peek
    if escaped.isDigit && (← get).closed.contains (escaped.toNat - 48) then
      throw (.unsupported "backreferences")
    unless "\\.^$[{()}*+?|".contains escaped do throw (.invalid "invalid escape")
    advance
    return (.bytes (one escaped), false)
  | '?' | '*' | '+' | '{' => throw (.invalid "repetition without an operand")
  | _ => return (.bytes (one c), false)

/-- Concatenations and alternatives are flat arrays. Only capturing
    parentheses need another recursive call. The number of groups bounds
    recursion independently of pattern length and repetition counts. -/
private def expression : Nat → Bool → Parse (Tree × Bool)
  | 0, _ => throw (.resource "more than 64 capture groups")
  | depth + 1, nested => do
    let mut branches := #[]
    let mut terms := #[]
    let mut anyEmpty := false
    let mut allEmpty := true
    for _ in [:(← remaining) + 1] do
      let c ← peek
      if c == '|' || c == '\x00' || (c == ')' && nested) then
        if terms.isEmpty then throw (.invalid "empty regular expression or alternative")
        branches := branches.push (Tree.seq terms)
        anyEmpty := anyEmpty || allEmpty
        if c != '|' then return (.alt branches, anyEmpty)
        terms := #[]
        allEmpty := true
        advance
        continue
      advance
      let (tree, nullable) ← if c == '(' then do
          let slot := (← get).groups
          if slot ≥ maxGroups then throw (.resource "more than 64 capture groups")
          modify fun s => { s with groups := slot+1 }
          let (body, empty) ← expression depth true
          unless ← takeIf ')' do throw (.invalid "unclosed group")
          modify fun s => { s with closed := s.closed.insert (slot+1) }
          pure (Tree.group slot (← get).groups body, empty)
        else simple c
      let (atom, empty) ← quantify tree nullable
      terms := terms.push atom
      allEmpty := allEmpty && empty
    throw (.internal "regex parser exhausted its input bound")

/-! ## Thompson construction -/

private inductive Inst where
  | accept
  | consume (mask next : Nat)
  | bol (next : Nat)
  | eol (next : Nat)
  | fork (preferred other : Nat)
  | enter (slot stop next : Nat)
  | leave (slot next : Nat)
  deriving Inhabited

structure Program where
  private code : Array Inst
  private entry : Nat
  private groups : Nat

private structure Builder where
  code : Array Inst := #[.accept]
  visits : Nat := 0

private abbrev Build := StateT Builder (Except Error)

private def emit (op : Inst) : Build Nat := do
  let pc := (← get).code.size
  if pc ≥ maxCode then throw (.resource "more than 4096 regex instructions")
  modify fun b => { b with code := b.code.push op }
  return pc

/-- Each subtree compiles backwards from a continuation. A fork prefers
    its first branch, preserving source order and greedy repetitions. -/
private def lower : Nat → Tree → Nat → Build Nat
  | 0, _, _ => throw (.internal "regex tree depth exceeded")
  | depth + 1, t, k => do
    if (← get).visits ≥ 32768 then throw (.resource "regex expansion limit exceeded")
    modify fun b => { b with visits := b.visits + 1 }
    match t with
    | .bytes mask => emit (.consume mask k)
    | .bol => emit (.bol k)
    | .eol => emit (.eol k)
    | .seq terms =>
      let mut pc := k
      for term in terms.reverse do pc ← lower depth term pc
      return pc
    | .alt branches =>
      let mut chain := none
      for branch in branches.reverse do
        let pc ← lower depth branch k
        if let some more := chain then chain := some (← emit (.fork pc more))
        else chain := some pc
      return chain.getD k
    | .group slot stop body =>
      let exit ← emit (.leave slot k)
      let pc ← lower depth body exit
      emit (.enter slot stop pc)
    | .rep lo hi body =>
      let mut pc := k
      let mut required := lo
      match hi with
      | none =>
        -- Patch the back edge once the body has an entry point.
        let loop ← emit .accept
        let first ← lower depth body loop
        modify fun b => { b with code := b.code.setIfInBounds loop (.fork first k) }
        pc := if lo == 0 then loop else first
        required := lo - 1
      | some cap =>
        for _ in [:cap-lo] do
          pc ← emit (.fork (← lower depth body pc) k)
      for _ in [:required] do pc ← lower depth body pc
      return pc

def compile (pattern : String) : Except Error Program := do
  if pattern.utf8ByteSize > maxPattern then throw (.resource "regex pattern exceeds 4096 bytes")
  if pattern.contains '\x00' then throw (.invalid "NUL in regular expression")
  let ((tree, _), parser) ← (expression (maxGroups+1) false).run { bytes := pattern.toUTF8 }
  -- Each nested group introduces at most an alternative, a sequence,
  -- a group and a repetition node in the tree.
  let (entry, builder) ← (lower (4*maxGroups + 8) tree 0).run {}
  return ⟨builder.code, entry, parser.groups⟩

/-- Compiled patterns. Every entry carries the proof that it is the result of
    compiling its key, so no invariant about the cache is needed. -/
abbrev Cache := Std.DHashMap String fun pattern => { p : Program // compile pattern = .ok p }

private def maxCached := 256

/-- Compile a pattern once. A full cache starts again from nothing. -/
def compileCached (cache : Cache) (pattern : String) : Except Error Program × Option Cache :=
  match cache.get? pattern with
  | some known => (.ok known.1, none)
  | none => match h : compile pattern with
    | .ok p => (.ok p, some ((if cache.size < maxCached then cache else {}).insert pattern ⟨p, h⟩))
    | .error e => (.error e, none)

theorem compileCached_eq (cache : Cache) (pattern : String) :
    (compileCached cache pattern).1 = compile pattern := by
  unfold compileCached
  split
  · next known _ => exact known.2.symm
  · split <;> simp_all

/-! ## Ordered simulation -/

private abbrev Tags := Array (Option (Nat × Nat))

private structure Thread where
  pc : Nat
  start : Nat
  tags : Tags

private structure Hit where
  start : Nat
  stop : Nat
  tags : Tags

private def exhausted : Error := .resource "regex work limit exceeded"

/-- At each offset, the earliest start and highest-priority path reaching
    an instruction win. Captures do not affect control flow in this subset.
    The epsilon closure visits each instruction once per offset. A split
    search keeps the earliest start and extends it as far as possible. -/
private def search (p : Program) (text : ByteArray) (origin : Nat) (whole : Bool)
    (budget : Nat) : Except Error (Option Hit × Nat) := do
  if budget < p.code.size then throw exhausted
  let mut fuel := budget - p.code.size
  let mut seen := Array.replicate p.code.size (text.size+1)
  let blank : Tags := Array.replicate p.groups none
  let mut active : List Thread := []
  let mut best : Option Hit := none
  for i in [origin:text.size+1] do
    let seed := if best.isNone && (!whole || i == origin) then [Thread.mk p.entry i blank] else []
    let mut work := active.reverseAux seed
    let mut next := []
    -- At most one seed per consuming instruction, one fresh root and
    -- two outgoing edges per distinct instruction in this closure.
    for _ in [:3 * p.code.size + 1] do
      let t :: rest := work | break
      work := rest
      if fuel == 0 then throw exhausted
      fuel := fuel-1
      if best.any (fun m => t.start > m.start) then continue
      if seen[t.pc]? == some i then continue
      seen := seen.setIfInBounds t.pc i
      let some inst := p.code[t.pc]? | throw (.internal "invalid regex instruction")
      match inst with
      | .accept =>
        if !whole || i == text.size then best := some ⟨t.start, i, t.tags⟩
      | .consume mask pc =>
        if h : i < text.size then
          if mask.testBit text[i].toNat then next := { t with pc } :: next
      | .bol pc => if i == 0 then work := { t with pc } :: work
      | .eol pc => if i == text.size then work := { t with pc } :: work
      | .fork a b => work := { t with pc := a } :: { t with pc := b } :: work
      | .enter slot stop pc =>
        if fuel < p.groups then throw exhausted
        fuel := fuel - p.groups
        -- A fresh iteration clears stale captures of nested alternatives.
        let mut tags := t.tags.setIfInBounds slot (some (i, i))
        for j in [slot+1:stop] do tags := tags.setIfInBounds j none
        work := { t with tags, pc } :: work
      | .leave slot pc =>
        if fuel < p.groups then throw exhausted
        fuel := fuel - p.groups
        let some (some (beginAt, _)) := t.tags[slot]? | throw (.internal "missing capture start")
        let tags := t.tags.setIfInBounds slot (some (beginAt, i))
        work := { t with tags, pc } :: work
    unless work.isEmpty do throw (.internal "regex closure exceeded its edge bound")
    if next.isEmpty && (whole || best.isSome) then break
    active := next
  return (best, fuel)

/-! ## Observable results -/

abbrev Captures := Array (Option String)

structure Split where
  fields : Array (String × Captures)
  suffix : String
  deriving Repr

private def inputBytes (s : String) : Except Error ByteArray := do
  if s.utf8ByteSize > maxInput then throw (.resource "regex input exceeds 1 MiB")
  return s.toUTF8

/-- Charge output bytes before copying overlapping capture ranges. -/
private def extract (s : ByteArray) (start stop budget : Nat) : Except Error (String × Nat) := do
  if start > stop || stop > s.size then throw (.internal "invalid regex span")
  let count := stop-start
  if count > budget then throw (.resource "regex result exceeds 16 MiB")
  let some text := String.fromUTF8? (s.extract start stop)
    | throw (.unsupported "regex result splits a UTF-8 code point")
  return (text, budget-count)

private def capture (s : ByteArray) (hit : Hit) (budget : Nat) : Except Error (Captures × Nat) := do
  let mut fields := #[]
  let mut left := budget
  for tag in hit.tags do
    match tag with
    | none => fields := fields.push none
    | some (a,b) =>
      let (part, remainingBytes) ← extract s a b left
      fields := fields.push (some part)
      left := remainingBytes
  return (fields, left)

def matchText (p : Program) (s : String) : Except Error (Option Captures) := do
  let text ← inputBytes s
  let (some hit, _) ← search p text 0 true maxWork | return none
  return some (← capture text hit maxOutput).1

/-- A missing split means the caller should retain the original value,
    including its context. Empty matches advance the iterator by one byte
    without deleting that byte from the next non-matching fragment. -/
def splitText (p : Program) (s : String) : Except Error (Option Split) := do
  let text ← inputBytes s
  let mut fields : Array (String × Captures) := #[]
  let mut origin := 0
  let mut previous := 0
  let mut fuel := maxWork
  let mut bytesLeft := maxOutput
  for _ in [:text.size+1] do
    if origin > text.size then break
    let (some hit, fuelLeft) ← search p text origin false fuel | break
    if (fields.size+1) * (p.groups+2) + 1 > maxFields then
      throw (.resource "regex split exceeds 65536 result fields")
    let (part, left) ← extract text previous hit.start bytesLeft
    let (groups, after) ← capture text hit left
    fields := fields.push (part, groups)
    fuel := fuelLeft
    bytesLeft := after
    previous := hit.stop
    origin := if hit.start == hit.stop then hit.stop+1 else hit.stop
  if fields.isEmpty then return none
  let (suffix, _) ← extract text previous text.size bytesLeft
  return some ⟨fields, suffix⟩

end NixLean.Regex
