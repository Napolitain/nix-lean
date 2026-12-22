import NixLean.Runtime.EvalState
import NixLean.Runtime.FieldUpdates
import NixLean.Runtime.NameMask
import NixLean.Syntax.ImportSymbols
import NixLean.Runtime.Heap
import NixLean.Runtime.StringContext
import NixLean.Runtime.Regex
import NixLean.Source.Archive
import NixLean.Store.Graph
import NixLean.Runtime.Numbers

namespace NixLean.Runtime

abbrev Addr := Heap.Addr
abbrev Attrs := Std.TreeMap String Addr

def updateAttrs (left right : Attrs) : Attrs := left ∪ right

def updateAttrsFast (left right : Attrs) : Attrs := Trees.union left right

@[csimp] theorem updateAttrs_eq_fast : @updateAttrs = @updateAttrsFast := rfl

/-- A simple formal stores its slot directly in the lexical chain.
    Multi-name binders and globals retain their ordered tables. The mask of a
    table only saves work. It has no influence on any result. -/
inductive Frames where
  | empty
  | table (bindings : Attrs) (outer : Frames) (mask : NameMask bindings)
  | param (name : String) (slot : Addr) (outer : Frames)
  deriving Inhabited

def Frames.lookup (name : String) : Frames → Option Addr
  | .empty => none
  | .table bindings outer _ =>
    match bindings.get? name with
    | some a => some a
    | none => lookup name outer
  | .param key a outer => if name == key then some a else lookup name outer

/-- Pass over tables whose mask lacks the bit of the name. -/
def Frames.scan (name : String) (bit : UInt64) : Frames → Option Addr
  | .empty => none
  | .table bindings outer mask =>
    if mask.excludes bit then scan name bit outer else
    match bindings.get? name with
    | some a => some a
    | none => scan name bit outer
  | .param key a outer => if name == key then some a else scan name bit outer

def Frames.lookupFast (name : String) (frames : Frames) : Option Addr :=
  frames.scan name (nameBit name)

@[csimp] theorem Frames.lookup_eq_fast : @Frames.lookup = @Frames.lookupFast := by
  funext name frames
  rw [lookupFast]
  induction frames with
  | empty => rfl
  | param key a outer ih => rw [lookup, scan, ih]
  | table bindings outer mask ih =>
    rw [lookup, scan, ← ih]
    by_cases absent : mask.excludes (nameBit name)
    · rw [ite_eq_left absent, mask.excludes_sound absent]
    · rw [ite_eq_right absent]

/-- Static frames and the fallback chain for with are separate. A closure
    captures both, and resolves relative paths against its defining file. -/
structure Env where
  frames : Frames := .empty
  scopes : List Addr := []
  dir : String := "/"
  deriving Inhabited

@[inline] def Env.lookup (env : Env) (name : String) : Option Addr :=
  env.frames.lookup name

def Env.extend (env : Env) (frame : Attrs) : Env :=
  { env with frames := .table frame env.frames (.of frame) }

@[inline] def Env.extendParam (env : Env) (x : String) (arg : Addr) (direct : Bool) : Env :=
  if direct then { env with frames := .param x arg env.frames }
  else env.extend (({} : Attrs).insert x arg)

inductive Value where
  | int (n : Int)
  | float (n : Float)
  | bool (b : Bool)
  | null
  | str (s : NixString)
  | path (p : String)
  | corePath (p : String)
  | list (items : Array Addr)
  | attrs (fields : Attrs) (positions : Positions := {}) (identity : Nat := 0)
  | closure (param : Param Expr) (body : Expr) (env : Env) (site : Pos := {}) (label : Option String := none)
  | prim (name : String) (arity : Nat) (args : List Addr)
  deriving Inhabited

def Value.string (s : String) := Value.str (.plain s)

def Value.kind : Value → String
  | .int _ => "int"
  | .float _ => "float"
  | .bool _ => "bool"
  | .null => "null"
  | .str _ => "string"
  | .path _ | .corePath _ => "path"
  | .list _ => "list"
  | .attrs .. => "set"
  | .closure .. | .prim .. => "lambda"

def Value.isCorePath : Value → Bool
  | .corePath _ => true
  | _ => false

def Value.callable : Value → Bool
  | .closure .. | .prim .. => true
  | .attrs m _ _ => m.contains "__functor"
  | _ => false

inductive Work where
  | expr (env : Env) (term : Expr)
  | namedLambda (env : Env) (term : Expr) (name : String)
  | call (fn : Addr) (args : List Addr)
  | call1 (fn x : Addr)
  | call2 (fn x y : Addr)
  | field (source : Addr) (name : String)
  | lookupPath
  | unavailable (name : String)
  deriving Inhabited

/-- Runtime storage inlines the payload of each pending job. In particular
    an expression retains its environment and term directly, and compact
    calls contain just the function and argument addresses. -/
inductive Cell where
  | reserved
  | evaluating
  | succeeded (value : Value)
  | failed (error : Diagnostic)
  | expr (env : Env) (term : Expr)
  | namedLambda (env : Env) (term : Expr) (name : String)
  | call (fn : Addr) (args : List Addr)
  | call1 (fn x : Addr)
  | call2 (fn x y : Addr)
  | field (source : Addr) (name : String)
  | lookupPath
  | unavailable (name : String)
  deriving Inhabited

namespace Cell

@[inline] def suspended : Work → Cell
  | .expr env term => .expr env term
  | .namedLambda env term name => .namedLambda env term name
  | .call f args => .call f args
  | .call1 f x => .call1 f x
  | .call2 f x y => .call2 f x y
  | .field a key => .field a key
  | .lookupPath => .lookupPath
  | .unavailable name => .unavailable name

@[inline] def evaluated : Except Diagnostic Value → Cell
  | .ok v => .succeeded v
  | .error e => .failed e

/-- The active job retains its original cell until completion. The
    interpreter can restore that very cell when retrying a resource error. -/
@[inline] def inspect : Cell → Heap.Demand Cell Value Diagnostic
  | .reserved => .invalid
  | .evaluating => .reentry
  | .succeeded v => .cached (.ok v)
  | .failed e => .cached (.error e)
  | pending => .run pending

@[inline] def complete (retry : Diagnostic → Bool) (pending : Cell) (r : Except Diagnostic Value) : Cell :=
  match r with
  | .ok v => .succeeded v
  | .error e => if retry e then pending else .failed e

end Cell

/-! Exact comparison for reuse. Unequal answers only cost time. Shared
    subterms are recognised by their pointers. -/
namespace Same

@[inline] unsafe def ptrImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b
@[implemented_by ptrImpl] opaque ptr {α : Type} (a b : α) : Bool

@[specialize] def list {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && list f as bs
  | _, _ => false

@[specialize] def option {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

def tree {β : Type} [BEq β] (a b : Std.TreeMap String β) : Bool :=
  ptr a b || (a.size == b.size && a.all fun k v => b.get? k == some v)

def float (a b : Float) : Bool := a.toBits == b.toBits

mutual
partial def expr (a b : Expr) : Bool := ptr a b || node a b
partial def key : Key Expr → Key Expr → Bool
  | .named a, .named b => a == b
  | .dynamic a, .dynamic b => expr a b
  | _, _ => false
partial def binding : Binding Expr → Binding Expr → Bool
  | .assign k a, .assign l b => key k l && expr a b
  | .inheritName a, .inheritName b => a == b
  | .inheritFrom a xs, .inheritFrom b ys => xs == ys && expr a b
  | _, _ => false
partial def param : Param Expr → Param Expr → Bool
  | .simple a, .simple b => a == b
  | .pattern fs e n s, .pattern gs f m t =>
    e == f && n == m && tree s t && list (fun x y => x.1 == y.1 && option expr x.2 y.2) fs gs
  | _, _ => false
partial def node : Expr → Expr → Bool
  | .loc p a, .loc q b => p == q && expr a b
  | .int a, .int b => a == b
  | .float a, .float b => float a b
  | .str a, .str b | .homePath a, .homePath b | .var a, .var b => a == b
  | .interpolate a, .interpolate b | .path a, .path b | .list a, .list b => list expr a b
  | .attrs r a s, .attrs q b t => r == q && tree s.named t.named && s.dynamic == t.dynamic && list binding a b
  | .letIn a x, .letIn b y => list binding a b && expr x y
  | .lambda p a, .lambda q b => param p q && expr a b
  | .app f a, .app g b => expr f g && expr a b
  | .select a k f, .select b l g => expr a b && list key k l && option expr f g
  | .hasAttr a k, .hasAttr b l => expr a b && list key k l
  | .withIn a x, .withIn b y | .assertIn a x, .assertIn b y => expr a b && expr x y
  | .ifThenElse a b c, .ifThenElse x y z => expr a x && expr b y && expr c z
  | .binary o a b, .binary p x y => o == p && expr a x && expr b y
  | .unary o a, .unary p b => o == p && expr a b
  | _, _ => false
end

partial def frames (a b : Frames) : Bool :=
  ptr a b || match a, b with
    | .empty, .empty => true
    | .table m x _, .table n y _ => tree m n && frames x y
    | .param k v x, .param l w y => k == l && v == w && frames x y
    | _, _ => false

/-- Siblings share one scope. Remember the last pair found equal, so that a
    large scope is compared once and not once for each field. -/
def env (known : Option (Frames × Frames)) (a b : Env) : Bool × Option (Frames × Frames) :=
  if !(a.scopes == b.scopes && a.dir == b.dir) then (false, known) else
  if ptr a.frames b.frames then (true, known) else
  let hit := match known with
    | some (x, y) => ptr x a.frames && ptr y b.frames
    | none => false
  if hit then (true, known)
  else if frames a.frames b.frames then (true, some (a.frames, b.frames))
  else (false, known)

/-- Two sets with the same fields can still print differently, because printing
    marks a repeated set by its identity number. That number must agree too. -/
def value : Value → Value → Bool
  | .int a, .int b => a == b
  | .float a, .float b => float a b
  | .bool a, .bool b => a == b
  | .null, .null => true
  | .str a, .str b => a.text == b.text && a.context == b.context
  | .path a, .path b | .corePath a, .corePath b => a == b
  | .list a, .list b => ptr a b || a == b
  | .attrs a s i, .attrs b t j => i == j && tree a b && tree s t
  | .closure p a e s l, .closure q b f t m =>
    s == t && l == m && param p q && expr a b && (env none e f).1
  | .prim a n x, .prim b m y => a == b && n == m && x == y
  | _, _ => false

def cell (known : Option (Frames × Frames)) : Cell → Cell → Bool × Option (Frames × Frames)
  | .expr e a, .expr f b => if expr a b then env known e f else (false, known)
  | .namedLambda e a n, .namedLambda f b m => if n == m && expr a b then env known e f else (false, known)
  | .call f a, .call g b => (f == g && a == b, known)
  | .call1 f a, .call1 g b => (f == g && a == b, known)
  | .call2 f a b, .call2 g c d => (f == g && a == c && b == d, known)
  | .field a k, .field b l => (a == b && k == l, known)
  | .lookupPath, .lookupPath => (true, known)
  | .unavailable a, .unavailable b => (a == b, known)
  | .succeeded a, .succeeded b => (value a b, known)
  | .failed a, .failed b => (a.category == b.category && a.message == b.message && a.pos == b.pos, known)
  | _, _ => (false, known)

end Same

/-- Store objects never change. -/
def immutablePath (path : String) : Bool := path.startsWith "/nix/store/"

/-- Intern the immutable contents of a field name. Each use still owns a
    distinct address. The index excludes any string with a context. -/
abbrev FieldNames := Std.DHashMap String fun key =>
  { c : Cell // c = .evaluated (.ok (.string key)) }

structure Stats where
  expressions : Nat := 0
  forced : Nat := 0
  hits : Nat := 0
  applications : Nat := 0
  imports : Nat := 0
  importHits : Nat := 0
  deriving Inhabited

/-- A file observation made by a value, with a way to repeat it. -/
structure Observed where
  /-- Part of a source tree. Its store name is cached for the whole evaluation. -/
  source : Bool := false
  /-- Not a file, but the use of such a cached name. -/
  named : Bool := false
  /-- Contents of an ordinary import. They belong to the imported value. -/
  imported : Option (String × String) := none
  same : IO Bool

/-- An array of numbers below 2^31. Two of them share a slot, which Lean stores
    without an allocation of its own. A structure with one field costs nothing,
    so whoever appends has to know the length. -/
structure Packed where
  slots : Array Nat := #[]
  deriving Inhabited

namespace Packed

def limit : Nat := 1 <<< 31

-- Shifting a `Nat` to the left always takes the big number path of the
-- runtime, so slots are combined as machine words. They stay below 2^62.
private def low : UInt64 := 0x7fffffff

/-- The number at a place, or zero outside the array. -/
@[inline] def get (p : Packed) (i : Nat) : Nat :=
  let i := i.toUInt64
  let slot := (p.slots[(i >>> 1).toNat]?.getD 0).toUInt64
  (if i &&& 1 == 0 then slot &&& low else slot >>> 31).toNat

@[inline] def set (p : Packed) (i x : Nat) : Packed :=
  let ⟨slots⟩ := p
  let i := i.toUInt64
  let k := (i >>> 1).toNat
  let slot := (slots[k]?.getD 0).toUInt64
  let slot := if i &&& 1 == 0 then (slot >>> 31) <<< 31 ||| x.toUInt64 else slot &&& low ||| x.toUInt64 <<< 31
  ⟨slots.setIfInBounds k slot.toNat⟩

/-- Append to an array that holds `size` numbers. -/
@[inline] def push (p : Packed) (size x : Nat) : Packed :=
  let ⟨slots⟩ := p
  let n := size.toUInt64
  if n &&& 1 == 0 then ⟨slots.push x⟩
  else
    let k := (n >>> 1).toNat
    let slot := (slots[k]?.getD 0).toUInt64
    ⟨slots.setIfInBounds k (slot ||| x.toUInt64 <<< 31).toNat⟩

def zeros (n : Nat) : Packed := ⟨Array.replicate ((n + 1) / 2) 0⟩

def extract (p : Packed) (i j : Nat) : Array Nat := Id.run do
  let mut out := #[]
  for k in [i:j] do out := out.push (p.get k)
  return out

end Packed

/-- A set of addresses with one byte each. Addresses past the end are never in
    it. The count makes the common empty set cheap to recognize. -/
structure Marks where
  bytes : ByteArray := .empty
  count : Nat := 0
  deriving Inhabited

namespace Marks

@[inline] def zeros (n : Nat) : Marks := ⟨⟨Array.replicate n 0⟩, 0⟩
@[inline] def get (m : Marks) (a : Addr) : UInt8 := if h : a < m.bytes.size then m.bytes[a] else 0
@[inline] def contains (m : Marks) (a : Addr) : Bool := m.get a == 1
@[inline] def isEmpty (m : Marks) : Bool := m.count == 0
@[inline] def erase (m : Marks) (a : Addr) : Marks :=
  if m.contains a then { bytes := m.bytes.set! a 0, count := m.count - 1 } else m

end Marks

/-- What the reuse engine keeps. Most values never run again after the first
    version. So only the work and links of a value have a slot per address, and
    tables hold what later versions changed. An address without an entry in
    them still has the state that the first version gave it. -/
structure Track where
  epoch : Nat := 1
  /-- `reserved` for a value that never ran. Shorter than the heap. -/
  work : Array Cell := #[]
  /-- Where the links of a value start, or zero. At that place `links` has the
      number of reads, the number of children, the reads and the children. -/
  linksAt : Packed := {}
  links : Packed := .zeros 1
  linksSize : Nat := 1
  stamps : Std.HashMap Addr Nat := {}
  changes : Std.HashMap Addr Nat := {}
  runs : Std.HashMap Addr Nat := {}
  /-- The addresses that this version used, with the length of `recent` at the
      first use. Not kept during the first version. -/
  uses : Std.HashMap Addr Nat := {}
  /-- Something these values read, directly or not, may have changed since they
      were last checked. This outlives a version that does not demand them. -/
  suspects : Std.HashSet Addr := {}
  -- Readers of each address in compressed rows, built between versions.
  rows : Packed := {}
  readers : Packed := {}
  -- Postorder of the reads from the last answer. Zero for other values.
  order : Packed := {}
  -- While `eager`, every ordered value below `level` is settled and `todo`
  -- holds the suspects above it. Otherwise suspects are closed under readers.
  eager : Bool := false
  level : Nat := 0
  todo : Std.TreeMap Nat Addr := {}
  running : Array Addr := #[]
  /-- The next demand comes from the queue and not from a value. No value rests
      on its answer, so it is not a use. -/
  probe : Bool := false
  /-- Values above `level` that can reach nothing queued, with everything that
      lies between them and settled values. None of them ran in this version, so
      the index knows all their reads. `walked` counts the steps of finding
      them. -/
  clean : Marks := {}
  walked : Nat := 0
  -- Former values of addresses with new work that has not run yet.
  prior : Std.HashMap Addr Cell := {}
  stale : Std.HashSet Addr := {}
  observed : Array (Addr × Nat × Observed) := #[]
  log : Option (IO.Ref (Array Observed)) := none
  -- The running value, and its former children. Its reads and children so far
  -- are on top of two stacks, above those of the values that wait for it.
  cur : Addr := 0
  readStack : Array Addr := #[]
  readBase : Nat := 0
  kidStack : Array Addr := #[]
  kidBase : Nat := 0
  queue : Array Addr := #[]
  next : Nat := 0
  frames : Option (Frames × Frames) := none
  reran : Nat := 0
  verified : Nat := 0
  marked : Nat := 0
  /-- Ticks with every change after the first version, so that changes and
      stamps can be compared within a version too. `began` is its value when
      the version started. -/
  clock : Nat := 1
  began : Nat := 0
  /-- Values that ran or were checked in this version, in that order. -/
  recent : Array Addr := #[]
  /-- How often an address changed after it was used in the same version. -/
  disturbed : Nat := 0
  deriving Inhabited

namespace Track

@[inline] def workOf (t : Track) (a : Addr) : Cell := t.work[a]?.getD .reserved
@[inline] def stampOf (t : Track) (a : Addr) : Nat := t.stamps.getD a 1
@[inline] def changeOf (t : Track) (a : Addr) : Nat := t.changes.getD a 1
@[inline] def runOf (t : Track) (a : Addr) : Nat := t.runs.getD a 1
@[inline] def usedNow (t : Track) (a : Addr) : Bool := t.uses.contains a

/-- Bounds of the recorded reads of a value within `links`. -/
@[inline] def readRange (t : Track) (a : Addr) : Nat × Nat :=
  match t.linksAt.get a with
  | 0 => (0, 0)
  | i => (i + 2, i + 2 + t.links.get i)

def readsOf (t : Track) (a : Addr) : Array Addr :=
  let (i, j) := t.readRange a
  t.links.extract i j

def kidsOf (t : Track) (a : Addr) : Array Addr :=
  match t.linksAt.get a with
  | 0 => #[]
  | i =>
    let start := i + 2 + t.links.get i
    t.links.extract start (start + t.links.get (i + 1))

def reads (t : Track) (a x : Addr) : Bool := Id.run do
  let (i, j) := t.readRange a
  for k in [i:j] do if t.links.get k == x then return true
  return false

private def copyFrom (out : Packed) (size : Nat) (src : Array Nat) (i : Nat) : Packed :=
  if h : i < src.size then copyFrom (out.push size src[i]) (size + 1) src (i + 1) else out

private def pad (out : Packed) (size : Nat) : Nat → Packed
  | 0 => out
  | n + 1 => pad (out.push size 0) (size + 1) n

/-- Save the work of a value with the reads and children on the stacks. -/
def record (t : Track) (a : Addr) (job : Cell) : Track :=
  let place := t.linksSize
  let reads := t.readStack.size - t.readBase
  let kids := t.kidStack.size - t.kidBase
  let links := (t.links.push place reads).push (place + 1) kids
  let links := copyFrom links (place + 2) t.readStack t.readBase
  let links := copyFrom links (place + 2 + reads) t.kidStack t.kidBase
  let had := t.work.size
  let work := Nat.repeat (·.push .reserved) (a + 1 - had) t.work
  let linksAt := pad t.linksAt had (a + 1 - had)
  { t with links, linksSize := place + 2 + reads + kids
           work := work.set! a job, linksAt := linksAt.set a place }

/-- Forget the work of an address that now holds a constant. -/
def drop (t : Track) (a : Addr) : Track :=
  { t with work := t.work.setIfInBounds a .reserved, linksAt := t.linksAt.set a 0
           prior := t.prior.erase a, stale := t.stale.erase a, suspects := t.suspects.erase a }

end Track

/-- Read-only operations are supplied by the CLI. No store or daemon calls. -/
structure Files where
  resolve : String → Bool → IO (Except String (Option String))
  read : String → IO (Except String String)
  /-- Used instead of `read` for imports without a caller-provided scope. -/
  readImport? : Option (String → IO (Except String String)) := none
  readBytes : String → IO (Except String ByteArray) := fun _ => pure (.error "binary reads disabled")
  sourceReader : Source.Reader := .direct fun _ _ => pure (.error "source metadata disabled")
  fileType : String → IO (Except String (Option String)) := fun _ => pure (.error "metadata disabled")
  readDir : String → IO (Except String (Array (String × String))) :=
    fun _ => pure (.error "directory reads disabled")
  parse : String → String → Except Diagnostic Expr
  parseWithSymbols : String → String → Parser.Symbols → Except Diagnostic (Expr × Parser.Symbols) :=
    fun text source ids => (parse text source).map (fun e => (e, ids))
  /-- Optional parser capability. Its fresh names must be in allocation
      order relative to the supplied IDs. Existing providers keep the
      full-table callback and its exact error behavior by default. -/
  parseImport? : Option (String → String → Parser.Symbols →
    Except Diagnostic (Expr × Array String)) := none
  /-- A file that was parsed and checked ahead of its import, with its names in
      grammar order. Its tree still has to be settled. -/
  takeParsed? : Option (String → BaseIO (Option (Expr × Array String))) := none
  /-- Told about every other imported file. -/
  parsed : String → Expr → BaseIO Unit := fun _ _ => pure ()

/-- Host observations are supplied only in the explicitly selected impure
    profile. Time and system are sampled once per command invocation. -/
structure HostInputs where
  system : String
  time : Int64
  getEnv : String → IO (Option String)

structure Config where
  files : Files
  host : Option HostInputs := none
  maxSteps : Nat := 2000000
  maxCells : Nat := 1000000
  /-- Cell limit of an evaluation that records what each value reads. Such an
      evaluation sets `maxCells` to zero, see `allocFull`. -/
  recordCells : Nat := 0
  maxNarBytes : Nat := Source.maxBytes
  maxDerivationBytes : Nat := 2097152
  cacheGlobals : Bool := true
  readOnly : Bool := false
  captureGraph : Bool := false
  sourceView : Bool := false
  nixpkgsCompat : Bool := false
  compactFields : Bool := true
  compactCalls : Bool := true
  batchCalls : Bool := true
  directFrames : Bool := true
  linearFields : Bool := true
  sparseSites : Bool := true
  seedZip : Bool := true
  alterZip : Bool := true
  symbols : Parser.Symbols := Parser.initialSymbols
  cwd : String := "/"
  lookupPath : List (String × String) := []

/-- A user may increase the heap allowance for many small structures without
    authorizing an unbounded allocation for one list. -/
def Config.cellLimit (config : Config) : Nat :=
  if config.maxCells = 0 then config.recordCells else config.maxCells

def Config.maxListLength (config : Config) := min config.cellLimit 1000000

structure Machine where
  config : Config
  symbols : Parser.Symbols := config.symbols
  heap : Array Cell := #[]
  globals : Attrs := {}
  -- Only recursive sets with __overrides need indirect environment slots.
  -- Each such slot points to an ordinary value address.
  redirects : Std.HashMap Addr Addr := {}
  fieldNames : FieldNames := {}
  sourceNames : Std.HashMap String String := {}
  sourceRoots : Std.HashMap String String := {}
  imported : Std.HashMap String Addr := {}
  regexes : Regex.Cache := {}
  -- Only derivations computed in this evaluation can supply producer digests.
  derivationHashes : Std.TreeMap String (String × Bool) := {}
  plans : Store.Graph := {}
  planBytes : Nat := 0
  -- Printing observes the identity of a bindings table even after copying
  -- a Value. Reserve 0 for globals and 1 for the shared empty table.
  nextAttrs : Nat := 2
  stats : Stats := {}
  track : Track := {}

abbrev EvalM := EvalState Diagnostic Machine

def newAttrs (fields : Attrs) (positions : Positions := {}) : EvalM Value := do
  if fields.isEmpty then return .attrs fields positions 1
  let id := (← get).nextAttrs
  modify fun s => { s with nextAttrs := id + 1 }
  return .attrs fields positions id

/-- Tell the reuse engine that the running value uses a cached source name. -/
def noteSource (path : String) : EvalM Unit := do
  if (← get).config.maxCells = 0 && !immutablePath path then
    let some log := (← get).track.log | return
    log.modify (·.push { named := true, same := pure true })

def internName (name : String) : EvalM Unit :=
  modify fun s => { s with symbols := s.symbols.intern name }

/-- Pointer comparison and strict visitation follow symbol order. Public
    name enumeration and JSON still use lexicographic order. -/
def symbolOrder (m : Attrs) : EvalM (List (String × Addr)) := do
  if m.size < 2 then return m.toList
  let ids := (← get).symbols
  let entries := m.toList.map fun kv => (ids.rank kv.1, kv)
  return (entries.mergeSort (·.1 ≤ ·.1)).map Prod.snd

inductive Format where
  | json | nix | raw | toJSON | trace
  deriving BEq, Inhabited

/-- Each printed observation has its own set of already printed containers.
    JSON traversals track ancestors only and never elide shared values. -/
abbrev RenderM := StateT (Std.HashSet Nat) EvalM

/-- Explicit recursive calls let every operation spend one unit of depth
    without tying proofs to an opaque recursive interpreter. -/
structure Ops where
  eval : Env → Expr → EvalM Value
  force : Pos → Addr → EvalM Value
  apply : Pos → Value → Addr → EvalM Value
  equal : Pos → Value → Value → EvalM Bool
  less : Pos → Value → Value → EvalM Bool
  coerce : Pos → Bool → Bool → Value → EvalM NixString
  render : Pos → Format → List Addr → Value → RenderM NixString
  deep : Pos → Std.HashSet Addr → Addr → EvalM (Std.HashSet Addr)

def failAt (p : Pos) (category message : String) : EvalM α :=
  throw { pos := p, category, message }

def typeError (p : Pos) (expected : String) (v : Value) : EvalM α :=
  failAt p "type" s!"expected {expected}, found {v.kind}"

@[inline] def asBool (p : Pos) : Value → EvalM Bool
  | .bool b => pure b
  | v => typeError p "bool" v

@[inline] def asInt (p : Pos) : Value → EvalM Int
  | .int n => pure n
  | v => typeError p "int" v

def asFloat (p : Pos) : Value → EvalM Float
  | .int n => pure n.toFloat
  | .float n => pure n
  | v => typeError p "number" v

@[inline] def asAttrs (p : Pos) : Value → EvalM Attrs
  | .attrs m _ _ => pure m
  | v => typeError p "set" v

@[inline] def fieldsWithSites (p : Pos) : Value → EvalM (Attrs × Positions)
  | .attrs m sites _ => pure (m, sites)
  | v => typeError p "set" v

def updateSites (left : Positions) (right : Attrs) (sites : Positions) (sparse : Bool) : Positions :=
  FieldUpdates.update sparse left right sites

@[inline] def asList (p : Pos) : Value → EvalM (Array Addr)
  | .list xs => pure xs
  | v => typeError p "list" v

@[inline] def asStr (p : Pos) : Value → EvalM NixString
  | .str s => pure s
  | v => typeError p "string" v

def asName (p : Pos) (v : Value) : EvalM String := do
  let s ← asStr p v
  unless s.context.isEmpty do failAt p "type" "a name cannot contain a string context"
  return s.text

@[inline] def checkedInt (p : Pos) (i : Int) : EvalM Value := do
  unless inIntRange i do failAt p "overflow" "integer overflow"
  return .int i

@[inline] def Machine.tracked (s : Machine) (f : Track → Track) : Machine :=
  let t := s.track
  let s := { s with track := {} }
  { s with track := f t }

def Cell.completed : Cell → Bool
  | .succeeded _ | .failed _ => true
  | _ => false

def Cell.isReserved : Cell → Bool
  | .reserved => true
  | _ => false

/-- Remove the values that can reach the ones on the stack. Only values in the
    set are followed, since it has everything in between. -/
private partial def forget (rows readers : @& Packed) (clean : Marks) (stack : Array Addr) :
    Marks :=
  if h : stack.size > 0 then
    let x := stack[stack.size - 1]
    let (clean, stack) := row clean stack.pop (rows.get (x + 1)) (rows.get (x + 2))
    forget rows readers clean stack
  else clean
where
  row (clean : Marks) (stack : Array Addr) (i j : Nat) : Marks × Array Addr :=
    if i < j then
      let r := readers.get i
      if clean.contains r then row (clean.erase r) (stack.push r) (i + 1) j else row clean stack (i + 1) j
    else (clean, stack)

/-- Note that a value is suspect. A suspect that was neither clean nor settled
    is not below any clean value. -/
def Track.doubt (t : Track) (a : Addr) : Track :=
  let t := { t with suspects := t.suspects.insert a }
  if t.clean.isEmpty then t else
  let clean := t.clean
  let t := { t with clean := {} }
  { t with clean := forget t.rows t.readers (clean.erase a) #[a] }

/-- Everything that read this address must be checked before it is used again.
    Normally this includes indirect readers, and those of a suspect value are
    already suspect. In the eager phase a reader above the current level only
    joins the queue: its own readers follow if its value really changes. -/
def Track.markReaders (t : Track) (a : Addr) : Track := Id.run do
  let rows := t.rows
  let readers := t.readers
  let mut suspects := t.suspects
  let mut count := t.marked
  let mut todo := t.todo
  let mut clean := t.clean
  let order := t.order
  let eager := t.eager
  let level := t.level
  let runs := t.runs
  let epoch := t.epoch
  let t := { t with suspects := {}, todo := {}, clean := {} }
  let mut stack := #[a]
  while h : stack.size > 0 do
    let x := stack[stack.size - 1]
    stack := stack.pop
    -- The row of an address without an entry is empty.
    for i in [rows.get (x + 1):rows.get (x + 2)] do
      let r := readers.get i
      -- The index describes the previous version. A value that has run since
      -- may not read this address any more.
      unless suspects.contains r || (runs.getD r 1 == epoch && !t.reads r x) do
        suspects := suspects.insert r
        count := count + 1
        let place := order.get r
        if !clean.isEmpty && (place ≤ level || clean.contains r || t.stampOf r ≥ t.began) then
          clean := forget rows readers (clean.erase r) #[r]
        if eager && place > level then todo := todo.insert place r
        else stack := stack.push r
  return { t with suspects, marked := count, todo, clean }

/-- Values that ran or were checked in this version and rest on an address in
    `on`, by their latest reads. The index does not know those yet. A value is
    listed after what it read, so one pass finds nearly all of them, and it can
    start at the first use of the address. -/
private partial def Track.resting (t : @& Track) (start : Nat) (on : Std.HashSet Addr) (found : Array Addr) :
    Array Addr :=
  let (on', found') := pass start on found
  if found'.size == found.size then found else t.resting start on' found'
where
  pass (k : Nat) (on : Std.HashSet Addr) (found : Array Addr) : Std.HashSet Addr × Array Addr :=
    if h : k < t.recent.size then
      let r := t.recent[k]
      if on.contains r then pass (k + 1) on found
      else
        let (i, j) := t.readRange r
        if any on i j then pass (k + 1) (on.insert r) (found.push r) else pass (k + 1) on found
    else (on, found)
  any (on : @& Std.HashSet Addr) (i j : Nat) : Bool :=
    if i < j then on.contains (t.links.get i) || any on (i + 1) j else false

/-- The contents of an address changed. If this version already used the former
    contents, whatever rests on them is checked again. Values that are still
    running notice it by the counter. -/
def Track.change (t : Track) (a : Addr) (used : Bool) : Track :=
  let clock := t.clock + 1
  let t := { t with clock, changes := t.changes.insert a clock }.markReaders a
  if !used then t else
    let found := t.resting (t.uses.getD a 0) {a} #[]
    let t := { t with disturbed := t.disturbed + 1 }
    found.foldl (init := t) fun t r => (t.doubt r).markReaders r

/-- Leave the eager phase. Afterwards suspects are closed under readers. -/
def Track.settle (t : Track) : Track :=
  let queued := t.todo.values.toArray ++ t.running
  queued.foldl Track.markReaders { t with eager := false, todo := {}, running := #[] }

/-- Give an address its work or constant for this version. Equal contents keep
    the saved result. Otherwise the readers have to be checked again. -/
@[noinline] def Machine.install (s : Machine) (a : Addr) (c : Cell) : Machine :=
  let entry := s.track.workOf a
  let now := s.heap[a]!
  if entry.isReserved && now.isReserved then { s with heap := Heap.write s.heap a c } else
  let before := if entry.isReserved || !now.completed then now else entry
  let (same, frames) := Same.cell s.track.frames before c
  let s := if same then s else
    let old := s.track.prior.getD a now
    let was := old.completed
    let equal := was && c.completed && (Same.cell none old c).1
    let s := { s with heap := Heap.write s.heap a c }
    s.tracked fun t =>
      let used := t.usedNow a
      if c.completed then
        let t := t.drop a
        if (was || !entry.isReserved) && !equal then t.change a used else t
      else if entry.isReserved then
        if was then t.change a used else t
      else if used then { t with prior := if now.completed then t.prior.insert a now else t.prior }.change a true
      else (if now.completed then { t with prior := t.prior.insert a now } else t).markReaders a
  s.tracked fun t => { t with frames }

/-- A value that runs again hands out its former children first. -/
@[noinline] def Machine.allocTracked (s : Machine) (c : Cell) : Addr × Machine :=
  match s.track.queue[s.track.next]? with
  | some a =>
    let s := s.tracked fun t => { t with next := t.next + 1, kidStack := t.kidStack.push a }
    match c with
    | .reserved => (a, s)
    | c => (a, s.install a c)
  | none =>
    let a := s.heap.size
    (a, { s with heap := s.heap.push c }.tracked fun t => { t with kidStack := t.kidStack.push a })

/-- Imports are found by path. They belong to no value, because only the first
    importer in a version allocates one. -/
def Machine.shared (s : Machine) (c : Cell) : Addr × Machine :=
  let a := s.heap.size
  (a, { s with heap := s.heap.push c })

/-- No room, or an evaluation that records what it does. The latter keeps its
    own limit and sets the ordinary one to zero. Every allocation then arrives
    here, and ordinary evaluation needs no further test. -/
@[noinline] def allocFull (c : Cell) (p : Pos) : EvalM Addr := do
  if (← get).heap.size ≥ (← get).config.recordCells then failAt p "resource" "heap cell limit exceeded"
  if (← get).track.linksSize ≥ Packed.limit / 2 then failAt p "resource" "too many recorded reads"
  modifyGet (·.allocTracked c)

def alloc (c : Cell) (p : Pos := {}) : EvalM Addr := do
  let n ← pure (← get).heap.size
  if n ≥ (← get).config.maxCells then allocFull c p else
  modify fun s => { s with heap := s.heap.push c }
  return n

/-! The definitions above and below state what each step does. The compiler
    uses the `Fast` versions instead, by the equations marked `csimp`. A step
    returns a result record that its caller takes apart at once. The fast
    versions are inlined, so no record is allocated. State updates stay in
    separate functions: inlining those would share the reads of a machine
    with its update and touch the reference count of every field. -/

/-- One more than the next free address, or zero when the heap is full. -/
@[noinline] def Machine.nextSlot (s : @& Machine) : Nat :=
  if s.heap.size ≥ s.config.maxCells then 0 else s.heap.size + 1

@[noinline] def Machine.push (s : Machine) (c : Cell) : Machine :=
  { s with heap := s.heap.push c }

@[inline] def allocFast (c : Cell) (p : Pos) : EvalM Addr := fun s w =>
  match s.nextSlot with
  | 0 => allocFull c p s w
  | n + 1 => .ok n (s.push c) w

@[csimp] theorem alloc_eq_fast : @alloc = @allocFast := by
  funext c p s w
  unfold allocFast Machine.nextSlot Machine.push
  by_cases full : s.heap.size ≥ s.config.maxCells <;>
    simp [alloc, full, bind, EvalState.bind, pure, EvalState.pure, get, getThe, MonadStateOf.get,
      modify, modifyGet, MonadStateOf.modifyGet]

def putCell (a : Addr) (c : Cell) : EvalM Unit :=
  modify fun s => { s with heap := Heap.write s.heap a c }

/-- Fill an address that was allocated for a recursive binding. -/
def bindCell (a : Addr) (c : Cell) : EvalM Unit :=
  modify fun s => if s.config.maxCells = 0 then s.install a c else { s with heap := Heap.write s.heap a c }

@[inline] def ready (v : Value) : EvalM Addr := alloc (.evaluated (.ok v))

def getCell (p : Pos) (a : Addr) : EvalM Cell := do
  let some cell ← pure (← get).heap[a]?
    | failAt p "internal" s!"invalid heap address {a}"
  return cell

def resolveSlot (a : Addr) : EvalM Addr := do
  let redirects := (← get).redirects
  if redirects.isEmpty then return a
  return redirects.getD a a

@[noinline] def Machine.target (s : @& Machine) (a : Addr) : Addr :=
  if s.redirects.isEmpty then a else s.redirects.getD a a

@[inline] def resolveSlotFast (a : Addr) : EvalM Addr := fun s w => .ok (s.target a) s w

@[csimp] theorem resolveSlot_eq_fast : @resolveSlot = @resolveSlotFast := by
  funext a s w
  unfold resolveSlot resolveSlotFast Machine.target
  by_cases none : s.redirects.isEmpty <;>
    simp [none, bind, EvalState.bind, pure, EvalState.pure, get, getThe, MonadStateOf.get]

/-- Lexical POSIX normalization. Resolving symlinks is a separate file operation. -/
def normalize (dir path : String) : String := Id.run do
  let absolute := if path.startsWith "/" then path else dir ++ "/" ++ path
  let mut parts := []
  for part in absolute.splitOn "/" do
    if part == "" || part == "." then continue
    if part == ".." then parts := parts.drop 1 else parts := part :: parts
  return "/" ++ String.intercalate "/" parts.reverse

/-- Literals with no pending computation are visible to non-forcing traces.
    Paths here contain a single static fragment. Normalization performs no I/O. -/
def literalValue (dir : String) : Expr → Option Value
  | .int n => if inIntRange n then some (.int n) else none
  | .float n => some (.float n)
  | .str text => some (.string text)
  | .list [] => some (.list #[])
  | .homePath path => some (.path path)
  | .path [.str path] => if path.utf8ByteSize ≤ 16777216 then some (.path (normalize dir path)) else none
  | _ => none

def initialCell (env : Env) (e : Expr) : Cell :=
  match literalValue env.dir e.unloc with
  | some v => .evaluated (.ok v)
  | none => .suspended (.expr env e)

/-- Reusing the address of a lexical variable is observable when comparing
    nested functions. Do not collapse arbitrary equal expressions. -/
def delay (env : Env) (e : Expr) : EvalM Addr := do
  match e.unloc with
  | .var name =>
    if name != "__curPos" then
      if let some a := env.lookup name then return ← resolveSlot a
  | _ => pure ()
  alloc (initialCell env e) e.pos

def bump (f : Stats → Stats) : EvalM Unit :=
  modify fun s => { s with stats := f s.stats }

@[noinline, specialize] def Machine.count (f : Stats → Stats) (s : Machine) : Machine :=
  { s with stats := f s.stats }

@[inline] def bumpFast (f : Stats → Stats) : EvalM Unit := fun s w => .ok () (s.count f) w

@[csimp] theorem bump_eq_fast : @bump = @bumpFast := rfl

def appMany (ops : Ops) (p : Pos) (fn : Value) (args : List Addr) : EvalM Value :=
  args.foldlM (fun v a => ops.apply p v a) fn

/-- Most callers write out one or two arguments. Inlining then removes the list. -/
@[inline] def appManyFast (ops : Ops) (p : Pos) (fn : Value) (args : List Addr) : EvalM Value :=
  match args with
  | [a] => ops.apply p fn a
  | [a, b] => do ops.apply p (← ops.apply p fn a) b
  | args => appManySlow ops p fn args
where
  @[noinline] appManySlow (ops : Ops) (p : Pos) (fn : Value) (args : List Addr) : EvalM Value :=
    appMany ops p fn args

@[csimp] theorem appMany_eq_fast : @appMany = @appManyFast := by
  funext ops p fn args s w
  unfold appManyFast
  split
  · simp only [appMany, List.foldlM, bind, EvalState.bind, pure, EvalState.pure]
    cases ops.apply p fn _ s w <;> rfl
  · simp only [appMany, List.foldlM, bind, EvalState.bind, pure, EvalState.pure]
    cases ops.apply p fn _ s w with
    | ok v t w' =>
      dsimp only
      cases ops.apply p v _ t w' <;> rfl
    | error => rfl
    | ioError => rfl
  · rfl

end NixLean.Runtime
