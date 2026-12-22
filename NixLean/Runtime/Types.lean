import NixLean.Runtime.EvalState
import NixLean.Runtime.FieldUpdates
import NixLean.Syntax.ImportSymbols
import NixLean.Runtime.Heap
import NixLean.Runtime.StringContext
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
    Multi-name binders and globals retain their ordered tables. -/
inductive Frames where
  | empty
  | table (bindings : Attrs) (outer : Frames)
  | param (name : String) (slot : Addr) (outer : Frames)
  deriving Inhabited

def Frames.lookup (name : String) : Frames → Option Addr
  | .empty => none
  | .table bindings outer =>
    match bindings.get? name with
    | some a => some a
    | none => lookup name outer
  | .param key a outer => if name == key then some a else lookup name outer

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
  { env with frames := .table frame env.frames }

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

/-- Read-only operations are supplied by the CLI. No store or daemon calls. -/
structure Files where
  resolve : String → Bool → IO (Except String (Option String))
  read : String → IO (Except String String)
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
def Config.maxListLength (config : Config) := min config.maxCells 1000000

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
  -- Only derivations computed in this evaluation can supply producer digests.
  derivationHashes : Std.TreeMap String (String × Bool) := {}
  plans : Store.Graph := {}
  planBytes : Nat := 0
  -- Printing observes the identity of a bindings table even after copying
  -- a Value. Reserve 0 for globals and 1 for the shared empty table.
  nextAttrs : Nat := 2
  stats : Stats := {}

abbrev EvalM := EvalState Diagnostic Machine

def newAttrs (fields : Attrs) (positions : Positions := {}) : EvalM Value := do
  if fields.isEmpty then return .attrs fields positions 1
  let id := (← get).nextAttrs
  modify fun s => { s with nextAttrs := id + 1 }
  return .attrs fields positions id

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

def alloc (c : Cell) (p : Pos := {}) : EvalM Addr := do
  let n ← pure (← get).heap.size
  if n ≥ (← get).config.maxCells then failAt p "resource" "heap cell limit exceeded"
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
  | 0 => failAt p "resource" "heap cell limit exceeded" s w
  | n + 1 => .ok n (s.push c) w

@[csimp] theorem alloc_eq_fast : @alloc = @allocFast := by
  funext c p s w
  unfold alloc allocFast Machine.nextSlot Machine.push
  by_cases full : s.heap.size ≥ s.config.maxCells <;>
    simp [full, bind, EvalState.bind, pure, EvalState.pure, get, getThe, MonadStateOf.get,
      modify, modifyGet, MonadStateOf.modifyGet, failAt, throw, throwThe, MonadExceptOf.throw]

def putCell (a : Addr) (c : Cell) : EvalM Unit :=
  modify fun s => { s with heap := Heap.write s.heap a c }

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
