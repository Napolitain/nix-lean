import NixLean.Eval.Interpreter
import NixLean.Runtime.CorePackage

/-! Reevaluate after an edit, running only the values whose work or inputs
    changed. See docs/REUSE.md for the algorithm and its proof on a model. -/
namespace NixLean.Runtime.Reuse

@[inline] private def track (f : Track → Track) : EvalM Unit := modify (·.tracked f)

/-- Attribute new file observations to the running value. -/
private def drain : EvalM Unit := do
  let some log := (← get).track.log | return
  if (← (log.get : IO _)).isEmpty then return
  let items ← (log.modifyGet fun xs => (xs, #[]) : IO _)
  track fun t => { t with observed := items.foldl (fun all o => all.push (t.cur, t.epoch, o)) t.observed }

private inductive Status where
  | ready | first | verify | rerun

@[noinline] private def status (s : @& Machine) (a : @& Addr) : Status :=
  let t := s.track
  let cell := s.heap[a]!
  if (t.workOf a).isReserved then
    match cell with
    | .reserved | .evaluating | .succeeded _ | .failed _ => .ready
    | _ => .first
  else match cell with
    | .evaluating => .ready
    | .succeeded _ | .failed _ =>
      if t.stale.contains a then .rerun
      else if t.suspects.contains a then .verify
      else .ready
    | _ => .rerun

/-- Whether a value was settled in this version, given that it is complete and
    neither stale nor suspect. -/
@[inline] private def settled (t : @& Track) (a : @& Addr) : Bool :=
  let place := t.order.get a
  (place != 0 && place ≤ t.level) || (t.workOf a).isReserved || t.stampOf a ≥ t.began

@[inline] private def pending (s : @& Machine) (a : @& Addr) : Bool :=
  let t := s.track
  t.suspects.contains a || t.stale.contains a || !s.heap[a]!.completed

/-- Whether an old value is demanded before its turn in the eager phase. -/
@[noinline] private def early (s : @& Machine) (a : @& Addr) : Bool :=
  let t := s.track
  t.eager && !settled t a && !t.clean.contains a && !pending s a

/-! A walk marks each value it meets with one byte: 1 when it is clean, 2 while
    its reads are visited, and 3 when it can reach something pending. Only the
    first remains afterwards. -/

private structure Walk where
  marks : ByteArray
  /-- Values marked 3. -/
  dirty : Array Addr := #[]
  /-- The values among them that were not pending yet. -/
  found : Array Addr := #[]
  steps : Nat := 0
  complete : Bool := true
  deriving Inhabited

private def markOf (marks : @& ByteArray) (a : Addr) : UInt8 := if h : a < marks.size then marks[a] else 0

private def reaches (links : @& Packed) (marks : @& ByteArray) (i j : Nat) : Bool :=
  if i < j then markOf marks (links.get i) == 3 || reaches links marks (i + 1) j else false
termination_by j - i

private def pushUnmarked (links : @& Packed) (marks : @& ByteArray) (i j : Nat) (stack : Array Nat) : Array Nat :=
  if i < j then
    let r := links.get (j - 1)
    pushUnmarked links marks i (j - 1) (if markOf marks r == 1 then stack else stack.push (2 * r))
  else stack
termination_by j - i

/-- Follow the reads below a value down to settled ones. An odd stack entry
    closes a value after its reads. -/
private partial def walk (s : @& Machine) (limit steps : Nat) (marks : ByteArray) (dirty found : Array Addr)
    (stack : Array Nat) : Walk :=
  if h : stack.size > 0 then
    let top := stack[stack.size - 1]
    let stack := stack.pop
    let a := top / 2
    let t := s.track
    let (i, j) := t.readRange a
    if top % 2 == 1 then
      if reaches t.links marks i j then walk s limit steps (marks.set! a 3) (dirty.push a) (found.push a) stack
      else walk s limit steps (marks.set! a 1) dirty found stack
    else
      let mark := markOf marks a
      if mark == 1 || mark == 3 then walk s limit steps marks dirty found stack
      -- A cycle among old reads has no lowest value to start from.
      else if mark == 2 || steps ≥ limit then { marks, dirty, found, steps, complete := false }
      else if pending s a then
        -- The index of the last version covers everything that can be pending
        -- below an old value.
        if a < marks.size then walk s limit steps (marks.set! a 3) (dirty.push a) found stack
        else { marks, dirty, found, steps, complete := false }
      else if settled t a || a ≥ marks.size then walk s limit steps marks dirty found stack
      else
        -- Read the marks before the update, which would copy them otherwise.
        let stack := pushUnmarked t.links marks i j (stack.push (2 * a + 1))
        walk s limit (steps + 1) (marks.set! a 2) dirty found stack
  else { marks, dirty, found, steps }

private def walkSteps : Nat := 4000000

@[noinline] private def walkFrom (s : @& Machine) (marks : ByteArray) (a : @& Addr) : Walk :=
  walk s (walkSteps - s.track.walked) 0 marks #[] #[] #[2 * a]

@[noinline] private def takeClean (s : Machine) : ByteArray × Machine :=
  let marks := s.track.clean.bytes
  (marks, s.tracked fun t => { t with clean := {} })

/-- Queue what the walk found. An unordered value has no place in the queue, so
    its readers are suspect too. -/
private def _root_.NixLean.Runtime.Track.found (t : Track) (w : Walk) : Track :=
  let t := { t with walked := t.walked + w.steps }
  if !w.complete then t.settle else
  let bytes := w.dirty.foldl (init := w.marks) fun marks a => marks.set! a 0
  -- The count only has to be zero for an empty set.
  w.found.foldl (init := { t with clean := { bytes, count := bytes.size } }) fun t a =>
    let place := t.order.get a
    let t := { t with suspects := t.suspects.insert a }
    if place == 0 then t.markReaders a else { t with todo := t.todo.insert place a }

/-- A settled value may start to read one whose turn has not come. Find out
    whether anything queued can still change it. Only the values between the
    two are checked early, and the phase goes on. -/
@[noinline] private def ahead (s : Machine) (a : Addr) : Machine :=
  let (marks, s) := takeClean s
  let w := walkFrom s marks a
  s.tracked (·.found w)

/-! Reads of the state go through functions that borrow it. An inlined read
    may be delayed past the next update, which then has to copy whole arrays. -/

/-- The clock and the number of disturbances. -/
@[noinline] private def moment (s : @& Machine) : Nat × Nat := (s.track.clock, s.track.disturbed)
@[noinline] private def stampOf (s : @& Machine) (a : @& Addr) : Nat := s.track.stampOf a
@[noinline] private def readsOf (s : @& Machine) (a : @& Addr) : Array Addr := s.track.readsOf a

/-- Whether to note the use of an address, and whether this version has used
    it before. Nothing changes during the first version. -/
@[noinline] private def usage (s : @& Machine) (a : @& Addr) : Bool × Bool :=
  let t := s.track
  let used := t.usedNow a
  (t.epoch != 1 && !used && !t.probe, used)

private structure Context where
  cur : Addr
  readBase : Nat
  kidBase : Nat
  queue : Array Addr
  next : Nat
  attrs : Nat

/-- Printing marks a repeated set by its number. Each value numbers its sets
    from its own range, so that a value that runs again repeats them. -/
private def identities (owner : Nat) : Nat := 2 + owner <<< 28

private def enter (a : Addr) (replay : Bool) : EvalM Context := do
  drain
  modifyGet fun s =>
    let t := s.track
    let s := { s with track := {} }
    let old : Context := ⟨t.cur, t.readBase, t.kidBase, t.queue, t.next, s.nextAttrs⟩
    let queue := if replay && t.epoch != 1 then t.kidsOf a else #[]
    (old, { s with nextAttrs := identities (a + 1), track := { t with
      cur := a, readBase := t.readStack.size, kidBase := t.kidStack.size, queue, next := 0 } })

/-- Return to the value that waits. What the finished one read is dropped. -/
private def _root_.NixLean.Runtime.Track.restore (t : Track) (c : Context) : Track :=
  { t with
    cur := c.cur, queue := c.queue, next := c.next
    readStack := t.readStack.shrink t.readBase, readBase := c.readBase
    kidStack := t.kidStack.shrink t.kidBase, kidBase := c.kidBase }

private def leave (c : Context) : EvalM Unit := do
  drain
  modify fun s => { s with nextAttrs := c.attrs }
  track (·.restore c)

/-- A limit stopped this value. It stays unsettled, and so do its readers,
    until one of them demands it again. -/
private def _root_.NixLean.Runtime.Track.defer (t : Track) (a : Addr) : Track :=
  (t.doubt a).markReaders a

/-- Record that a value holds as of now. After a disturbance during its run it
    may rest on former contents, so it only holds as of its start. -/
private def _root_.NixLean.Runtime.Track.finish (t : Track) (a : Addr) (since calm : Nat) : Track :=
  if t.epoch == 1 then t
  else if t.disturbed == calm then { t with stamps := t.stamps.insert a t.clock, recent := t.recent.push a }
  else { t with stamps := t.stamps.insert a since }.defer a

/-- Run a value and save its reads and children. An equal result keeps the
    old one, so its readers need not run. -/
private def compute (ops : Ops) (p : Pos) (a : Addr) (old : Option Cell) (used : Bool) : EvalM Value := do
  let job ← modifyGet fun s : Machine =>
    let cell := s.heap[a]!
    let job := if cell.completed || cell matches .evaluating then s.track.workOf a else cell
    (job, { s with heap := Heap.write s.heap a .evaluating }.tracked fun t =>
      if t.eager then { t with running := t.running.push a } else t)
  let context ← enter a true
  let (since, calm) ← modifyGet fun s : Machine => (moment s, s)
  let result : Except Diagnostic Value ← try pure (.ok (← runPacked ops p job)) catch e => pure (.error e)
  if let .error e := result then
    if e.category == "resource" then
      modify fun s => { s with heap := Heap.write s.heap a job }.tracked fun t =>
        let t := match old with
          | some before => { t with prior := t.prior.insert a before }
          | none => t
        { t with running := if t.eager then t.running.pop else t.running }.defer a
      leave context
      throw e
  drain
  let cell := Cell.evaluated result
  let same := match old with
    | some before => (Same.cell none before cell).1
    | none => false
  let final := if same then old.getD cell else cell
  modify fun s =>
    let s := { s with heap := Heap.write s.heap a final, nextAttrs := context.attrs, stats := { s.stats with forced := s.stats.forced + 1 } }
    s.tracked fun t =>
      let t := (t.record a job).restore context
      let t := { t with reran := t.reran + 1 }
      if t.epoch == 1 then t else
      let t := { t with prior := t.prior.erase a, stale := t.stale.erase a
                        suspects := t.suspects.erase a, runs := t.runs.insert a t.epoch }
      let t := if !t.eager then t else
        let t := { t with running := t.running.pop }
        if (t.order.get a) == 0 then { t with order := t.order.set a t.level } else t
      let t := if same then t
        else if old.isNone && !used then { t with clock := t.clock + 1, changes := t.changes.insert a (t.clock + 1) }
        else t.change a used
      t.finish a since calm
  match final with
  | .succeeded v => return v
  | .failed e => throw e
  | _ => failAt p "internal" "expected a completed value"

/-- A read that is still running closes a cycle. The value then has to run, so
    that it meets the infinite recursion itself. -/
@[noinline] private def differs (s : @& Machine) (r : @& Addr) (since : @& Nat) : Bool :=
  s.track.changeOf r > since || s.heap[r]! matches .evaluating

/-- Demand the recorded reads in order and stop at the first change. -/
private def unchanged (ops : Ops) (p : Pos) (a : Addr) : EvalM Bool := do
  let (reads, since) ← modifyGet fun s : Machine => ((readsOf s a, stampOf s a), s)
  for r in reads do
    try discard <| ops.force p r
    catch e => if e.category == "resource" then throw e
    let newer ← modifyGet fun s : Machine => (differs s r since, s)
    if newer then return false
  return true

def force (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let (state, used) ← modifyGet fun s : Machine =>
    let s := if early s a then ahead s a else s
    let state := if a < s.heap.size then status s a else .ready
    let (note, used) := usage s a
    let s := if note then s.tracked fun t => { t with uses := t.uses.insert a t.recent.size }
      else if s.track.probe then s.tracked fun t => { t with probe := false } else s
    ((state, used), s.tracked fun t =>
      if t.readStack.size > t.readBase && t.readStack.back? == some a then t
      else { t with readStack := t.readStack.push a })
  match state with
  | .ready =>
    match ← getCell p a with
    | .succeeded v => modify (·.hit); return v
    | .failed e => modify (·.hit); throw e
    | .evaluating => failAt p "recursion" "infinite recursion encountered"
    | _ => failAt p "internal" "uninitialized recursive binding"
  | .first => compute ops p a none used
  | .rerun =>
    let old ← modifyGet fun s : Machine =>
      let cell := s.heap[a]!
      (if cell.completed then some cell else s.track.prior[a]?, s)
    compute ops p a old used
  | .verify =>
    let cell ← getCell p a
    modify fun s => { s with heap := Heap.write s.heap a .evaluating }
    let context ← enter a false
    let (since, calm) ← modifyGet fun s : Machine => ((stampOf s a, (moment s).2), s)
    let same ← try unchanged ops p a catch e => do
      modify fun s => { s with heap := Heap.write s.heap a cell }.tracked (·.defer a)
      leave context
      throw e
    leave context
    if same then
      modify fun s => { s with heap := Heap.write s.heap a cell }.tracked fun t =>
        { t with suspects := t.suspects.erase a, verified := t.verified + 1 }.finish a since calm
      match cell with
      | .succeeded v => return v
      | .failed e => throw e
      | _ => failAt p "internal" "expected a completed value"
    else compute ops p a (some cell) used

def operations (prim : Primitives) : Nat → Ops
  | 0 => Runtime.operations prim 0
  | n + 1 =>
    let next := Thunk.mk fun _ => operations prim n
    { eval := fun env e => eval next.get env e
      force := fun p a => force next.get p a
      apply := fun p f a => applyValue prim next.get p f a
      equal := fun p a b => equal next.get p a b
      less := fun p a b => less next.get p a b
      coerce := fun p m c v => coerce next.get p m c v
      render := fun p f ps v => render next.get p f ps v
      deep := fun p seen a => deep next.get p seen a }

/-- Record every observation of a file that can change. It is repeated before
    the next version and compared exactly. -/
def recording (log : IO.Ref (Array Observed)) (files : Files) : Files :=
  let watch {α : Type} (eq : α → α → Bool) (source : Bool) (path : String) (query : IO (Except String α)) :
      IO (Except String α) := do
    let result ← query
    unless immutablePath path do
      let same : IO Bool := do
        match result, ← query with
        | .ok a, .ok b => return eq a b
        | .error a, .error b => return a == b
        | _, _ => return false
      log.modify (·.push { source, same })
    return result
  { files with
    resolve := fun path i => watch (· == ·) false path (files.resolve path i)
    read := fun path => watch (· == ·) false path (files.read path)
    readImport? := some fun path => do
      let result ← files.read path
      unless immutablePath path do
        if let .ok text := result then
          log.modify (·.push { imported := some (path, text), same := return (← files.read path).toOption == some text })
        else log.modify (·.push { same := return (← files.read path).toOption.isNone })
      return result
    readBytes := fun path => watch (· == ·) false path (files.readBytes path)
    fileType := fun path => watch (· == ·) false path (files.fileType path)
    readDir := fun path => watch (· == ·) false path (files.readDir path)
    sourceReader :=
      { read := fun path n => watch sameNode true path (files.sourceReader.read path n)
        ownerModes := fun paths => do
          let result ← files.sourceReader.ownerModes paths
          let mine := paths.filter (!immutablePath ·)
          unless mine.isEmpty do
            if let .ok bits ← files.sourceReader.ownerModes mine then
              log.modify (·.push { source := true, same := return (← files.sourceReader.ownerModes mine).toOption == some bits })
          return result } }
where
  sameNode : Source.Node → Source.Node → Bool
    | .regular a x, .regular b y => a == b && x == y
    | .pendingMode a, .pendingMode b => a == b
    | .directory a, .directory b => a == b
    | .symlink a, .symlink b => a == b
    | _, _ => false

/-- Owner of the observations made outside any value. -/
private def outer : Addr := 1 <<< 60

-- The passes over all links are tail recursive functions. A loop with several
-- mutable variables would allocate a tuple in every round.

/-- Count the readers of `r` at `r + 1`, for the values from `a` below `n`. The
    reads from `i` to `j` are left of the value before them. -/
private def countReads (t : @& Track) (n a i j : Nat) (rows : Packed) : Packed :=
  if i < j then
    let r := t.links.get i + 1
    countReads t n a (i + 1) j (rows.set r (rows.get r + 1))
  else if a < n then
    let (i, j) := t.readRange a
    countReads t n (a + 1) i j rows
  else rows
termination_by (n - a, j - i)

private def sumRows (n i sum : Nat) (rows : Packed) : Packed :=
  if i < n then
    let sum := sum + rows.get (i + 1)
    sumRows n (i + 1) sum (rows.set (i + 1) sum)
  else rows
termination_by n - i

/-- Fill each row from its end. Afterwards entry `r + 1` is where row `r`
    starts, so the rows only have to move by one place. The reads from `i` to
    `j` belong to the value before `a`. -/
private def fillReads (t : @& Track) (n a i j : Nat) (rows readers : Packed) : Packed × Packed :=
  if i < j then
    let r := t.links.get i + 1
    let place := rows.get r - 1
    fillReads t n a (i + 1) j (rows.set r place) (readers.set place (a - 1))
  else if a < n then
    let (i, j) := t.readRange a
    fillReads t n (a + 1) i j rows readers
  else (rows, readers)
termination_by (n - a, j - i)

/-- Invert the recorded reads. This runs after a version is answered, so it
    does not delay the next one. -/
def index (s : Machine) : Machine :=
  let shared := s.imported
  let n := s.heap.size
  s.tracked fun t => Id.run do
  let t := { t with rows := {}, readers := {}, order := {} }
  let rows := countReads t t.work.size 0 0 0 (Packed.zeros (n + 2))
  let rows := sumRows n 0 0 rows
  let total := rows.get n
  let (rows, readers) := fillReads t t.work.size 0 0 0 rows (Packed.zeros total)
  let rows := rows.set (n + 1) total
  let runs := t.runs
  let observed := t.observed.filter fun (a, epoch, o) =>
    match o.imported with
    | some (path, _) => shared.contains path || runs.getD a 1 == epoch
    | none => o.source || (a != outer && runs.getD a 1 == epoch)
  -- Readers of a suspect value are suspect. Keep that true of the new index.
  let mut suspects := t.suspects
  let t := { t with suspects := {} }
  let mut stack := suspects.toArray
  while h : stack.size > 0 do
    let x := stack[stack.size - 1]
    stack := stack.pop
    for i in [rows.get (x + 1):rows.get (x + 2)] do
      let r := readers.get i
      unless suspects.contains r do
        suspects := suspects.insert r
        stack := stack.push r
  return { t with rows, readers, observed, suspects }

/-- Push the reads from `i` to `j` that were not entered, the first on top. -/
private def pushReads (t : @& Track) (entered : @& ByteArray) (i j : Nat) (stack : Array Nat) : Array Nat :=
  if i < j then
    let r := t.links.get (j - 1)
    pushReads t entered i (j - 1) (if entered.get! r == 0 then stack.push (2 * r) else stack)
  else stack
termination_by j - i

/-- Postorder without recursion into the reads. An entered value waits below
    its reads. An odd stack entry closes it. -/
private partial def postorder (t : @& Track) (place : Nat) (order : Packed) (entered : ByteArray)
    (stack : Array Nat) : Packed :=
  if h : stack.size > 0 then
    let top := stack[stack.size - 1]
    let stack := stack.pop
    let a := top / 2
    if top % 2 == 1 then postorder t (place + 1) (order.set a (place + 1)) entered stack
    else if entered.get! a != 0 then postorder t place order entered stack
    else
      let entered := entered.set! a 1
      if (t.workOf a).isReserved then postorder t place order entered stack
      else
        let (i, j) := t.readRange a
        let stack := pushReads t entered i j (stack.push (2 * a + 1))
        postorder t place order entered stack
  else order

/-- Number the values behind the last answer so that each comes after its reads. -/
def arrange (s : Machine) : Machine :=
  let n := s.heap.size
  s.tracked fun t =>
    let t := { t with order := {} }
    let entered := ByteArray.mk (Array.replicate n 0)
    let order := postorder t 0 (Packed.zeros n) entered (t.readStack.reverse.map (2 * ·))
    { t with order, clean := .zeros n }

structure Session where
  ops : Ops
  config : Config
  dir : String
  term : Expr
  /-- Reads the outer file again. An expression argument never changes. -/
  read : IO (Except Diagnostic String)
  parse : String → Parser.Symbols → Except Diagnostic (Expr × Parser.Symbols)
  text : String
  /-- Symbols before the outer file is parsed. -/
  first : Parser.Symbols
  observe : Ops → Pos → Value → EvalM String
  log : IO.Ref (Array Observed)
  /-- Forget what a file cache of the host knows about files that can change. -/
  renew : IO Unit := pure ()

@[noinline] private def outerKids (s : @& Machine) : Array Addr := s.track.kidStack
@[noinline] private def stepLimit (s : @& Machine) : Nat := s.config.maxSteps
@[noinline] private def exhausted (s : @& Machine) : Bool := s.stats.expressions ≥ s.config.maxSteps

/-- The outer expression runs in every version. Its children keep their
    addresses like those of any other value. -/
private def root (c : Session) (kids : Array Addr) : EvalM String := do
  modify fun s => { s with nextAttrs := identities 0 }
  track fun t => { t with
    cur := outer, readStack := #[], readBase := 0, kidStack := #[], kidBase := 0, queue := kids, next := 0 }
  let value ← c.ops.eval { frames := .table (← get).globals .empty, dir := c.dir } c.term
  let text ← c.observe c.ops c.term.pos value
  drain
  return text

/-- Settle queued values from the lowest place up. A value whose reads kept
    their answers costs one check. Its readers are not visited.

    A queued value may be one that the new version never demands, and such a
    value need not terminate. A value stopped by a limit is therefore left to
    its readers, and all of this work together has a step budget. -/
private partial def sweep (c : Session) : EvalM Unit := do
  let some (place, a) ← modifyGet fun s : Machine =>
    (if s.track.eager then s.track.todo.minEntry? else none, s) | return
  -- The value counts as running even while it is only checked: its readers
  -- have not been marked, and this phase can end before its check does.
  track fun t => { t with todo := t.todo.erase place, level := place, running := #[a], probe := true }
  try discard <| c.ops.force c.term.pos a
  catch _ => pure ()
  if ← modifyGet fun s : Machine => (exhausted s, s) then return
  sweep c

/-- Steps for the values settled before the outer expression runs. -/
private def sweepSteps : Nat := 4000000

/-- The arguments below are read from a state that the call then updates.
    Without a real call they could be read afterwards, and the old state would
    stay alive until then. -/
@[noinline] private def settleWithin (c : Session) (limit : Nat) : EvalM Unit := do
  modify fun s => { s with config := { s.config with maxSteps := min limit sweepSteps } }
  sweep c
  modify fun s => { s with config := { s.config with maxSteps := limit }, stats := {} }.tracked (·.settle)

/-- Run the outer expression until no change disturbed its run. -/
@[noinline] private def steady (c : Session) (kids : Array Addr) (calm : Nat) : Nat → EvalM String
  | 0 => failAt c.term.pos "internal" "values kept changing"
  | n + 1 => do
    let text ← root c kids
    let (kids, now) ← modifyGet fun s : Machine => ((outerKids s, (moment s).2), s)
    if now == calm then return text
    steady c kids now n

@[noinline] private def finishRun (c : Session) (kids : Array Addr) : EvalM String := fun s =>
  steady c kids (moment s).2 3 s

@[noinline] private def rerun (c : Session) (kids : Array Addr) (limit : Nat) : EvalM String := do
  settleWithin c limit
  finishRun c kids

structure Answer where
  text : Except Diagnostic String
  /-- Why everything was evaluated, or `none` for an incremental answer. -/
  full : Option String
  reran : Nat
  verified : Nat
  marked : Nat

private def answer (full : Option String) (r : Except Diagnostic String) (s : Machine) : Answer :=
  ⟨r, full, s.track.reran, s.track.verified, s.track.marked⟩

/-- Evaluate everything and record it. -/
def start (c : Session) (reason : String := "first") : IO (Answer × Machine) := do
  c.log.set #[]
  let action : EvalM String := do
    discard installGlobals
    modify fun s => { s with
      track := { log := some c.log }
      config := { s.config with maxCells := 0, recordCells := c.config.maxCells } }
    root c #[]
  let (r, s) ← action.run.run { config := { c.config with files := recording c.log c.config.files } }
  return (answer (some reason) r s, s)

/-- A value whose observations changed has to run again if it is demanded. -/
private def _root_.NixLean.Runtime.Track.expire (t : Track) (a : Addr) : Track :=
  if a == outer then t else
  let t := { t with stale := t.stale.insert a }
  let place := t.order.get a
  if place == 0 || t.suspects.contains a then t.markReaders a
  else { t with suspects := t.suspects.insert a, todo := t.todo.insert place a }

/-- The numbers of the observations that no longer hold. -/
private def changed (s : @& Machine) : IO (Array Nat) := do
  let mut out := #[]
  for h : i in [0:s.track.observed.size] do
    unless ← (s.track.observed[i].2.2).same do out := out.push i
  return out

/-- Parse a changed file as an import does. This also finds undefined names. -/
private def parseChanged (s : @& Machine) (parse : String → String → Parser.Symbols → Except Diagnostic (Expr × Array String))
    (path text : String) : Except Diagnostic (Expr × Array String) := do
  let (term, added) ← parse text path s.symbols
  validateScoped term (if s.config.host.isSome then hostNames else [])
  return (term, added)

/-- Whether a changed import cannot be parsed now. -/
private def broken (s : @& Machine) (changes : @& Array Nat) : IO Bool := do
  let some parseImport := s.config.files.parseImport? | return false
  for i in changes do
    let some (_, _, o) := s.track.observed[i]? | continue
    let some (path, _) := o.imported | continue
    if let .ok text ← s.config.files.read path then
      if let .error _ := parseChanged s parseImport path text then return true
  return false

/-- Apply changed files to the previous version. An error asks for a full
    evaluation: state outside the recorded reads may have changed. -/
private def apply (s : Machine) (changes : Array Nat) : IO (Except String Machine) := do
  if !s.redirects.isEmpty then return .error "overrides"
  let mut s := s.tracked fun t => { t with
    epoch := t.epoch + 1, began := t.clock + 1, clock := t.clock + 1, recent := #[], uses := {}, disturbed := 0
    eager := true, level := 0, todo := {}, running := #[], frames := none
    reran := 0, verified := 0, marked := 0, walked := 0 }
  let mut parsed : Std.HashMap String String := {}
  let mut sources := false
  let observed := s.track.observed
  for i in changes do
    let some (a, _, o) := observed[i]? | continue
    sources := sources || o.source
    let place := o.imported.bind fun (path, _) => s.imported[path]?.map (path, ·)
    match place with
    | some (path, addr) =>
      if parsed.contains path then continue
      let .ok text ← s.config.files.read path | return .error "unreadable import"
      parsed := parsed.insert path text
      let some parseImport := s.config.files.parseImport? | return .error "parser"
      match parseChanged s parseImport path text with
      | .ok (term, added) =>
        let env : Env := { frames := .table s.globals .empty, dir := ((System.FilePath.mk path).parent.getD "/").toString }
        s := { s with symbols := s.symbols.commit added }.install addr (.suspended (.expr env term))
      -- Whoever still imports the file reports the error.
      | .error d => s := s.install addr (.evaluated (.error d))
      s := s.tracked fun t =>
        let place := t.order.get addr
        if place == 0 || (t.workOf addr).isReserved then t
        else { t with suspects := t.suspects.insert addr, todo := t.todo.insert place addr }
    | none => s := s.tracked (·.expire a)
  if sources then
    -- Any cached name may be out of date. All users ask for theirs again.
    s := { s with sourceNames := {}, sourceRoots := {} }
    for (a, _, o) in s.track.observed do
      if o.source || o.named then s := s.tracked (·.expire a)
  -- An import is observed when its file is parsed. Keep exactly the contents
  -- parsed above, since the file may have changed again.
  let read := s.config.files.read
  let mut kept := #[]
  for (a, n, o) in s.track.observed do
    if sources && (o.source || o.named) then continue
    match o.imported with
    | some (path, _) =>
      if let some text := parsed[path]? then
        kept := kept.push (a, n, { imported := some (path, text), same := return (← read path).toOption == some text })
      else kept := kept.push (a, n, o)
    | none => kept := kept.push (a, n, o)
  return .ok (s.tracked fun t => { t with observed := kept })

/-- A file with a syntax error or an undefined name usually decides the answer after little work. A
    short evaluation from scratch finds that error and leaves the previous
    version alone, so that the corrected file is compared with the last good
    one. `none` if it takes longer or finds something else. -/
private def brief (c : Session) : IO (Option Answer) := do
  let (a, _) ← start { c with config := { c.config with maxSteps := min c.config.maxSteps sweepSteps } } "broken file"
  c.log.set #[]
  match a.text with
  | .error e => return if ["syntax", "undefined"].contains e.category then some a else none
  | .ok _ => return none

/-- The answer for the current files, given the outer expression. An error is
    an answer like any other, and the version that has it can be reused. -/
private def update (c : Session) (previous : Machine) : IO (Answer × Machine) := do
  c.log.set #[]
  let changes ← changed previous
  if ← broken previous changes then
    if let some a ← brief c then return (a, previous)
  match ← apply previous changes with
  | .error reason => start c reason
  | .ok s =>
    c.log.set #[]
    let s := { s with stats := {} }
    let (r, s) ← (rerun c (outerKids s) (stepLimit s)).run.run s
    match r with
    | .ok _ => if !s.redirects.isEmpty then start c "overrides" else return (answer none r s, s)
    | .error e =>
      -- Which value of a cycle reports it depends on where evaluation enters.
      -- Limits also count work that a new process would not repeat.
      if ["resource", "internal", "recursion"].contains e.category then start c s!"failure: {e}"
      else return (answer none r s, s)

/-- Read the outer file again and answer. When it cannot be parsed, the
    previous version is kept for the next attempt. -/
def next (c : Session) (previous : Machine) : IO (Session × Answer × Machine) := do
  let fail (d : Diagnostic) := (c, ({ text := .error d, full := none, reran := 0, verified := 0, marked := 0 } : Answer), previous)
  c.renew
  let text ← match ← c.read with
    | .ok text => pure text
    | .error d => return fail d
  if text == c.text then return (c, ← update c previous)
  -- A full evaluation numbers the symbols from the start, as a new process does.
  match c.parse text c.first, c.parse text previous.symbols with
  | .ok (_, first), .ok (term, symbols) =>
    let c := { c with text, term, config := { c.config with symbols := first } }
    return (c, ← update c { previous with symbols })
  | .error d, _ | _, .error d => return fail d

end NixLean.Runtime.Reuse
