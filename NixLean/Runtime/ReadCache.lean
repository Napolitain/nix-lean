import NixLean.Semantics.ReadCache
import NixLean.Runtime.Cache

/-! In-memory dependency tracking for the read-only scalar fragment. -/
namespace NixLean.ReadCache

abbrev Facts := List (String × Observation)

structure Snapshot where
  policy : Policy
  facts : Facts
  deriving DecidableEq, Repr

/-- Conservative syntax-directed support. References in both arms of
    a conditional matter for reuse. Unbound names stay unbound because the
    plan of possible bindings is part of the key. -/
def probes (q : Query) : List Probe :=
  (Cache.dependencies q.term).filterMap (fun x => q.bindings.lookup x)

/-- A positive search records both the chosen target and all preceding
    negative observations. A failed search records every attempted path. -/
def trace (w : World) : List String → Facts
  | [] => []
  | path :: rest =>
    let value := observe w path
    (path, value) :: (if value = .missing then trace w rest else [])

def snapshot (q : Query) (w : World) : Snapshot :=
  ⟨w.policy, (probes q).flatMap (fun p => trace w (candidates w.policy p.location))⟩

private def identified : Option String → Bool
  | some id => !id.isEmpty
  | none => false

def Policy.known (p : Policy) : Bool :=
  p.schema == 1 && identified p.provider && identified p.builtinRevision

def Observation.known : Observation → Bool
  | .unavailable | .found _ .unavailable => false
  | _ => true

def Snapshot.known (s : Snapshot) : Bool :=
  s.policy.known && s.facts.all (fun fact => fact.2.known)

/-- Recheck saved requests against one new immutable world. A hit never
    walks the scalar syntax, projects probes or constructs an environment. -/
def matchesWorld (s : Snapshot) (w : World) : Bool :=
  s.known && decide (s.policy = w.policy) &&
    s.facts.all (fun (path, observed) => decide (observed = observe w path))

structure Payload where
  saved : Snapshot
  answer : Core.Outcome
  deriving Repr

/-- Snapshot and outcome must originate in the same world. -/
def ValidAt (q : Query) (data : Payload) (w : World) : Prop :=
  data.saved = snapshot q w ∧ data.answer = fresh q w

/-- The proof is erased. Neither an unverified result nor a payload copied
    from a different query can serve as an entry on its own. -/
structure Entry (q : Query) where
  data : Payload
  origin : ∃ w, ValidAt q data w

def create (q : Query) (w : World) : Entry q :=
  ⟨⟨snapshot q w, fresh q w⟩, w, rfl, rfl⟩

structure Update (q : Query) where
  entry : Entry q
  hit : Bool

def refresh (q : Query) (prior : Option (Entry q)) (w : World) : Update q :=
  match prior with
  | none => ⟨create q w, false⟩
  | some entry =>
    if matchesWorld entry.data.saved w then ⟨entry, true⟩ else ⟨create q w, false⟩

/-- A raw payload has no authority. The caller needs a trusted, correctly
    keyed in-memory entry to compare it against. Even a match still needs
    world validation. No disk decoding or authentication is implied. -/
def validate {q : Query} (trusted : Option (Entry q)) (raw : Payload) : Option (Entry q) :=
  match trusted with
  | none => none
  | some e =>
    if decide (raw.saved = e.data.saved) && Cache.same (some raw.answer) (some e.data.answer) then
      some e
    else none

def refreshCandidate (q : Query) (trusted : Option (Entry q)) (raw : Payload) (w : World) : Update q :=
  refresh q (validate trusted raw) w

structure Item where
  query : Query
  update : Update query

def start (qs : List Query) (w : World) : List Item :=
  qs.map (fun q => ⟨q, refresh q none w⟩)

def refreshBatch (items : List Item) (w : World) : List Item :=
  items.map (fun item => ⟨item.query, refresh item.query (some item.update.entry) w⟩)

def answers (items : List Item) : List Core.Outcome :=
  items.map (·.update.entry.data.answer)

def hits (items : List Item) : List Bool :=
  items.map (·.update.hit)

end NixLean.ReadCache
