import NixLean.Runtime.Types
import NixLean.Proofs.Heap

/-!
The generic protocol keeps a separate Work value. The runtime keeps the
payload fields in the cell itself. These conversions are proof-only and
preserve even the representation of general, unary and binary calls.
-/
namespace NixLean.Runtime.Cell

abbrev Protocol := Heap.Cell Work Value Diagnostic

def pack : Protocol → Cell
  | .reserved => .reserved
  | .evaluating => .evaluating
  | .suspended w => .suspended w
  | .succeeded v => .succeeded v
  | .failed d => .failed d

def unpack : Cell → Protocol
  | .reserved => .reserved
  | .evaluating => .evaluating
  | .succeeded v => .succeeded v
  | .failed d => .failed d
  | .expr env term => .suspended (.expr env term)
  | .namedLambda env term name => .suspended (.namedLambda env term name)
  | .call f args => .suspended (.call f args)
  | .call1 f x => .suspended (.call1 f x)
  | .call2 f x y => .suspended (.call2 f x y)
  | .field a key => .suspended (.field a key)
  | .lookupPath => .suspended .lookupPath
  | .unavailable name => .suspended (.unavailable name)

theorem unpack_suspended (job : Work) : unpack (.suspended job) = .suspended job := by
  cases job <;> rfl

theorem unpack_evaluated (r : Except Diagnostic Value) : unpack (.evaluated r) = .evaluated r := by
  cases r <;> rfl

theorem unpack_pack (c : Protocol) : unpack (pack c) = c := by
  cases c with
  | suspended w => exact unpack_suspended w
  | _ => rfl

theorem pack_unpack (c : Cell) : pack (unpack c) = c := by
  cases c <;> rfl

@[simp] theorem suspended_ne_evaluating (w : Work) : suspended w ≠ .evaluating := by
  cases w <;> nofun

@[simp] theorem evaluated_ne_evaluating (r : Except Diagnostic Value) : evaluated r ≠ .evaluating := by
  cases r <;> nofun

theorem inspect_suspended (job : Work) : inspect (.suspended job) = .run (.suspended job) := by
  cases job <;> rfl

theorem inspect_evaluated (r : Except Diagnostic Value) : inspect (.evaluated r) = .cached r := by
  cases r <;> rfl

def packDemand : Heap.Demand Work Value Diagnostic → Heap.Demand Cell Value Diagnostic
  | .invalid => .invalid
  | .reentry => .reentry
  | .cached result => .cached result
  | .run job => .run (.suspended job)

theorem inspect_pack (c : Protocol) : inspect (pack c) = packDemand (Heap.inspect c) := by
  cases c with
  | suspended w => exact inspect_suspended w
  | _ => rfl

theorem inspect_at (h : Array Protocol) (a : Addr) :
    (h.map pack)[a]?.map inspect = (h[a]?.map Heap.inspect).map packDemand := by
  simp [Function.comp_def, inspect_pack]

theorem unpack_complete (retry : Diagnostic → Bool) (job : Work) (r : Except Diagnostic Value) :
    unpack (complete retry (.suspended job) r) = Heap.complete retry job r := by
  cases r with
  | ok => rfl
  | error e =>
    cases h : retry e with
    | true => simpa [complete, Heap.complete, h] using unpack_suspended job
    | false => simp [complete, Heap.complete, h, unpack]

theorem unpack_write (h : Array Cell) (a : Addr) (v : Cell) :
    (Heap.write h a v).map unpack = Heap.write (h.map unpack) a (unpack v) :=
  Array.map_setIfInBounds

/-- Use the same change and history relations as the generic heap.
    There is no extra transition for compacting or expanding a call. -/
def Change (x y : Cell) : Prop := Heap.Change x.unpack y.unpack
def History (h k : Array Cell) : Prop := Heap.History (h.map unpack) (k.map unpack)

theorem history_iff (h k : Array Protocol) :
    History (h.map pack) (k.map pack) ↔ Heap.History h k := by
  simp [History, Function.comp_def, unpack_pack]

theorem Change.install (w : Work) : Change .reserved (.suspended w) := by
  rw [Change, unpack_suspended]
  exact .install w

theorem Change.start (w : Work) : Change (.suspended w) .evaluating := by
  rw [Change, unpack_suspended]
  exact .start w

theorem Change.retry (w : Work) : Change .evaluating (.suspended w) := by
  rw [Change, unpack_suspended]
  exact .retry w

theorem Change.finish (r : Except Diagnostic Value) : Change .evaluating (.evaluated r) := by
  rw [Change, unpack_evaluated]
  exact .finish r

theorem History.refl (h : Array Cell) : History h h := Heap.History.refl _

theorem History.trans {h k m : Array Cell} (hk : History h k) (km : History k m) :
    History h m := Heap.History.trans hk km

theorem History.alloc {h k : Array Cell} (pre : History h k) (c : Cell) : History h (k.push c) := by
  rw [History, Array.map_push]
  exact .alloc pre _

theorem History.update {h k : Array Cell} {a : Addr} {c d : Cell}
    (pre : History h k) (found : k[a]? = some c) (step : Change c d) :
    History h (Heap.write k a d) := by
  rw [History, unpack_write]
  exact .update pre (by simp [found]) step

theorem History.stable {h k : Array Cell} (steps : History h k)
    {a : Addr} {r : Except Diagnostic Value} (found : h[a]? = some (.evaluated r)) :
    k[a]? = some (.evaluated r) := by
  have observed : (h.map unpack)[a]? = some (.evaluated r) := by simp [found, unpack_evaluated]
  have cached := Heap.History.stable steps observed
  rw [← unpack_evaluated] at cached
  simpa [Function.comp_def, pack_unpack] using congrArg (Option.map pack) cached

end NixLean.Runtime.Cell
