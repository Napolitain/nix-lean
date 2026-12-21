import NixLean.Proofs.RecursiveObserve
import NixLean.Semantics.Lazy

/-! Agreement with the independent small-step calculus for its shared syntax. -/
namespace NixLean.Recursive
open NixLean.Runtime

private def fn : Lazy.Value := .closure (.var 1) [0]
private def rhs := Lazy.Term.lam (.var 1)
private def delayed : Lazy.Store := #[.suspended (rhs, [0])]

def applyN : Nat → Lazy.Term
  | 0 => .var 0
  | n+1 => .app (applyN n) .raise

/-- Ignoring even a direct self reference makes no demand on either
    machine. Both leave the recursive suspension available. -/
theorem unused_refines (prim : Primitives) (depth : Nat) (p q : Pos)
    (outer : Env) (c : Code) (s : Machine) (n : Int64)
    (space : s.heap.size < s.config.maxCells)
    (steps : s.stats.expressions + 2 ≤ s.config.maxSteps)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty) :
    let loop := {c with kind := Producer.self}
    let input := loop.term p (.loc q (.int n.toInt))
    let final := loop.install outer (Interpreter.advance s 2)
    Lazy.Evaluates (Lazy.initial (.letRec (.var 0) (.atom n))) 2
      ⟨.ret (.ok (.atom n)), #[.suspended (.var 0, [0])], [], []⟩ ∧
    ((operations prim (depth+2)).eval outer input).run.run s =
      pure (.ok (.int n.toInt), final) ∧ Protects s final :=
  let protectedCells := install_protects outer {c with kind := .self} s
  ⟨.step .letRec (.step .atom .done),
    (unused prim depth p q outer {c with kind := .self} s n space steps name direct).1,
    ⟨protectedCells.legal, protectedCells.live⟩⟩

/-- A direct alias denotes the same sole bound location. In the function
    body index 0 is the formal and index 1 is the recursive binding. -/
inductive Model : Producer → Nat → Lazy.Term → Prop where
  | blackHole : Model .self 0 (.letRec (.var 0) (.var 0))
  | function (n) : Model .constant n (.letRec (.lam (.var 1)) (applyN n))

inductive Reflect : Lazy.Result → View → Prop where
  | blackHole : Reflect (.error .recursion) .recursion
  | function : Reflect (.ok (.closure (.var 1) [0])) .function

private def arg := Lazy.Frame.arg .raise [0]

private theorem consume (n : Nat) (h : Lazy.Store) (ready : h[0]? = some (.evaluated (.ok fn))) :
    ∃ out, Lazy.Evaluates ⟨.ret (.ok fn), h, List.replicate n arg, [0]⟩ (n * 3)
      ⟨.ret (.ok fn), out, [], [0]⟩ := by
  induction n generalizing h with
  | zero => exact ⟨_, .done⟩
  | succ n ih =>
    let more := h.push (.suspended (.raise, [0]))
    have still : more[0]? = some (.evaluated (.ok fn)) := by
      have index := (Array.getElem?_eq_some_iff.mp ready).choose
      unfold more
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt index)]
      exact ready
    obtain ⟨out, later⟩ := ih more still
    refine ⟨out, ?_⟩
    rw [List.replicate_succ, Nat.succ_mul]
    exact .step .enter (.step (.var (a := 0) rfl) (.step (.hit still) later))

private theorem push (n : Nat) (k : List Lazy.Frame) {budget : Nat} {last : Lazy.State}
    (tail : Lazy.Evaluates
      ⟨.eval (.var 0) [0], delayed, List.replicate n arg ++ k, []⟩ budget last) :
    Lazy.Evaluates ⟨.eval (applyN n) [0], delayed, k, []⟩ (budget + n) last := by
  induction n generalizing k with
  | zero => exact tail
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc] at tail
    exact .step .app (ih (arg :: k) tail)

theorem function_evaluates (n : Nat) :
    ∃ out, Lazy.Evaluates (Lazy.initial (.letRec (.lam (.var 1)) (applyN n))) (n * 3 + 4 + n + 1)
      ⟨.ret (.ok (.closure (.var 1) [0])), out, [], [0]⟩ := by
  obtain ⟨out, rest⟩ := consume n #[.evaluated (.ok fn)] rfl
  refine ⟨out, .step .letRec (push n [] ?_)⟩
  rw [List.append_nil]
  exact .step (.var (a := 0) rfl)
    (.step (.force (e := rhs) (ρ := [0]) rfl) (.step .lam (.step (.memo rfl) rest)))

theorem cycle_evaluates :
    Lazy.Evaluates (Lazy.initial (.letRec (.var 0) (.var 0))) 6
      ⟨.ret (.error .recursion), #[.evaluated (.error .recursion)], [], [0]⟩ := by
  exact .step .letRec (.step (.var (a := 0) rfl)
    (.step (.force (e := .var 0) (ρ := [0]) rfl)
      (.step (.var (a := 0) rfl) (.step (.cycle rfl) (.step (.memo rfl) .done)))))

theorem model_result {kind : Producer} {n : Nat} {e : Lazy.Term} (h : Model kind n e) :
    ∃ (count : Nat) (out : Lazy.Store) (r : Lazy.Result) (v : View),
      Lazy.Evaluates (Lazy.initial e) count ⟨.ret r, out, [], [0]⟩ ∧
      Reflect r v ∧ Observe (meaning kind) n v := by
  cases h with
  | blackHole => exact ⟨_, _, _, _, cycle_evaluates, .blackHole, .stop _⟩
  | function n =>
    obtain ⟨out, derivation⟩ := function_evaluates n
    exact ⟨_, out, _, _, derivation, .function, calls n⟩

theorem observed_view {v result : View} {n : Nat} (obs : Observe v n result) : result = v := by
  induction obs with
  | stop => rfl
  | head _ ih | call _ ih => exact ih

/-- Both machines observe the same view. The independently allocated
    argument thunks of the small-step machine never appear in its demand
    log. The interpreter retains exactly one additional recursive cell. -/
theorem refines (prim : Primitives) (depth : Nat) (p q : Pos) (argument : Addr)
    (outer : Env) (c : Code) (s : Machine) {n : Nat} {e : Lazy.Term}
    (model : Model c.kind n e)
    (space : s.heap.size < s.config.maxCells)
    (steps : s.stats.expressions + 3 + n ≤ s.config.maxSteps)
    (name : c.name ≠ "__curPos") (use : c.selected ≠ "__curPos")
    (distinct : c.name ≠ c.formal) (direct : s.redirects.isEmpty) :
    let input := (operations prim (depth+5)).eval outer (c.term p (.loc q (.var c.selected)))
    let final := after (meaning c.kind) n (c.settled outer s)
    ∃ (count : Nat) (out : Lazy.Store) (r : Lazy.Result),
      Lazy.Evaluates (Lazy.initial e) count ⟨.ret r, out, [], [0]⟩ ∧
      Reflect r (meaning c.kind) ∧
      (inspect (operations prim (depth+3)) q argument n input).run.run s =
        pure (c.view outer s.heap.size (meaning c.kind), final) ∧ Protects s final := by
  obtain ⟨count, out, r, v, derivation, reflect, observed⟩ := model_result model
  have eq := observed_view observed
  subst v
  refine ⟨count, out, r, derivation, reflect, ?_⟩
  apply finite prim depth p q argument outer c s observed space _ name use distinct direct
  cases h : c.kind <;> simp only [meaning, visits] <;> omega

end NixLean.Recursive
