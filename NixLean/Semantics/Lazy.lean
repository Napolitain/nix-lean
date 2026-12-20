import NixLean.Runtime.Heap

/-!
A small call-by-need calculus for reasoning about recursive functions and
the single-assignment heap. Indices count outwards from the nearest binder.
The right-hand side and body of letRec both see the new slot. The machine
records only first demands, so sharing can be observed without pointer casts.
-/
namespace NixLean.Lazy

open Heap

inductive Term where
  | atom (n : Int64)
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  | letRec (rhs body : Term)
  | seq (first second : Term)
  | raise
  | recover (body handler : Term)
  deriving Repr, Inhabited

abbrev Env := List Addr

inductive Value where
  | atom (n : Int64)
  | closure (body : Term) (env : Env)
  deriving Repr, Inhabited

inductive Error where
  | thrown | badCall | recursion | unbound | invalid
  deriving Repr, Inhabited

abbrev Result := Except Error Value
abbrev Task := Term × Env
abbrev Store := Array (Cell Task Value Error)

inductive Control where
  | eval (term : Term) (env : Env)
  | demand (a : Addr)
  | ret (result : Result)

inductive Frame where
  | update (a : Addr)
  | arg (term : Term) (env : Env)
  | thenDo (term : Term) (env : Env)
  | handler (term : Term) (env : Env)

structure State where
  focus : Control
  heap : Store
  stack : List Frame
  starts : List Addr

def initial (e : Term) : State := ⟨.eval e [], #[], [], []⟩

/-- Mathematical small-step semantics. No fuel or transition function occurs
    here. A completed outcome includes the heap and first-demand history. -/
inductive Step : State → State → Prop where
  | atom : Step ⟨.eval (.atom n) ρ, h, k, t⟩ ⟨.ret (.ok (.atom n)), h, k, t⟩
  | lam : Step ⟨.eval (.lam body) ρ, h, k, t⟩ ⟨.ret (.ok (.closure body ρ)), h, k, t⟩
  | raise : Step ⟨.eval .raise ρ, h, k, t⟩ ⟨.ret (.error .thrown), h, k, t⟩
  | var (found : ρ[i]? = some a) :
      Step ⟨.eval (.var i) ρ, h, k, t⟩ ⟨.demand a, h, k, t⟩
  | unbound (missing : ρ[i]? = none) :
      Step ⟨.eval (.var i) ρ, h, k, t⟩ ⟨.ret (.error .unbound), h, k, t⟩
  | app : Step ⟨.eval (.app f x) ρ, h, k, t⟩ ⟨.eval f ρ, h, .arg x ρ :: k, t⟩
  | letRec : Step ⟨.eval (.letRec rhs body) ρ, h, k, t⟩
      ⟨.eval body (h.size :: ρ), h.push (.suspended (rhs, h.size :: ρ)), k, t⟩
  | seq : Step ⟨.eval (.seq x y) ρ, h, k, t⟩ ⟨.eval x ρ, h, .thenDo y ρ :: k, t⟩
  | recover : Step ⟨.eval (.recover x y) ρ, h, k, t⟩
      ⟨.eval x ρ, h, .handler y ρ :: k, t⟩
  | force (suspended : h[a]? = some (.suspended (e, ρ))) :
      Step ⟨.demand a, h, k, t⟩ ⟨.eval e ρ, write h a .evaluating, .update a :: k, a :: t⟩
  | hit (cached : h[a]? = some (.evaluated result)) :
      Step ⟨.demand a, h, k, t⟩ ⟨.ret result, h, k, t⟩
  | cycle (running : h[a]? = some .evaluating) :
      Step ⟨.demand a, h, k, t⟩ ⟨.ret (.error .recursion), h, k, t⟩
  | absent (missing : h[a]? = none) :
      Step ⟨.demand a, h, k, t⟩ ⟨.ret (.error .invalid), h, k, t⟩
  | reserved (pending : h[a]? = some .reserved) :
      Step ⟨.demand a, h, k, t⟩ ⟨.ret (.error .invalid), h, k, t⟩
  | memo (running : h[a]? = some .evaluating) :
      Step ⟨.ret r, h, .update a :: k, t⟩ ⟨.ret r, write h a (.evaluated r), k, t⟩
  | invalidUpdate (bad : h[a]? ≠ some .evaluating) :
      Step ⟨.ret r, h, .update a :: k, t⟩ ⟨.ret (.error .invalid), h, k, t⟩
  | enter : Step ⟨.ret (.ok (.closure body captured)), h, .arg x caller :: k, t⟩
      ⟨.eval body (h.size :: captured), h.push (.suspended (x, caller)), k, t⟩
  | badCall : Step ⟨.ret (.ok (.atom n)), h, .arg x caller :: k, t⟩
      ⟨.ret (.error .badCall), h, k, t⟩
  | appError : Step ⟨.ret (.error err), h, .arg x caller :: k, t⟩ ⟨.ret (.error err), h, k, t⟩
  | next : Step ⟨.ret (.ok v), h, .thenDo y ρ :: k, t⟩ ⟨.eval y ρ, h, k, t⟩
  | seqError : Step ⟨.ret (.error err), h, .thenDo y ρ :: k, t⟩ ⟨.ret (.error err), h, k, t⟩
  | handle : Step ⟨.ret (.error .thrown), h, .handler y ρ :: k, t⟩ ⟨.eval y ρ, h, k, t⟩
  | pass (uncaught : r ≠ .error .thrown) :
      Step ⟨.ret r, h, .handler y ρ :: k, t⟩ ⟨.ret r, h, k, t⟩

/-- A finite execution can end at any control point, including a demand
    in the middle of evaluating a recursive binding. -/
inductive Steps : State → State → Prop
  | refl (s) : Steps s s
  | next (past : Steps s m) (step : Step m u) : Steps s u

inductive Evaluates : State → Nat → State → Prop
  | done : Evaluates ⟨.ret r, h, [], t⟩ 0 ⟨.ret r, h, [], t⟩
  | step (first : Step s s') (rest : Evaluates s' n final) : Evaluates s (n+1) final

def Diverges (s : State) : Prop := ∀ n final, ¬Evaluates s n final

end NixLean.Lazy
