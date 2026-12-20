import NixLean.Semantics.Lazy

namespace NixLean.Lazy

open Heap

/-- Single executable step of the research machine. The CLI interpreter
    supports more syntax and uses the same heap operations with named frames. -/
def tick : State → Option State
  | ⟨.eval e env, h, k, t⟩ =>
    match e with
    | .atom n => some ⟨.ret (.ok (.atom n)), h, k, t⟩
    | .var i =>
      match env[i]? with
      | none => some ⟨.ret (.error .unbound), h, k, t⟩
      | some a => some ⟨.demand a, h, k, t⟩
    | .lam body => some ⟨.ret (.ok (.closure body env)), h, k, t⟩
    | .app f x => some ⟨.eval f env, h, .arg x env :: k, t⟩
    | .letRec rhs body =>
      let extended := h.size :: env
      some ⟨.eval body extended, h.push (.suspended (rhs, extended)), k, t⟩
    | .seq x y => some ⟨.eval x env, h, .thenDo y env :: k, t⟩
    | .raise => some ⟨.ret (.error .thrown), h, k, t⟩
    | .recover x y => some ⟨.eval x env, h, .handler y env :: k, t⟩
  | ⟨.demand a, h, k, t⟩ =>
    match h[a]?.map inspect with
    | none | some .invalid => some ⟨.ret (.error .invalid), h, k, t⟩
    | some .reentry => some ⟨.ret (.error .recursion), h, k, t⟩
    | some (.cached r) => some ⟨.ret r, h, k, t⟩
    | some (.run (e, env)) =>
      some ⟨.eval e env, write h a .evaluating, .update a :: k, a :: t⟩
  | ⟨.ret _, _, [], _⟩ => none
  | ⟨.ret r, h, top :: k, t⟩ =>
    match top with
    | .update a =>
      match h[a]? with
      | some .evaluating => some ⟨.ret r, write h a (.evaluated r), k, t⟩
      | _ => some ⟨.ret (.error .invalid), h, k, t⟩
    | .arg x caller =>
      match r with
      | .ok (.closure body captured) =>
        some ⟨.eval body (h.size :: captured), h.push (.suspended (x, caller)), k, t⟩
      | .ok (.atom _) => some ⟨.ret (.error .badCall), h, k, t⟩
      | .error err => some ⟨.ret (.error err), h, k, t⟩
    | .thenDo e env =>
      match r with
      | .ok _ => some ⟨.eval e env, h, k, t⟩
      | .error err => some ⟨.ret (.error err), h, k, t⟩
    | .handler e env =>
      match r with
      | .error .thrown => some ⟨.eval e env, h, k, t⟩
      | _ => some ⟨.ret r, h, k, t⟩

/-- `none` denotes exhausted transition budget, never a language exception. -/
def run : Nat → State → Option State
  | 0, s => if (tick s).isNone then some s else none
  | n+1, s => match tick s with
    | none => some s
    | some next => run n next

end NixLean.Lazy
