import NixLean.Semantics.Scalar

namespace NixLean.Core

abbrev Defn := String × Term

/-- A simultaneous let is specified by its equations in the final environment.
    All other names must mean exactly what they meant in the enclosing scope.
    This definition alone neither asserts existence nor picks a fixed point. -/
structure Solution (outer : Env) (defs : List Defn) (ρ : Env) : Prop where
  bound : ∀ p d, d ∈ defs → lookup p d.1 ρ = eval d.2 ρ
  inherited : ∀ p x, (∀ r, (x,r) ∉ defs) → lookup p x ρ = lookup p x outer

end NixLean.Core
