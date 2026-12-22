import NixLean.Runtime.Types

namespace NixLean.Runtime

/-- Winners seen by listToAttrs, in source order. The first missing
    winning value fixes the outcome, but name evaluation must continue. -/
structure NamedFields where
  fields : Attrs := {}
  positions : Positions := {}
  missing : Bool := false

/-- Called once after each successful name demand. Values remain addresses.
    A later duplicate cannot supply a missing value or a missing position. -/
@[inline] def NamedFields.step (out : NamedFields) (name : String) (entry : Attrs)
    (positions : Positions) : NamedFields :=
  if !out.missing && !out.fields.contains name then
    match entry.get? "value" with
    | none => {out with missing := true}
    | some a =>
      let sites := match positions.get? "value" with
        | some site => out.positions.insert name site
        | none => out.positions
      {fields := out.fields.insert name a, positions := sites}
  else out

end NixLean.Runtime
