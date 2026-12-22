import Std

/-! The names that one binder introduces. Every `let`, recursive set and
    pattern needs them, mostly to answer no question or a single one. -/
namespace NixLean.Runtime

/-- Building a hash set costs more than a few searches in a short list. -/
inductive Bound where
  | short (names : List String)
  | long (names : Std.HashSet String)

namespace Bound

def of (names : List String) : Bound :=
  if names.length ≤ 16 then .short names else .long (.ofList names)

def contains : Bound → String → Bool
  | .short names, name => names.contains name
  | .long names, name => names.contains name

theorem contains_of (names : List String) (name : String) :
    (of names).contains name = names.contains name := by
  rw [of]
  split
  · rfl
  · simp [contains]

end Bound
end NixLean.Runtime
