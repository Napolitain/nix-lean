import NixLean.VM.Bytecode

namespace NixLean.VM

/-- Count every instruction once, including all of the code in both branches
    and all delayed producers. A separate depth limit bounds nested blocks.
    Use an explicit work list so rejected flat programs do not fill the stack. -/
def withinLimits (maxDepth : Nat) : Nat → List (Code × Nat) → Bool
  | 0, todo => todo.isEmpty
  | _ + 1, [] => true
  | fuel + 1, (code, depth) :: todo =>
    if depth > maxDepth then false else
    match code with
    | .halt | .fail _ => withinLimits maxDepth fuel todo
    | .push _ k | .load _ k | .unary _ _ k | .binary _ _ k =>
      withinLimits maxDepth fuel ((k, depth) :: todo)
    | .branch _ a b k | .bind a b k =>
      withinLimits maxDepth fuel ((a, depth+1) :: (b, depth+1) :: (k, depth) :: todo)

def check (code : Code) (maxInstructions : Nat := 2000000) (maxDepth : Nat := 1024) :
    Except Diagnostic Unit :=
  if withinLimits maxDepth maxInstructions [(code, 0)] then .ok ()
  else .error ⟨"resource", s!"VM program exceeds {maxInstructions} instructions or {maxDepth} nested blocks", {}⟩

end NixLean.VM
