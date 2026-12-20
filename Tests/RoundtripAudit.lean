import NixLean.Proofs.Roundtrip

#print axioms NixLean.Lexer.lex_repr
#print axioms NixLean.parse_repr
#print axioms NixLean.parse_repr_overflow
#print axioms NixLean.parse_product
#print axioms NixLean.Roundtrip.parse_pretty
#print axioms NixLean.Roundtrip.parse_pretty_symbols
#print axioms NixLean.Roundtrip.execute_pretty
#print axioms NixLean.Roundtrip.run_pretty

namespace NixLean.Roundtrip

-- Concrete text checks exercise both outcomes, including the operator column.
example (opts : Core.Optimizations) :
    (do
      let tree ← parse "6*7" "input.nix"
      let t ← Pipeline.lower tree
      Pipeline.execute (Pipeline.compileWith t opts)) = .ok "42" := by
  let e := Form.product ⟨6, by decide⟩ ⟨7, by decide⟩
  have h := execute_pretty e "input.nix" opts
  rw [show pretty e = "6*7" by rfl', show expected "input.nix" e = .ok "42" by rfl'] at h
  exact h

example (opts : Core.Optimizations) :
    (do
      let tree ← parse "9223372036854775807*2" "input.nix"
      let t ← Pipeline.lower tree
      Pipeline.execute (Pipeline.compileWith t opts)) =
        .error ⟨"overflow", "integer overflow", ⟨"input.nix",1,20⟩⟩ := by
  let e := Form.product ⟨9223372036854775807, by decide⟩ ⟨2, by decide⟩
  have h := execute_pretty e "input.nix" opts
  rw [show pretty e = "9223372036854775807*2" by rfl',
    show expected "input.nix" e =
      .error ⟨"overflow", "integer overflow", ⟨"input.nix",1,20⟩⟩ by rfl'] at h
  exact h

end NixLean.Roundtrip
