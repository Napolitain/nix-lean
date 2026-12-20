import NixLean.Proofs.BytecodeSafety

namespace NixLean.VM.Safety
open NixLean.Core

#print axioms single_finish
#print axioms Derives.agrees
#print axioms run_safe
#print axioms execute_safe
#print axioms singleton_on_success
#print axioms Derives.no_fault
#print axioms shape_safe
#print axioms emit_shape
#print axioms compile_shape
#print axioms compile_safe
#print axioms slots_image
#print axioms emit_any_slots
#print axioms emitted_safe
#print axioms bytecode_safe

namespace Examples

private def unitBlock : Code := .push .null .halt

/-- Equal diagnostic payloads do not imply equal execution safety. -/
theorem diagnostic_collision :
    let bad := Code.unary {} .neg .halt
    let raised := Code.fail (malformed "unary underflow")
    execute bad = execute raised ∧
    shape bad 0 0 1 = false ∧ Fault bad #[] [] ∧
    shape raised 0 0 1 = true ∧ ¬ Fault raised #[] [] := by
  exact ⟨rfl, rfl, trivial, rfl, id⟩

theorem bad_heights :
    shape .halt 0 0 1 = false ∧
    shape (.push .null unitBlock) 0 0 1 = false ∧
    shape (.push .null (.binary {} .eq .halt)) 0 0 1 = false ∧
    shape (.branch {} unitBlock unitBlock .halt) 0 0 1 = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A producer cannot read the slot that will contain its own outcome,
    even if the body never demands the producer. -/
theorem producer_scope :
    let c := Code.bind (.load 0 .halt) unitBlock .halt
    shape c 0 0 1 = false ∧ Fault c #[] [] ∧ execute c = .ok .null := by
  exact ⟨rfl, .inl trivial, rfl⟩

/-- A producer must return one value when it succeeds. -/
theorem producer_arity :
    let c := Code.bind .halt (.load 0 .halt) .halt
    shape c 0 0 1 = false ∧ Fault c #[] [] ∧
      execute c = .error (malformed "expected a single result") := by
  exact ⟨rfl, .inr (.inl ⟨[], rfl, by decide⟩), rfl⟩

/-- The slot available in the body is inaccessible in the continuation. -/
theorem scope_exit :
    let c := Code.bind unitBlock (.load 0 .halt) (.load 0 (.binary {} .eq .halt))
    shape c 0 0 1 = false ∧ Fault c #[] [] ∧
      execute c = .error (malformed "missing lexical slot") := by
  exact ⟨rfl, .inr (.inr (.inr ⟨[.null], rfl, trivial⟩)), rfl⟩

theorem unchosen_bad_arm :
    let c := Code.push (.bool true) (.branch {} unitBlock .halt .halt)
    shape c 0 0 1 = false ∧ execute c = .ok .null := by
  exact ⟨rfl, rfl⟩

theorem dynamic_type_error (p : Pos) :
    let c := Code.push .null (.branch p unitBlock unitBlock .halt)
    shape c 0 0 1 = true ∧ ¬ Fault c #[] [] ∧
      execute c = .error (Core.typeError p "expected a Boolean condition") := by
  exact ⟨rfl, id, rfl⟩

private def nested : Term :=
  .let1 "x" (.literal (.int 20))
    (.let1 "x" (.binary {} .add (.var {} "x") (.literal (.int 22)))
      (.branch {} (.binary {} .lt (.literal (.int 0)) (.var {} "x"))
        (.var {} "x") (.var {} "unbound")))

theorem nested_safe (opts : Optimizations) :
    let c := Compiler.compile nested opts
    shape c 0 0 1 = true ∧ ¬ Fault c #[] [] ∧ run c #[] [] = .ok [.int 42] := by
  obtain ⟨safe, result⟩ := bytecode_safe nested opts
  exact ⟨compile_shape nested opts, safe, result⟩

#print axioms diagnostic_collision
#print axioms bad_heights
#print axioms producer_scope
#print axioms producer_arity
#print axioms scope_exit
#print axioms unchosen_bad_arm
#print axioms dynamic_type_error
#print axioms nested_safe

end Examples

end NixLean.VM.Safety
