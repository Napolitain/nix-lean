import NixLean.Proofs.JsonOutput

namespace NixLean.Json

#print axioms scan_exact
#print axioms quote_correct
#print axioms str_correct

namespace Examples

theorem empty : scan "" = false ∧ quote "" = "\"\"" := by
  constructor <;> rfl'

/-- Includes slash, ASCII DEL and code points of all four UTF-8 widths. -/
theorem unicode :
    scan " /'$\x7fλ雪🐧" = false ∧
    quote " /'$\x7fλ雪🐧" = "\" /'$\x7fλ雪🐧\"" := by
  constructor <;> rfl'

/-- The scan must check the final byte, even after multibyte text. -/
theorem last_byte :
    scan "λ雪🐧\"" = true ∧ quote "λ雪🐧\"" = "\"λ雪🐧\\\"\"" := by
  simp only [quote, String.forIn_eq_forIn_toList]
  constructor <;> rfl'

theorem punctuation :
    quote "\\/\"λ\\n" = "\"\\\\/\\\"λ\\\\n\"" := by
  simp only [quote, String.forIn_eq_forIn_toList]
  rfl'

/-- Check each control code against a literal expected spelling. -/
theorem controls :
    quote (String.ofList ((List.range 32).map Char.ofNat)) =
      "\"\\u0000\\u0001\\u0002\\u0003\\u0004\\u0005\\u0006\\u0007" ++
      "\\b\\t\\n\\u000b\\f\\r\\u000e\\u000f" ++
      "\\u0010\\u0011\\u0012\\u0013\\u0014\\u0015\\u0016\\u0017" ++
      "\\u0018\\u0019\\u001a\\u001b\\u001c\\u001d\\u001e\\u001f\"" := by
  simp only [quote, String.forIn_eq_forIn_toList]
  decide +kernel

#print axioms empty
#print axioms unicode
#print axioms last_byte
#print axioms punctuation
#print axioms controls

end Examples
end NixLean.Json
