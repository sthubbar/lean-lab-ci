/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
FALSE: the LEAF local_arc_core_unit_integral1622 of SPLIT_local_arc_core_unit1622, P0093
page 161 equations 6.1 to 6.3 read on the core at the unit modulus. Its conclusion body is
refuted with no hypothesis left: the core integral at the residual four has modulus at
least c N over log squared N by the proved unit_core_lower_proved1129p3, against the
claimed bound of order N to the 13 over 14 up to logarithms. No GRH is used for the body.
The leaf itself has the hypotheses GRH and MellinBound280, so the leaf as stated is false
whenever both hold: it implies the negation of GRH together with MellinBound280.
The refutation chain is not_local_arc_core_unit_integral1622_body_of_lower1129 of
AUDIT_local_arc_core_unit1129.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.PROOF_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

/-- FALSE, no hypothesis. The negation of the conclusion body of the leaf
local_arc_core_unit_integral1622, verbatim as in
not_local_arc_core_unit_integral1622_body_of_lower1129, with the lower bound proved. -/
theorem not_local_arc_core_unit_integral1622_body1129p3 :
    type_of% (not_local_arc_core_unit_integral1622_body_of_lower1129
      unit_core_lower_proved1129p3) :=
  not_local_arc_core_unit_integral1622_body_of_lower1129 unit_core_lower_proved1129p3

/-- FALSE under its own hypotheses. The leaf local_arc_core_unit_integral1622 as stated,
read by type_of%, fails whenever GRH and MellinBound280 hold. -/
theorem local_arc_core_unit_integral1622_false1129p3
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ (type_of% @local_arc_core_unit_integral1622) :=
  local_arc_core_unit_integral1622_false_of_lower1129 unit_core_lower_proved1129p3 hG hM

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_local_arc_core_unit_integral1622_body1129p3
#print axioms LeanLab.Linnik1951.local_arc_core_unit_integral1622_false1129p3
