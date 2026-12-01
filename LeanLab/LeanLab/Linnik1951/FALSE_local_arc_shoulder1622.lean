/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
FALSE under GRH and MellinBound280: the LEAF local_arc_shoulder1622 of
SPLIT_arc_local_expansion1622, P0093 page 161 equations 6.1 to 6.3, the shoulder of the
wide arc. Under GRH and MellinBound280 the proved wide arc expansion
arc_local_expansion1622 puts the wide arc integral within the error of a main term of size
at most three at the unit modulus and the residual four, so the shoulder body would make
the core integral o of N over log squared N, against the proved lower bound
unit_core_lower_proved1129p3. So the leaf as stated implies the negation of GRH together
with MellinBound280. The refutation chain is not_local_arc_shoulder1622_body_of_lower1129
of AUDIT_local_arc_core_unit1129.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.PROOF_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

/-- FALSE under GRH and MellinBound280. The negation of the conclusion body of the leaf
local_arc_shoulder1622, verbatim as in not_local_arc_shoulder1622_body_of_lower1129, with
the lower bound proved. -/
theorem not_local_arc_shoulder1622_body1129p3
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    type_of% (not_local_arc_shoulder1622_body_of_lower1129
      unit_core_lower_proved1129p3 hG hM) :=
  not_local_arc_shoulder1622_body_of_lower1129 unit_core_lower_proved1129p3 hG hM

/-- FALSE under its own hypotheses. The leaf local_arc_shoulder1622 as stated, read by
type_of%, fails whenever GRH and MellinBound280 hold. -/
theorem local_arc_shoulder1622_false1129p3
    (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280) :
    ¬ (type_of% @local_arc_shoulder1622) :=
  local_arc_shoulder1622_false_of_lower1129 unit_core_lower_proved1129p3 hG hM

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_local_arc_shoulder1622_body1129p3
#print axioms LeanLab.Linnik1951.local_arc_shoulder1622_false1129p3
