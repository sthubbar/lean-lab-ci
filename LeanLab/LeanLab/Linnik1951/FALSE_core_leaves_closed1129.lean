/-
FALSE_core_leaves_closed1129. AI wrote this Lean code. Binary Goldbach is open.

Wiring unit of burst fable-20261129 S17, step corezero1129-p4. It joins two burst branches:
coremodel1129-p3 proves unit_core_lower_proved1129p3, the statement of the LEAF
unit_core_lower1129, the lower bound of order N over log squared N for the core integral at
the unit modulus and the residual 4; sweepA1129 derives the statement of the LEAF
unit_core_zero_lower1129, the same bound at the residual 0, from it, and refutes five leaf
bodies from the residual 0 bound. Here the hypothesis is discharged, so that the five bodies
are refuted with no open step. No GRH is used for the bodies. The five leaves themselves
carry the hypotheses GRH and MellinBound280, so each leaf as stated gives False from any
proofs of these two, which counts as FALSE under GRH; that last step is the application of
the theorems core_sum_mean_value_false_of_lower_sw1129 and its four siblings of sweepA1129
to unit_core_zero_lower_proved1129p4, not restated here because a term that mentions an
open leaf reports the open leaf among its axioms. P0093 pages 160 and 161, displays 6.1
to 6.3.
-/
import LeanLab.Linnik1951.PROOF_prime_fourier_core_model1129p3
import LeanLab.Linnik1951.AUDIT_unit_core_zero_lower1129
import LeanLab.Linnik1951.FALSE_local_arc_core_modulus1622

namespace LeanLab.Linnik1951

/-- Twin of the LEAF unit_core_zero_lower1129, fully proved: the core integral at the unit
modulus and the residual 0 is at least c N over log squared N. From the proved bound at the
residual 4, unit_core_lower_proved1129p3, by unit_core_zero_lower_of_four_sw1129. -/
theorem unit_core_zero_lower_proved1129p4 : type_of% @unit_core_zero_lower1129 :=
  unit_core_zero_lower_of_four_sw1129 unit_core_lower_proved1129p3

/-- FALSE, no open step: the conclusion body of local_arc_shoulder1622_core_sum_mean_value. -/
theorem not_core_sum_mean_value_body1129p4 :
    type_of% (not_core_sum_mean_value_body_of_lower_sw1129 0
      unit_core_zero_lower_proved1129p4) :=
  not_core_sum_mean_value_body_of_lower_sw1129 0 unit_core_zero_lower_proved1129p4

/-- FALSE, no open step: the conclusion body of localArc_core_small_residual_unit1622. -/
theorem not_core_small_residual_unit_body1129p4 :
    type_of% (not_core_small_residual_unit_body_of_lower_sw1129 0 (by norm_num)
      unit_core_zero_lower_proved1129p4) :=
  not_core_small_residual_unit_body_of_lower_sw1129 0 (by norm_num)
    unit_core_zero_lower_proved1129p4

/-- FALSE, no open step: the conclusion body of localArc_core_small_residual_modulus1622. -/
theorem not_core_small_residual_modulus_body1129p4 :
    type_of% (not_core_small_residual_modulus_body_of_lower_sw1129
      unit_core_zero_lower_proved1129p4) :=
  not_core_small_residual_modulus_body_of_lower_sw1129 unit_core_zero_lower_proved1129p4

/-- FALSE, no open step: the conclusion body of local_arc_core_modulus1622. -/
theorem not_core_modulus_body1129p4 :
    type_of% (not_core_modulus_body_of_lower_sw1129 unit_core_zero_lower_proved1129p4) :=
  not_core_modulus_body_of_lower_sw1129 unit_core_zero_lower_proved1129p4

/-- FALSE, no open step: the conclusion body of local_arc_core_F663_forall. -/
theorem not_core_F663_forall_body1129p4 :
    type_of% (not_core_F663_forall_body_of_lower_sw1129 unit_core_zero_lower_proved1129p4) :=
  not_core_F663_forall_body_of_lower_sw1129 unit_core_zero_lower_proved1129p4

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.unit_core_zero_lower_proved1129p4
#print axioms LeanLab.Linnik1951.not_core_sum_mean_value_body1129p4
#print axioms LeanLab.Linnik1951.not_core_small_residual_unit_body1129p4
#print axioms LeanLab.Linnik1951.not_core_small_residual_modulus_body1129p4
#print axioms LeanLab.Linnik1951.not_core_modulus_body1129p4
#print axioms LeanLab.Linnik1951.not_core_F663_forall_body1129p4
