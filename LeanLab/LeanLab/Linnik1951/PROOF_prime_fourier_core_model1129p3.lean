/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Full proof of the LEAF prime_fourier_core_model1129p2 of SPLIT_unit_core_lower1129 and,
through the proved assembly there, of the LEAF unit_core_lower1129 of
AUDIT_local_arc_core_unit1129. P0093 page 160 display 5.5 and page 161 equations 6.1 to
6.3 on the core, with the prime number theorem in place of GRH. No GRH is used.
The two steps are proved in PROOF_prime_fourier_abel1129p3 and PROOF_damped_pnt_sum1129p3,
the assembly in SPLIT_prime_fourier_core_model1129p3.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.PROOF_prime_fourier_abel1129p3
import LeanLab.Linnik1951.PROOF_damped_pnt_sum1129p3
import LeanLab.Linnik1951.AUDIT_local_arc_core_unit1129

namespace LeanLab.Linnik1951

/-- PROVED twin of the leaf prime_fourier_core_model1129p2, exact statement read by
type_of%: uniformly for z of modulus at most one over N the damped prime series is N over
log N times 1 over 1 plus 2 pi i N z up to o of N over log N. -/
theorem prime_fourier_core_model_proved1129p3 : type_of% @prime_fourier_core_model1129p2 :=
  prime_fourier_core_model_of_parts1129p3 prime_fourier_abel_twin1129p3
    damped_pnt_sum_twin1129p3

/-- PROVED twin of the leaf unit_core_lower1129, exact statement read by type_of%: for some
c > 0 and all large N the core integral at the residual four has modulus at least
c N over log squared N. -/
theorem unit_core_lower_proved1129p3 : type_of% @unit_core_lower1129 :=
  unit_core_lower_of_model1129p2 prime_fourier_core_model_proved1129p3

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.prime_fourier_core_model_proved1129p3
#print axioms LeanLab.Linnik1951.unit_core_lower_proved1129p3
