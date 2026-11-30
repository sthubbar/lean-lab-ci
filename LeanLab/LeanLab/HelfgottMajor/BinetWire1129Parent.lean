import LeanLab.HelfgottMajor.BinetKernel735
import LeanLab.HelfgottMajor.SPLIT_principal_log_weight_sq_tail_neg

/-!
Wiring checks one level up, burst fable-20261129, step binetwire.

The parent `Decomp457b.principal_log_weight_tail_neg_digamma_envelope` of
`SPLIT_principal_log_weight_sq_tail_neg.lean`, the gamma factor step of Helfgott, P0014 arXiv
page 34 display 4.10, has the statement of the proved theorem of `BinetKernel735.lean`.
The axiom printouts below record what the consumers depend on before the rewiring.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetWire1129

example : type_of% @BinetKernel735.principal_log_weight_tail_neg_digamma_envelope =
    type_of% @Decomp457b.principal_log_weight_tail_neg_digamma_envelope := rfl

/-- Twin of `Decomp457b.principal_log_weight_tail_neg_digamma_envelope`, P0014 page 34 display
4.10: `‖ψ(-1/2 + it)‖ ≤ log |t| + 3/2` for `2 ≤ |t|`. -/
theorem principal_log_weight_tail_neg_digamma_envelope_twin (t : ℝ) (ht : 2 ≤ |t|) :
    ‖Complex.digamma ((-1 / 2 : ℂ) + t * Complex.I)‖ ≤ Real.log |t| + 3 / 2 :=
  BinetKernel735.principal_log_weight_tail_neg_digamma_envelope t ht

example : type_of% @principal_log_weight_tail_neg_digamma_envelope_twin =
    type_of% @Decomp457b.principal_log_weight_tail_neg_digamma_envelope := rfl

/-! The assembly `Decomp457b.principal_log_weight_sq_tail_neg_split` has the statement of
`Decomp457b.principal_log_weight_sq_tail_neg` of `SPLIT_principal_log_weight_sq_long.lean`,
which is already free of admissions by another route, see the printouts below. No twin of the
assembly is given, since its proof uses private lemmas of its own file. -/
example : type_of% @Decomp457b.principal_log_weight_sq_tail_neg =
    type_of% @Decomp457b.principal_log_weight_sq_tail_neg_split := rfl

end LeanLab.HelfgottMajor.BinetWire1129

open LeanLab.HelfgottMajor in
#print axioms BinetWire1129.principal_log_weight_tail_neg_digamma_envelope_twin
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_tail_neg_digamma_envelope
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_tail_neg_zeta_three_halves
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_tail_neg_majorant_integral
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_sq_tail_neg_split
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_sq_tail_neg
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.principal_log_weight_sq_long_split
