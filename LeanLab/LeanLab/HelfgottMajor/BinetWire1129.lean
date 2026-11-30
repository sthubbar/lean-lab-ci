import LeanLab.HelfgottMajor.BinetKernel735
import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_main_term_envelope

/-!
Wiring checks for the Binet digamma leaves, burst fable-20261129, step binetwire.

Each open step of the two SPLIT files on the gamma factor step of Helfgott, P0014 arXiv page 34
display 4.10, is compared here by definitional equality of statements with the proved theorem
of `BinetKernel735.lean` that settles it. Twins carry exactly the statement of the open step.
Nothing here is new mathematics. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetWire1129

open Complex

/-! Pair 1: the kernel bound, DLMF 5.9.13 kernel, P0014 page 34. -/
example : type_of% @BinetKernel735.binet_kernel_abs_le =
    type_of% @Decomp457b.binet_kernel_abs_le := rfl

/-- Twin of the open step `Decomp457b.binet_kernel_abs_le`, P0014 page 34 display 4.10 with
DLMF 5.9.13: `|1/(e^x - 1) - 1/x + 1/2 - x/12| ≤ x^3/720` for `x > 0`. -/
theorem binet_kernel_abs_le_twin (x : ℝ) (hx : 0 < x) :
    |1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 :=
  BinetKernel735.binet_kernel_abs_le x hx

example : type_of% @binet_kernel_abs_le_twin =
    type_of% @Decomp457b.binet_kernel_abs_le := rfl

/-! Pair 2: Stirling with two correction terms on the line of real part five halves. -/
example : type_of% @BinetKernel735.tail_neg_digamma_stirling_five_half =
    type_of% @Decomp457b.tail_neg_digamma_stirling_five_half := rfl

/-- Twin of the open step `Decomp457b.tail_neg_digamma_stirling_five_half`, P0014 page 34
display 4.10: the Binet remainder after two correction terms is at most `2/9375`. -/
theorem tail_neg_digamma_stirling_five_half_twin (t : ℝ) :
    ‖Complex.digamma ((5 / 2 : ℂ) + t * I) -
        (Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2))‖ ≤ 2 / 9375 :=
  BinetKernel735.tail_neg_digamma_stirling_five_half t

example : type_of% @tail_neg_digamma_stirling_five_half_twin =
    type_of% @Decomp457b.tail_neg_digamma_stirling_five_half := rfl

/-! The assembly `tail_neg_digamma_stirling_five_half_of_leaves` of the first SPLIT file has
the same statement as well. -/
example : type_of% @BinetKernel735.tail_neg_digamma_stirling_five_half =
    type_of% @Decomp457b.tail_neg_digamma_stirling_five_half_of_leaves := rfl

/-! Pair 3: the parent digamma envelope on the line of real part minus one half. -/
example : type_of% @BinetKernel735.principal_log_weight_tail_neg_digamma_envelope =
    type_of% @Decomp457b.principal_log_weight_tail_neg_digamma_envelope_of_leaves := rfl

/-! Pair 4: the two range steps of `SPLIT_tail_neg_digamma_main_term_envelope.lean` are
special cases of the proved `Decomp457b.tail_neg_digamma_main_term_envelope`. -/

/-- Twin of the open step `Decomp457b.tail_neg_digamma_main_term_envelope_low`, the envelope of
P0014 page 34 display 4.10 on `2 ≤ |t| ≤ 3`. -/
theorem tail_neg_digamma_main_term_envelope_low_twin (t : ℝ) (h2 : 2 ≤ |t|) (h3 : |t| ≤ 3) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 :=
  Decomp457b.tail_neg_digamma_main_term_envelope t h2

example : type_of% @tail_neg_digamma_main_term_envelope_low_twin =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_low := rfl

/-- Twin of the open step `Decomp457b.tail_neg_digamma_main_term_envelope_high`, the envelope
of P0014 page 34 display 4.10 on `3 ≤ |t|`. -/
theorem tail_neg_digamma_main_term_envelope_high_twin (t : ℝ) (h3 : 3 ≤ |t|) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 :=
  Decomp457b.tail_neg_digamma_main_term_envelope t (by linarith)

example : type_of% @tail_neg_digamma_main_term_envelope_high_twin =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_high := rfl

example : type_of% @Decomp457b.tail_neg_digamma_main_term_envelope =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_of_leaves := rfl

end LeanLab.HelfgottMajor.BinetWire1129

open LeanLab.HelfgottMajor in
#print axioms BinetWire1129.binet_kernel_abs_le_twin
open LeanLab.HelfgottMajor in
#print axioms BinetWire1129.tail_neg_digamma_stirling_five_half_twin
open LeanLab.HelfgottMajor in
#print axioms BinetWire1129.tail_neg_digamma_main_term_envelope_low_twin
open LeanLab.HelfgottMajor in
#print axioms BinetWire1129.tail_neg_digamma_main_term_envelope_high_twin
open LeanLab.HelfgottMajor in
#print axioms BinetKernel735.binet_kernel_abs_le
open LeanLab.HelfgottMajor in
#print axioms BinetKernel735.tail_neg_digamma_stirling_five_half
open LeanLab.HelfgottMajor in
#print axioms BinetKernel735.principal_log_weight_tail_neg_digamma_envelope
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.tail_neg_digamma_main_term_envelope
open LeanLab.HelfgottMajor in
#print axioms Decomp457b.binet_digamma_second_correction
