import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_main_term_envelope
import LeanLab.HelfgottMajor.SPLIT_principal_log_weight_tail_neg_digamma_envelope

/-!
Burst fable-20261129, session S3, step digamma. Wiring of the two range LEAFs of
`SPLIT_tail_neg_digamma_main_term_envelope.lean`, the envelope of P0014, Helfgott, Major arcs
for Goldbach's problem, arXiv 1305.2897, page 34 display 4.10.

Their parent `Decomp457b.tail_neg_digamma_main_term_envelope` is already proved on the whole
range `2 ≤ |t|` in `SPLIT_principal_log_weight_tail_neg_digamma_envelope.lean`, through
`DigEnv.Z_norm_le`, so each range LEAF is that theorem on a sub range. The high range also
has an independent proof in `TailNegDigammaEnvelope1129.lean`. No new definition, no open
step. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.TailNegDigammaEnvelopeLow1129
open Complex

/-- Twin of the LEAF `Decomp457b.tail_neg_digamma_main_term_envelope_low`: the envelope of
P0014 page 34 display 4.10 on the compact range `2 ≤ |t| ≤ 3`, read off from the proved
full range theorem `Decomp457b.tail_neg_digamma_main_term_envelope`. -/
theorem tail_neg_digamma_main_term_envelope_low (t : ℝ) (h2 : 2 ≤ |t|) (_h3 : |t| ≤ 3) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 :=
  Decomp457b.tail_neg_digamma_main_term_envelope t h2

example : type_of% @tail_neg_digamma_main_term_envelope_low =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_low := rfl

/-- Second route to the LEAF `Decomp457b.tail_neg_digamma_main_term_envelope_high`, P0014
page 34 display 4.10 on `3 ≤ |t|`, read off from the proved full range theorem. -/
theorem tail_neg_digamma_main_term_envelope_high_of_full (t : ℝ) (h3 : 3 ≤ |t|) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 :=
  Decomp457b.tail_neg_digamma_main_term_envelope t (by linarith)

example : type_of% @tail_neg_digamma_main_term_envelope_high_of_full =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_high := rfl

end LeanLab.HelfgottMajor.TailNegDigammaEnvelopeLow1129

#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelopeLow1129.tail_neg_digamma_main_term_envelope_low
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelopeLow1129.tail_neg_digamma_main_term_envelope_high_of_full
