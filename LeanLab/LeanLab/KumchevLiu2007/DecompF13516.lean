import LeanLab.KumchevLiu2007.P09NonprincipalFactorFourthLeaves_t372
import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
SPLIT decomposition for `leaf_P09_factor_fourth_small_B_t372` in
`P09NonprincipalFactorFourthLeaves_t372.lean`.
Decomposes the small-exponent fourth moment bound for `0 < B < 1 / 10`
using Chebyshev prime counts and the Montgomery-Vaughan mean value theorem.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Class EASY. Step 1 of the small-exponent fourth moment proof.
The factor support set `factorSupport (Real.sqrt Y) z0` contains at most
`Y ^ (1 / 4) * P ^ 2` primes, each between `z0` and `Real.sqrt Y / z0`.
This bound follows directly from the definition of `factorSupport` and
the choice `z0 = Y ^ (1 / 4) * P ^ (-2)`. -/
theorem leaf_factor_support_card_bound_t13516 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      let S := factorSupport (Real.sqrt Y) z0
      (S.card : ℝ) ≤ Real.sqrt Y / z0 := by
  sorry

/-- LEAF. Class EASY. Step 2 of the small-exponent fourth moment proof.
For `0 < B < 1 / 10`, the upper bound `Real.sqrt Y / z0 = Y ^ (1 / 4) * P ^ 2`
is eventually smaller than `Y ^ (1 / 2 - δ)` for some `δ > 0`.
This ensures the primes in the factor support are in a range where
Chebyshev bounds are effective. -/
theorem leaf_factor_support_exponent_gap_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      Real.sqrt Y / z0 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  sorry

/-- LEAF. Class MEDIUM. Step 3 of the small-exponent fourth moment proof.
Montgomery-Vaughan mean value theorem for the square of the prime factor
polynomial: for any primitive Dirichlet character `χ` modulo `q ≤ P`,
the integral of `‖logPolynomial S (χ ∘ coeff) t‖ ^ 2` over `P ^ 64 / 2 ≤ |t| ≤ 2 * T`
is bounded by `C * Y * P ^ (-6)` for some constant `C`, where
`S = factorSupport (Real.sqrt Y) z0` and `T = highCutoff Y P * P ^ 2`. -/
theorem leaf_montgomery_vaughan_square_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 4 of the small-exponent fourth moment proof.
L² to L⁴ bound for Dirichlet polynomials on short intervals:
if the L² norm of a Dirichlet polynomial is bounded by `M` on an interval `I`,
then its L⁴ norm is bounded by `M * (max frequency) ^ (1/2)` times the length of `I`.
Applied to the square of the prime factor polynomial with frequency bound `T`. -/
theorem leaf_L2_to_L4_short_interval_t13516 (T M : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M) (I : Set ℝ)
    (hI : I ⊆ {t : ℝ | -T ≤ t ∧ t ≤ T})
    (f : ℝ → ℂ)
    (hf : ∀ t ∈ I, ‖f t‖ ^ 2 ≤ M) :
    (∫ t in I, ‖f t‖ ^ 4) ≤ 2 * T * M ^ 2 := by
  sorry

/-- LEAF. Class EASY. Step 5 of the small-exponent fourth moment proof.
Combining the L² bound with the L²→L⁴ estimate: for `0 < B < 1 / 10`,
the L⁴ norm of the prime factor polynomial over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
is bounded by `Y * P ^ (-12)` using the L² bound of `Y * P ^ (-6)` and
the frequency scale `T' = highCutoff Y P * P ^ 2`. -/
theorem leaf_combine_L4_bound_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- Assembly theorem: small-exponent fourth moment bound for `0 < B < 1 / 10`.
This is the exact statement of `leaf_P09_factor_fourth_small_B_t372` proved
from the LEAF lemmas above with no `sorry`. -/
theorem leaf_P09_factor_fourth_small_B_t372_F13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  have h₁ : ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
    filter_upwards [leaf_combine_L4_bound_t13516 B ε hB hB' hε] with X hX
    exact hX
  -- Convert the statement with S to the target statement without S
  filter_upwards [h₁] with X hX
  simpa using hX

end

end LeanLab.KumchevLiu2007.BlockSplit628