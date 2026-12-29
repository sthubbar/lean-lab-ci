import LeanLab.KumchevLiu2007.SPLIT_P09_nonprincipal_one_width

/-!
Split leaves for `leaf_P09_principal_one_width` in `SPLIT_P09_principal_one_width.lean`.
Decomposes the principal one-width relative-square energy bound into four
self-contained steps: the elementary scalar and Mellin tail budget, the low
frequency band, the intermediate-band smooth model polynomial, and the
intermediate-band distinct semiprime polynomial.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. Step 1 of `leaf_P09_principal_one_width`: scalar parameter
bounds and Mellin tail budget at the raised cutoff `highCutoff Y P * P ^ 2`.
Since `P = (Real.log X) ^ B` grows slower than `Y ^ (1 / 8)`, eventually
`1 ≤ Real.sqrt Y / (T * P ^ 2)`, so the linear tail term is absorbed into the
quadratic term `Y * (Real.sqrt Y / (T * P ^ 2)) ^ 2 = (Y / T) ^ 2 * P ^ (-4 : ℤ)`,
while `Real.exp (1 / T) - 1 ≤ 2 / T` for `1 ≤ T`. -/
theorem leaf_P09_principal_scalar_budget_t368 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      let T' := T * P ^ 2
      1 ≤ Y ∧ 1 ≤ P ∧ 1 ≤ T ∧ 1 ≤ T' ∧
        (Real.exp (1 / T) - 1) ^ 2 ≤ 4 / T ^ 2 ∧
        Y * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2) ≤
          2 * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 2 of `leaf_P09_principal_one_width`: low-frequency
mean square on `[-P^64, P^64]` of the centered principal distinct-semiprime
Dirichlet polynomial. At conductor one, the prime number theorem with a strong
error term and partial summation in the two prime factors match the distinct
semiprime indicator against the smooth integral model `f2Weight - 1 / log`. -/
theorem leaf_P09_principal_low_band_t368 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow Y)
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        K * Y * P ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_principal_one_width`: intermediate-band
mean square of the smooth semiprime model Dirichlet polynomial on
`P^64 < |t| ≤ highCutoff Y P * P^2`. Because `f2Weight (z0) m - 1 / log m` is
smooth and slowly varying on `squareWindow Y`, summation by parts bounds the
polynomial by `O(Real.sqrt Y / |t|)` and integrating the square yields
`O(Y * P ^ (-64)) ≤ K * Y * P ^ (-4 : ℤ)`. -/
theorem leaf_P09_principal_model_mid_band_t368 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      (∫ t in Icc (-T') T' \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow Y)
          (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
            1 / Real.log (m : ℝ) : ℝ) : ℂ)) t‖ ^ 2) ≤
        K * Y * P ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 4 of `leaf_P09_principal_one_width`: intermediate-band
mean square of the distinct semiprime Dirichlet polynomial on
`P^64 < |t| ≤ highCutoff Y P * P^2`. Separating the two prime factors by
smooth truncation and applying the fourth-moment estimate for the prime factor
polynomial on the intermediate band yields `K * Y * P ^ (-4 : ℤ)`. -/
theorem leaf_P09_principal_semiprime_mid_band_t368 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      (∫ t in Icc (-T') T' \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
        ‖logPolynomial (squareWindow Y)
          (fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) t‖ ^ 2) ≤
        K * Y * P ^ (-4 : ℤ) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
