import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

/-!
Split leaves for `leaf_P09_nonprincipal_one_width` in `SPLIT_P09_nonprincipal_one_width.lean`.
Decomposes the central frequency band of the nonprincipal distinct semiprime polynomial
up to the enlarged cutoff `highCutoff Y P * P ^ 2` into the low band, the prime factor
fourth moment, and the passage from the fourth moment to the middle band.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. Step 1 of `leaf_P09_nonprincipal_one_width`.
Low frequency band bound for the nonprincipal distinct semiprime polynomial:
for a primitive character of conductor from 2 to P, the mean square of the
Dirichlet polynomial over frequencies of absolute value at most P to the 64
is at most Y times P to the minus 4 for all sufficiently large X. -/
theorem leaf_P09_nonprincipal_low_band_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖logPolynomial (squareWindow Y)
              (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2) ≤
            Y * P ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 2 of `leaf_P09_nonprincipal_one_width`.
Fourth moment of the twisted prime factor polynomial on the enlarged middle band:
for a primitive character of conductor from 2 to P, the fourth power integral of
the prime factor polynomial over frequencies between half of P to the 64 and
twice the enlarged cutoff `highCutoff Y P * P ^ 2` is at most Y times P to the
minus 12 for all sufficiently large X. -/
theorem leaf_P09_nonprincipal_factor_fourth_moment_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_one_width`.
Middle band mean square of the nonprincipal distinct semiprime polynomial from
the prime factor fourth moment: remove the equal-factor diagonal and apply
Fejer product-window smoothing to bound the integral over frequencies between
P to the 64 and the enlarged cutoff `highCutoff Y P * P ^ 2` by Y times P to
the minus 4 for all sufficiently large X. -/
theorem leaf_P09_nonprincipal_middle_from_fourth_t369 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) →
          (∫ t in Icc (-T') T' \ Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
            ‖logPolynomial (squareWindow Y)
              (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) * χ m) t‖ ^ 2) ≤
            Y * P ^ (-4 : ℤ) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
