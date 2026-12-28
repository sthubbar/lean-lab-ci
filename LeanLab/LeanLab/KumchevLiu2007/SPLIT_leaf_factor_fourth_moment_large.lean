import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. First open subcase of the large conductor fourth-moment bound: for the
exponent range from one tenth up to three quarters and for conductors strictly
above P to the one half and at most P to the three quarters, under the ordered
band condition, the fourth moment over the band is at most Y times P to the
power minus twelve. This is the small-conductor half of the low-B open range. -/
theorem leaf_factor_fourth_moment_large_low_B_small_q (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hBge : 1 / 10 ≤ B) (hBlt : B < 3 / 4) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) → (q : ℝ) ≤ P ^ (3 / 4 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Second open subcase of the large conductor fourth-moment bound: for the
exponent range from one tenth up to three quarters and for conductors strictly
above P to the three quarters and at most P, under the ordered band condition,
the fourth moment over the band is at most Y times P to the power minus twelve.
This is the large-conductor half of the low-B open range. -/
theorem leaf_factor_fourth_moment_large_low_B_large_q (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hBge : 1 / 10 ≤ B) (hBlt : B < 3 / 4) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) → P ^ (3 / 4 : ℝ) < (q : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Third open subcase of the large conductor fourth-moment bound: for
exponents at least three quarters and for conductors strictly above P to the
one half and at most P to the three quarters, under the ordered band condition,
the fourth moment over the band is at most Y times P to the power minus twelve.
This is the small-conductor half of the high-B open range. -/
theorem leaf_factor_fourth_moment_large_high_B_small_q (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hBhigh : 3 / 4 ≤ B) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) → (q : ℝ) ≤ P ^ (3 / 4 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Fourth open subcase of the large conductor fourth-moment bound: for
exponents at least three quarters and for conductors strictly above P to the
three quarters and at most P, under the ordered band condition, the fourth
moment over the band is at most Y times P to the power minus twelve. This is
the large-conductor half of the high-B open range. -/
theorem leaf_factor_fourth_moment_large_high_B_large_q (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε)
    (hBhigh : 3 / 4 ≤ B) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) → P ^ (3 / 4 : ℝ) < (q : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- Assembly of the large conductor fourth-moment bound from the elementary
small-exponent bound and the four open subcases cut by the exponent threshold
three quarters and the conductor threshold P to the three quarters. -/
theorem leaf_factor_fourth_moment_large_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  by_cases hsmall : B < 1 / 10
  · filter_upwards [factor_fourth_moment_small_B_t12874 B ε _hB hsmall _hε] with X hX
    intro Y P T _ q _ _ _ _ χ _
    exact hX q χ
  · have hBge : 1 / 10 ≤ B := le_of_not_gt hsmall
    by_cases hBmid : B < 3 / 4
    · filter_upwards [leaf_factor_fourth_moment_large_low_B_small_q B ε _hB _hε hBge hBmid,
        leaf_factor_fourth_moment_large_low_B_large_q B ε _hB _hε hBge hBmid] with X h1 h2
      intro Y P T hband q hq hqP hq2 hgt χ hχ
      by_cases hqmid : (q : ℝ) ≤ P ^ (3 / 4 : ℝ)
      · exact h1 hband q hq hqP hq2 hgt hqmid χ hχ
      · exact h2 hband q hq hqP hq2 hgt (lt_of_not_ge hqmid) χ hχ
    · have hBhigh : 3 / 4 ≤ B := le_of_not_gt hBmid
      filter_upwards [leaf_factor_fourth_moment_large_high_B_small_q B ε _hB _hε hBhigh,
        leaf_factor_fourth_moment_large_high_B_large_q B ε _hB _hε hBhigh] with X h1 h2
      intro Y P T hband q hq hqP hq2 hgt χ hχ
      by_cases hqmid : (q : ℝ) ≤ P ^ (3 / 4 : ℝ)
      · exact h1 hband q hq hqP hq2 hgt hqmid χ hχ
      · exact h2 hband q hq hqP hq2 hgt (lt_of_not_ge hqmid) χ hχ

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
