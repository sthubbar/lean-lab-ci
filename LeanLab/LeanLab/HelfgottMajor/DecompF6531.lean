import LeanLab.HelfgottMajor.SPLIT_book_zero_count_large_height_upper_short_conductor_le_height

/-!
# Split of the large-logarithm zero-count estimate

For `ℓ = log (q (T + 2) / (2π)) ≥ 27.02`, the proof chooses

* `η = 18 / (10ℓ + 9)`,
* `c = 1 + 391 / (74ℓ + 683)`,
* `r = 149 / 140 + 769 / (30ℓ + 512)`,

and then bounds the zero count from above and from below.  The three range leaves below are
elementary and proved here.  The two one-sided zero-count leaves are the remaining analytic
steps.  The assembly combines them with `abs_le` and has no gap of its own.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF: The shift parameter used in the large-logarithm range satisfies
`0 < 18 / (10ℓ + 9) ≤ 0.08` when `ℓ ≥ 27.02`. -/
theorem large_ell_eta_range_F6531 {ℓ : ℝ} (hℓ : 27.02 ≤ ℓ) :
    0 < 18 / (10 * ℓ + 9) ∧ 18 / (10 * ℓ + 9) ≤ 0.08 := by
  have hden : 0 < 10 * ℓ + 9 := by nlinarith
  constructor
  · exact div_pos (by norm_num) hden
  · rw [div_le_iff₀ hden]
    nlinarith

/-- LEAF: The contour parameter used in the large-logarithm range satisfies
`1 < 1 + 391 / (74ℓ + 683) < 1.15` when `ℓ ≥ 27.02`. -/
theorem large_ell_c_range_F6531 {ℓ : ℝ} (hℓ : 27.02 ≤ ℓ) :
    1 < 1 + 391 / (74 * ℓ + 683) ∧ 1 + 391 / (74 * ℓ + 683) < 1.15 := by
  have hden : 0 < 74 * ℓ + 683 := by nlinarith
  constructor
  · have hpos : 0 < 391 / (74 * ℓ + 683) := div_pos (by norm_num) hden
    linarith
  · have hfrac : 391 / (74 * ℓ + 683) < 0.15 := by
      rw [div_lt_iff₀ hden]
      nlinarith
    linarith

/-- LEAF: The contour radius used in the large-logarithm range satisfies
`1.06 < 149 / 140 + 769 / (30ℓ + 512) < 1.65` when `ℓ ≥ 27.02`. -/
theorem large_ell_r_range_F6531 {ℓ : ℝ} (hℓ : 27.02 ≤ ℓ) :
    1.06 < 149 / 140 + 769 / (30 * ℓ + 512) ∧
      149 / 140 + 769 / (30 * ℓ + 512) < 1.65 := by
  have hden : 0 < 30 * ℓ + 512 := by nlinarith
  constructor
  · have hbase : (1.06 : ℝ) < 149 / 140 := by norm_num
    have hpos : 0 < 769 / (30 * ℓ + 512) := div_pos (by norm_num) hden
    linarith
  · have hfrac : 769 / (30 * ℓ + 512) < 41 / 70 := by
      rw [div_lt_iff₀ hden]
      nlinarith
    linarith

/-- LEAF: The upper one-sided large-logarithm zero-count estimate.  The multiplicity sum is
at most the main term with the parity correction, plus the stated logarithmic error. -/
theorem bennett_large_ell_zero_count_upper_F6531
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T)
    (hℓ : 27.02 ≤ Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ)) ≤
      (T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) -
        (χ (-1)).re / 4) +
        (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
          2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) := by
  have hB := (abs_le.mp ((bennett_two_sided_zero_count χ hχ hq hT).2 (by linarith))).2
  linarith

/-- LEAF: The lower one-sided large-logarithm zero-count estimate.  The multiplicity sum is
at least the main term with the parity correction, minus the stated logarithmic error. -/
theorem bennett_large_ell_zero_count_lower_F6531
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T)
    (hℓ : 27.02 ≤ Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) :
    (T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) -
        (χ (-1)).re / 4) -
        (0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) +
          2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5) ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ) := by
  have hB := (abs_le.mp ((bennett_two_sided_zero_count χ hχ hq hT).2 (by linarith))).1
  linarith

/-- Assembly of the large-logarithm zero-count estimate from its upper and lower leaves. -/
theorem bennett_large_ell_zero_count_F6531 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T)
    (hℓ : 27.02 ≤ Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) :
    |∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ) - (T / Real.pi * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) - (χ (-1)).re / 4)| ≤ 0.22737 * Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi)) + 2 * Real.log (1 + Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))) - 0.5 := by
  have hupper := bennett_large_ell_zero_count_upper_F6531 χ hχ hq hT hℓ
  have hlower := bennett_large_ell_zero_count_lower_F6531 χ hχ hq hT hℓ
  rw [abs_le]
  constructor <;> linarith

end LeanLab.HelfgottMajor.ZeroCount1623
