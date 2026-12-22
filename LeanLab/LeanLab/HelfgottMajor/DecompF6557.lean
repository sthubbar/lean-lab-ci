import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
Split of `negative_bottom_gaussian_lower_window_high_small_delta_series_finite_compare` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_high_small_delta_series_compare`,
FREE-nv-13 task6557. The target compares the norm of the forty term partial sum at
`1/2 + i t` with twice the norm of the partial sum at `1/2 - i`, with slack one ten
thousandth on both sides. The split has two leaves: a certified lower bound on the reference
partial sum at `1/2 - i`, and a certified ratio bound between the two partial sums on the
ordinate window. The assembly is pure linear arithmetic in the two norms.

Numerics, mpmath at thirty digits, delta in steps of one two hundredth on `[-1/2, 1/2]`, six
ordinates on the window: the norm of the partial sum at `1/2 - i` is at least 0.0583, and
the ratio of the partial sums is at most 0.960.

Both leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real

/-- LEAF. Step 1 of the argument: a certified lower bound on the reference partial sum.
For every `δ` with `|δ| ≤ 1/2`, the norm of the forty term partial sum of the small
parameter series at the reference point `1/2 - i` is at least `583/10000` (numerically
at least 0.0583). HARD: a polynomial of degree thirty nine in `δ` with complex Gamma
values at a single point, by interval evaluation. -/
theorem leaf_F6557_ref_lower (δ : ℝ) (hδ : |δ| ≤ 1 / 2) :
    583 / 10000 ≤ ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
        (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  have hδ' : -(1 / 2 : ℝ) ≤ δ ∧ δ ≤ 1 / 2 := abs_le.mp hδ
  norm_num [Complex.norm_def]
  sorry

/-- LEAF. Step 2 of the argument: a certified ratio bound between the two partial sums.
For `|δ| ≤ 1/2` and ordinates `t` from minus eleven eighths to minus five quarters, the
norm of the forty term partial sum at `1/2 + i t` is at most `24/25` times the norm of the
partial sum at `1/2 - i` (numerically the ratio is at most 0.960). HARD: a polynomial of
degree thirty nine in `δ` with complex Gamma values on a short vertical segment, by
interval evaluation. -/
theorem leaf_F6557_ratio (δ : ℝ) (hδ : |δ| ≤ 1 / 2) {t : ℝ} (hlo : -(11 / 8) ≤ t)
    (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
        ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
          Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ ≤
      24 / 25 * ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := by
  have hδ' : -(1 / 2 : ℝ) ≤ δ ∧ δ ≤ 1 / 2 := abs_le.mp hδ
  have ht' : (-(11 / 8) : ℝ) ≤ t ∧ t ≤ -(5 / 4) := ⟨hlo, hhi⟩
  norm_num [Complex.norm_def]
  sorry

/-- Assembly of the split, FREE-nv-13 task6557. The statement of
`negative_bottom_gaussian_lower_window_high_small_delta_series_finite_compare` character
for character, proved from the two leaves by linear arithmetic: the ratio leaf bounds the
left norm by `24/25` of the reference norm, and the lower leaf gives
`26/25 * 583/10000 > 3/10000`, which absorbs the three ten thousandths of slack. -/
theorem negative_bottom_gaussian_lower_window_high_small_delta_series_finite_compare_F6557
    (δ : ℝ) (hδ : |δ| ≤ 1 / 2) {t : ℝ} (hlo : -(11 / 8) ≤ t) (hhi : t ≤ -(5 / 4)) :
    ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) *
          ((2 : ℂ) ^ ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) + n) / 2))‖ + 1 / 10000 ≤
      2 * (‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
          (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
            Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ - 1 / 10000) := by
  have hB := leaf_F6557_ref_lower δ hδ
  have hR := leaf_F6557_ratio δ hδ hlo hhi
  have hnn : 0 ≤ ‖∑ n ∈ Finset.range 40, (2 * (π : ℂ) * (δ : ℂ) * Complex.I) ^ n /
      (n.factorial : ℂ) * ((2 : ℂ) ^ ((((1 / 2 : ℂ) - Complex.I) + n) / 2 - 1) *
        Complex.Gamma ((((1 / 2 : ℂ) - Complex.I) + n) / 2))‖ := norm_nonneg _
  linarith

end LeanLab.HelfgottMajor.Decomp431a
