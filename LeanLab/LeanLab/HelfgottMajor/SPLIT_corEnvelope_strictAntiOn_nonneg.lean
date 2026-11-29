import LeanLab.HelfgottMajor.Decomp503a

namespace LeanLab.HelfgottMajor.Decomp269c

open Real Set SplitGaussian123

/-- LEAF. Class EASY. The envelope of P0014 display 4.34 on page 41 is strictly decreasing
at nonnegative heights, including across the branch switch. -/
theorem corEnvelope_strictAntiOn_nonneg (δ : ℝ) :
    StrictAntiOn (corEnvelope δ) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  let d := (π * δ) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  simp only [corEnvelope, abs_of_nonneg hx0, abs_of_nonneg hy0, ← show d = (π * δ) ^ 2 from rfl]
  by_cases hxcut : x < 3 / 2 * d
  · have hd : 0 < d := by nlinarith
    rw [ite_eq_left hxcut]
    by_cases hycut : y < 3 / 2 * d
    · rw [ite_eq_left hycut, exp_lt_exp, div_pow, div_pow]
      change -0.1065 * (y ^ 2 / d) < -0.1065 * (x ^ 2 / d)
      have hsq := pow_lt_pow_left₀ hxy hx0 (by decide : (2 : ℕ) ≠ 0)
      have hratio := div_lt_div_of_pos_right hsq hd
      linarith
    · rw [ite_eq_right hycut, exp_lt_exp, div_pow]
      change -0.1598 * y < -0.1065 * (x ^ 2 / d)
      have hratio : x ^ 2 / d ≤ 3 / 2 * x := by
        apply (div_le_iff₀ hd).mpr
        nlinarith [mul_le_mul_of_nonneg_right hxcut.le hx0]
      linarith
  · have hycut : ¬ y < 3 / 2 * d :=
      not_lt.mpr ((le_of_not_gt hxcut).trans hxy.le)
    rw [ite_eq_right hxcut, ite_eq_right hycut, exp_lt_exp]
    linarith

end LeanLab.HelfgottMajor.Decomp269c
