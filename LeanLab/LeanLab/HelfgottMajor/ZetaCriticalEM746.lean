import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq

/-!
A finite approximation to zeta on the critical line for the low zero witness.
The method is Euler Maclaurin summation as used in Edwards chapter 6, page 96.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Complex

/-- The two term Euler Maclaurin formula at cutoff 49 on the critical line.
The denominator in the remainder is 12 times three halves times the cube of seven. -/
theorem zeta_critical_EM49_error (t : ℝ) (ht : 0 ≤ t) :
    let s := (1 / 2 : ℂ) + (t : ℂ) * I
    ‖riemannZeta s -
      ((∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)) +
        (49 : ℂ) ^ (1 - s) / (s - 1) + (49 : ℂ) ^ (-s) / 2 +
        s * (49 : ℂ) ^ (-s - 1) / 12)‖ ≤ (t + 1 / 2) * (t + 3 / 2) / 6174 := by
  let s := (1 / 2 : ℂ) + (t : ℂ) * I
  change ‖riemannZeta s - _‖ ≤ _
  have hre : s.re = 1 / 2 := by simp [s]
  have him : s.im = t := by simp [s]
  have hs : 0 < s.re := by rw [hre]; norm_num
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hEM := Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (s := s) (by norm_num) (by norm_num) hs h1 48
  have hcircle : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  have hC : ((48 : ℕ) : ℂ) + ((1 : ℝ) : ℂ) = 49 := by norm_num
  have hR : ((48 : ℕ) : ℝ) + 1 = 49 := by norm_num
  rw [hcircle, HurwitzZeta.hurwitzZeta_zero, hC, hR, hre, Complex.ofReal_one] at hEM
  refine hEM.trans ?_
  have hx : ‖s‖ ≤ t + 1 / 2 := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = t + 1 / 2 := by rw [hre, him, abs_of_nonneg ht]; norm_num; ring
  have hy : ‖s + 1‖ ≤ t + 3 / 2 := by
    calc
      ‖s + 1‖ ≤ |(s + 1).re| + |(s + 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = t + 3 / 2 := by
        rw [Complex.add_re, Complex.add_im, hre, him, Complex.one_re, Complex.one_im, add_zero,
          abs_of_nonneg ht]
        norm_num
        ring
  have hpow : (49 : ℝ) ^ (-(1 / 2) - 1 : ℝ) = (343 : ℝ)⁻¹ := by
    rw [show (-(1 / 2) - 1 : ℝ) = -(1 / 2 * 3) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 49),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 49), ← Real.sqrt_eq_rpow,
      show Real.sqrt 49 = 7 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], show (3 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  rw [hpow]
  have hp : ‖s‖ * ‖s + 1‖ ≤ (t + 1 / 2) * (t + 3 / 2) :=
    mul_le_mul hx hy (norm_nonneg _) (by positivity)
  calc
    ‖s‖ * ‖s + 1‖ * (343 : ℝ)⁻¹ / (12 * (1 / 2 + 1)) =
        (‖s‖ * ‖s + 1‖) / 6174 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hp (by norm_num)

end LeanLab.HelfgottMajor
