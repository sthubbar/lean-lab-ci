import LeanLab.HelfgottMajor.ZetaCriticalEM746

/-!
An Euler Maclaurin enclosure at height 93 over 2 in the horizontal counting segment.
Helfgott Part I, the zeta expansion preceding the count on pages 72 and 73.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Complex

/-- The sum of the first 48 Dirichlet terms approximates zeta with error at most three fifths
along the horizontal segment from real part one half to real part two at height 93 over 2. -/
theorem zeta_horizontal_EM49_error (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
    let s := (σ : ℂ) + (93 / 2 : ℂ) * I
    ‖riemannZeta s - ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)‖ ≤ 3 / 5 := by
  let s := (σ : ℂ) + (93 / 2 : ℂ) * I
  let P := ∑ n ∈ Finset.range 48, ((n : ℂ) + 1) ^ (-s)
  let A := (49 : ℂ) ^ (1 - s) / (s - 1)
  let B := (49 : ℂ) ^ (-s) / 2
  let C := s * (49 : ℂ) ^ (-s - 1) / 12
  have hre : s.re = σ := by norm_num [s, Complex.mul_re]
  have him : s.im = 93 / 2 := by norm_num [s, Complex.mul_im]
  have hσ : 0 < σ := by linarith
  have hs0 : 0 < s.re := by rwa [hre]
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    norm_num at him
  have hEM := Feed1127LowZeroEMHalf.hurwitzZeta_EM2_bound_proved
    (α := 1) (s := s) (by norm_num) (by norm_num) hs0 hs1 48
  have hcircle : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  have hC : ((48 : ℕ) : ℂ) + ((1 : ℝ) : ℂ) = 49 := by norm_num
  have hR : ((48 : ℕ) : ℝ) + 1 = 49 := by norm_num
  rw [hcircle, HurwitzZeta.hurwitzZeta_zero, hC, hR, hre, Complex.ofReal_one] at hEM
  have hsNorm : ‖s‖ ≤ 47 := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him, Real.sqrt_le_left (by norm_num)]
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hb)]
  have hs1Norm : ‖s + 1‖ ≤ 47 := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      hre, him, Complex.one_re, Complex.one_im, add_zero, Real.sqrt_le_left (by norm_num)]
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hb)]
  have hdenom : (93 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, him, Complex.one_im, sub_zero, abs_of_pos (by norm_num)] at h
    exact h
  have hroot : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpowA : (49 : ℝ) ^ (1 - σ) ≤ 7 := by
    rw [← hroot, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpowB : (49 : ℝ) ^ (-σ) ≤ 1 / 7 := by
    have hbase : (49 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 7 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hroot, one_div]
    rw [← hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpowC : (49 : ℝ) ^ (-σ - 1) ≤ 1 / 343 := by
    have hbase : (49 : ℝ) ^ (-(1 / 2) - 1 : ℝ) = 1 / 343 := by
      rw [show (-(1 / 2) - 1 : ℝ) = -(1 / 2 * 3) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 49), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 49),
        ← Real.sqrt_eq_rpow, hroot, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← hbase]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnc (w : ℂ) : ‖(49 : ℂ) ^ w‖ = (49 : ℝ) ^ w.re :=
    by simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 49) w
  have hA : ‖A‖ ≤ 14 / 93 := by
    dsimp only [A]
    rw [norm_div, hnc, Complex.sub_re, Complex.one_re, hre]
    calc
      _ ≤ (7 : ℝ) / ‖s - 1‖ := div_le_div_of_nonneg_right hpowA (norm_nonneg _)
      _ ≤ 7 / (93 / 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdenom
      _ = _ := by norm_num
  have hB : ‖B‖ ≤ 1 / 14 := by
    dsimp only [B]
    rw [norm_div, hnc, Complex.neg_re, hre, Complex.norm_ofNat]
    calc
      _ ≤ (1 / 7 : ℝ) / 2 := div_le_div_of_nonneg_right hpowB (by norm_num)
      _ = _ := by norm_num
  have hC' : ‖C‖ ≤ 47 / 4116 := by
    dsimp only [C]
    rw [norm_div, norm_mul, hnc, Complex.sub_re, Complex.neg_re, Complex.one_re, hre,
      Complex.norm_ofNat]
    calc
      _ ≤ (47 : ℝ) * (1 / 343) / 12 := div_le_div_of_nonneg_right
        (mul_le_mul hsNorm hpowC (by positivity) (by norm_num)) (by norm_num)
      _ = _ := by norm_num
  have hErr : ‖riemannZeta s - (P + A + B + C)‖ ≤ 2209 / 6174 := by
    refine hEM.trans ?_
    have hN : ‖s‖ * ‖s + 1‖ * (49 : ℝ) ^ (-σ - 1) ≤ 47 * 47 * (1 / 343) :=
      mul_le_mul (mul_le_mul hsNorm hs1Norm (norm_nonneg _) (by norm_num))
        hpowC (by positivity) (by positivity)
    calc
      _ ≤ 47 * 47 * (1 / 343) / (12 * (σ + 1)) :=
        div_le_div_of_nonneg_right hN (by positivity)
      _ ≤ 47 * 47 * (1 / 343) / (12 * (1 / 2 + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = _ := by norm_num
  change ‖riemannZeta s - P‖ ≤ 3 / 5
  calc
    _ = ‖riemannZeta s - (P + A + B + C) + A + B + C‖ := by congr 1; ring
    _ ≤ ‖riemannZeta s - (P + A + B + C)‖ + ‖A‖ + ‖B‖ + ‖C‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3 / 5 := by linarith

end LeanLab.HelfgottMajor
