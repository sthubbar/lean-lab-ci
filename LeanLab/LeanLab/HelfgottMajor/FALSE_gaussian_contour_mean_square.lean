import LeanLab.HelfgottMajor.SPLIT_lemma_4_1_gaussian
import LeanLab.HelfgottMajor.Gamma503
import LeanLab.HelfgottMajor.Weighted457
import LeanLab.HelfgottMajor.DecompF6586Aux
import LeanLab.HelfgottMajor.Decomp454e

/-!
Counterexample to the Gaussian contour mean square bound
`SPLIT_lemma_4_1_gaussian.gaussian_contour_mean_square` at `δ = 0`.

At `δ = 0` the left side is the square root of the integral of
`‖F_0(-1/2 + i t)‖²` over the line of real part minus one half.  On the interval
`[-1/4, 1/4]` the squared integrand is at least `6/5`, so the integral is at least
`3/5`, while `3/5 > sqrt π / 4`.  This contradicts the claimed upper bound
`sqrt (sqrt π / 4)`.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real MeasureTheory LeanLab.HelfgottArcs LeanLab.HelfgottMajor.SplitGaussian123

private theorem sin_pi_three_quarter_norm_sq_le_z9r4 (y : ℝ) (hy : |y| ≤ 1 / 8) :
    ‖Complex.sin ((Real.pi : ℂ) * ((3 / 4 : ℂ) + (y : ℂ) * Complex.I))‖ ^ 2 ≤ 3 / 4 := by
  have harg : (Real.pi : ℂ) * ((3 / 4 : ℂ) + (y : ℂ) * Complex.I) =
      ((3 * Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsq : ‖Complex.sin ((Real.pi : ℂ) * ((3 / 4 : ℂ) + (y : ℂ) * Complex.I))‖ ^ 2 =
      (Real.sin (3 * Real.pi / 4) * Real.cosh (Real.pi * y)) ^ 2 +
        (Real.cos (3 * Real.pi / 4) * Real.sinh (Real.pi * y)) ^ 2 := by
    have hre : ((Real.pi : ℂ) * ((3 / 4 : ℂ) + (y : ℂ) * Complex.I)).re =
        3 * Real.pi / 4 := by simp; ring
    have him : ((Real.pi : ℂ) * ((3 / 4 : ℂ) + (y : ℂ) * Complex.I)).im =
        Real.pi * y := by simp
    rw [Complex.sin_eq, hre, him, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  have hsin3 : Real.sin (3 * Real.pi / 4) ^ 2 = 1 / 2 := by
    have hval : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
    rw [hval, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcos3 : Real.cos (3 * Real.pi / 4) ^ 2 = 1 / 2 := by
    have hval : Real.cos (3 * Real.pi / 4) = -(Real.cos (Real.pi / 4)) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    rw [hval, neg_sq, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hexp32 : Real.exp (8 / 25) ≤ 3 / 2 := by
    by_contra h
    have h' : (3 / 2 : ℝ) < Real.exp (8 / 25) := lt_of_not_ge h
    have hcube : (Real.exp (8 / 25)) ^ 3 = Real.exp (24 / 25) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow_lt : (3 / 2 : ℝ) ^ 3 < Real.exp (8 / 25) ^ 3 :=
      pow_lt_pow_left₀ h' (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : 3 ≠ 0)
    have hgt : (27 / 8 : ℝ) < Real.exp (24 / 25) := by
      rw [← hcube]
      norm_num at hpow_lt ⊢
      exact hpow_lt
    have hlt : Real.exp (24 / 25) < Real.exp 1 :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_one_lt_three]
  have hcosh_le : Real.cosh (Real.pi / 4) ≤ 3 / 2 := by
    have h1 := Real.cosh_le_exp_half_sq (Real.pi / 4)
    have harg' : (Real.pi / 4) ^ 2 / 2 ≤ 8 / 25 := by
      have hp := Real.pi_lt_d2
      have hp0 := Real.pi_pos
      nlinarith
    have h2 : Real.exp ((Real.pi / 4) ^ 2 / 2) ≤ Real.exp (8 / 25) :=
      Real.exp_le_exp.mpr harg'
    linarith
  have h2py : |2 * Real.pi * y| ≤ Real.pi / 4 := by
    have h1 : |2 * Real.pi * y| = 2 * Real.pi * |y| := by
      rw [show 2 * Real.pi * y = (2 * Real.pi) * y by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [h1]
    nlinarith [Real.pi_pos, hy]
  have hcosh2 : Real.cosh (2 * (Real.pi * y)) ≤ 3 / 2 := by
    have h2py' : |2 * (Real.pi * y)| ≤ |Real.pi / 4| := by
      rw [show 2 * (Real.pi * y) = 2 * Real.pi * y by ring,
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      exact h2py
    exact (Real.cosh_le_cosh.mpr h2py').trans hcosh_le
  rw [hsq]
  have hcosh_two : Real.cosh (2 * (Real.pi * y)) =
      Real.cosh (Real.pi * y) ^ 2 + Real.sinh (Real.pi * y) ^ 2 := Real.cosh_two_mul _
  have hexpr : (Real.sin (3 * Real.pi / 4) * Real.cosh (Real.pi * y)) ^ 2 +
      (Real.cos (3 * Real.pi / 4) * Real.sinh (Real.pi * y)) ^ 2 =
      (1 / 2) * (Real.cosh (Real.pi * y) ^ 2 + Real.sinh (Real.pi * y) ^ 2) := by
    rw [mul_pow, mul_pow, hsin3, hcos3]
    ring
  rw [hexpr, ← hcosh_two]
  linarith [hcosh2]

private theorem norm_Gamma_three_quarters_sq_ge_z9r4 (y : ℝ) (hy : |y| ≤ 1 / 8) :
    (3 / 4 : ℝ) ≤ ‖Complex.Gamma ((3 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
  set z : ℂ := (3 / 4 : ℂ) + (y : ℂ) * Complex.I
  have hone : 1 - z = (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
    rw [show z = (3 / 4 : ℂ) + (y : ℂ) * Complex.I from rfl]
    push_cast
    ring
  have hre_one : (1 - z).re = 1 / 4 := by rw [hone]; simp
  have hpos_one : 0 < (1 - z).re := by rw [hre_one]; norm_num
  have hG_one : ‖Complex.Gamma (1 - z)‖ ≤ 4 := by
    have h := LeanLab.HelfgottMajor.Decomp454e.norm_Gamma_le_real (1 - z) hpos_one
    rw [hre_one] at h
    exact h.trans LeanLab.HelfgottMajor.Decomp431a.Gamma_quarter_le_four_F6586
  have hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have hre : ((Real.pi : ℂ) * z).re = Real.pi * (3 / 4) := by simp [z]
    have h1 := congrArg Complex.re hk
    rw [hre] at h1
    simp at h1
    have hk34 : (k : ℝ) * 4 = 3 := by nlinarith [Real.pi_pos]
    have hkZ : k * 4 = 3 := by exact_mod_cast hk34
    omega
  have hmul : (Complex.Gamma z * Complex.Gamma (1 - z)) *
      Complex.sin ((Real.pi : ℂ) * z) = (Real.pi : ℂ) := by
    rw [Complex.Gamma_mul_Gamma_one_sub z, div_mul_cancel₀ _ hsin]
  have hnormeq : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ *
      ‖Complex.sin ((Real.pi : ℂ) * z)‖ = Real.pi := by
    have h := congrArg (fun w : ℂ => ‖w‖) hmul
    simp only [norm_mul, Complex.norm_real] at h
    rw [Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    exact h
  have hsin_sq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ 3 / 4 := by
    simpa [z] using sin_pi_three_quarter_norm_sq_le_z9r4 y hy
  have hbound : (‖Complex.Gamma (1 - z)‖ *
      ‖Complex.sin ((Real.pi : ℂ) * z)‖) ^ 2 ≤ 12 := by
    have h1 : ‖Complex.Gamma (1 - z)‖ ^ 2 ≤ 16 := by
      nlinarith [hG_one, norm_nonneg (Complex.Gamma (1 - z))]
    have h2 : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤ 3 / 4 := hsin_sq
    have h3 : ‖Complex.Gamma (1 - z)‖ ^ 2 * ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 ≤
        16 * (3 / 4) := by
      exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    nlinarith [h3]
  have heq : ‖Complex.Gamma z‖ ^ 2 *
      (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((Real.pi : ℂ) * z)‖) ^ 2 =
      Real.pi ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hnormeq
    calc ‖Complex.Gamma z‖ ^ 2 *
        (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((Real.pi : ℂ) * z)‖) ^ 2
        = (‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ *
            ‖Complex.sin ((Real.pi : ℂ) * z)‖) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [h]
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by
    have h := Real.pi_gt_three
    nlinarith [Real.pi_pos]
  have hmain : Real.pi ^ 2 ≤ ‖Complex.Gamma z‖ ^ 2 * 12 := by
    have hle := mul_le_mul_of_nonneg_left hbound
      (sq_nonneg ‖Complex.Gamma z‖)
    nlinarith [heq, hle]
  nlinarith [hpi2, hmain]

private theorem gaussianMellin_zero_three_half_formula_z9r4 (t : ℝ) :
    gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) =
      (2 : ℂ) ^ (((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) *
        Complex.Gamma ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1) /
        ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) := by
  set z : ℂ := (3 / 2 : ℂ) + (t : ℝ) * Complex.I
  have hre : z.re = 3 / 2 := by simp [z]
  have hpos : 0 < z.re := by rw [hre]; norm_num
  have hne : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    norm_num at this
  have hreg := LeanLab.HelfgottMajor.Gamma503.gaussian_mellin_regularized z hpos
  have h2 : gaussianMellin 0 z =
      ((2 : ℂ) ^ (z / 2) * Complex.Gamma (z / 2 + 1)) / z := by
    rw [eq_div_iff hne, mul_comm]
    exact hreg
  simpa [z] using h2

private theorem gaussianMellin_zero_three_half_sq_ge_z9r4 (t : ℝ) (ht : |t| ≤ 1 / 4) :
    (3 / 8 : ℝ) ≤ ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 := by
  set z : ℂ := (3 / 2 : ℂ) + (t : ℝ) * Complex.I
  set w : ℂ := z / 2
  have hre : z.re = 3 / 2 := by simp [z]
  have hpos : 0 < z.re := by rw [hre]; norm_num
  have hne : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    norm_num at this
  have hreg := LeanLab.HelfgottMajor.Gamma503.gaussian_mellin_regularized z hpos
  have hnorm := congrArg (fun u : ℂ => ‖u‖) hreg
  rw [norm_mul, norm_mul] at hnorm
  have hpow : ‖(2 : ℂ) ^ (z / 2)‖ = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [show z = (3 / 2 : ℂ) + (t : ℝ) * Complex.I from rfl]
    simp only [Complex.div_re, Complex.add_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    norm_num
  rw [hpow] at hnorm
  have hw : w = (3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show w = z / 2 from rfl, show z = (3 / 2 : ℂ) + (t : ℝ) * Complex.I from rfl]
    push_cast
    ring
  have hwre : w.re = 3 / 4 := by rw [hw]; simp
  have hwne : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hwre] at this
    norm_num at this
  have harg : z / 2 + 1 = w + 1 := by rw [show w = z / 2 from rfl]
  rw [harg, Complex.Gamma_add_one w hwne, norm_mul] at hnorm
  have hwz : ‖w‖ = ‖z‖ / 2 := by
    rw [show w = z / 2 from rfl, norm_div, Complex.norm_two]
  rw [hwz] at hnorm
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hG_eq : ‖gaussianMellin 0 z‖ =
      ((2 : ℝ) ^ (3 / 4 : ℝ) / 2) * ‖Complex.Gamma w‖ := by
    have h2 : ‖z‖ * ‖gaussianMellin 0 z‖ =
        ‖z‖ * (((2 : ℝ) ^ (3 / 4 : ℝ) / 2) * ‖Complex.Gamma w‖) := by
      rw [hnorm]; ring
    exact mul_left_cancel₀ hzpos.ne' h2
  have hcoef : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) / 2 := by
    have hbase : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have h0 : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
      have h4 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by
        have h1 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 =
            ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
        rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have he : (3 / 4 : ℝ) * 4 = 3 := by norm_num
        rw [he]
        change (2 : ℝ) ^ ((3 : ℕ) : ℝ) = 8
        rw [Real.rpow_natCast]
        norm_num
      have h1 : (3 / 2 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
        rw [h4]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num : 4 ≠ 0)).mp h1
    linarith
  have hΓ := norm_Gamma_three_quarters_sq_ge_z9r4 (t / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg t])
  have hwz' : w = (3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := hw
  have hwsq : (3 / 4 : ℝ) ≤ ‖Complex.Gamma w‖ ^ 2 := by simpa [hwz'] using hΓ
  have hGsq : (3 / 4 : ℝ) ^ 2 * ‖Complex.Gamma w‖ ^ 2 ≤ ‖gaussianMellin 0 z‖ ^ 2 := by
    rw [hG_eq, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hcoef 2) (sq_nonneg _)
  have h1 : (9 / 16 : ℝ) * (3 / 4) ≤ (3 / 4 : ℝ) ^ 2 * ‖Complex.Gamma w‖ ^ 2 := by
    nlinarith [hwsq]
  have h2 : (3 / 8 : ℝ) ≤ (9 / 16 : ℝ) * (3 / 4) := by norm_num
  simpa [z] using (h2.trans (h1.trans hGsq))

private theorem gaussianMellin_zero_three_half_continuous_z9r4 :
    Continuous (fun t : ℝ => gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)) := by
  have hgs : Continuous (fun t : ℝ => (3 / 2 : ℂ) + (t : ℝ) * Complex.I) := by fun_prop
  have hGamma : Continuous (fun t : ℝ =>
      Complex.Gamma ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hlin : ContinuousAt (fun t : ℝ =>
        (((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1) t := by fun_prop
    refine (Complex.continuousAt_Gamma _ ?_).comp hlin
    intro m hm
    have hre : ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1).re = 7 / 4 := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, add_zero, zero_add]
      norm_num
    have h := congrArg Complex.re hm
    simp only [hre, Complex.neg_re, Complex.natCast_re] at h
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpow : Continuous (fun t : ℝ =>
      (2 : ℂ) ^ ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2))) :=
    Continuous.const_cpow (hgs.div_const 2) (Or.inl (by norm_num))
  have hquot : Continuous (fun t : ℝ =>
      (2 : ℂ) ^ ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2)) *
        Complex.Gamma ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1) /
        ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)) :=
    (hpow.mul hGamma).div hgs (fun t => by
      intro h
      have := congrArg Complex.re h
      simp at this)
  have heq : (fun t : ℝ => gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)) =
      (fun t : ℝ => (2 : ℂ) ^ ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2)) *
        Complex.Gamma ((((3 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) + 1) /
        ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)) := by
    funext t
    exact gaussianMellin_zero_three_half_formula_z9r4 t
  rw [heq]
  exact hquot

private theorem norm_half_line_sq_z9r4 (t : ℝ) :
    ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 = 1 / 4 + t ^ 2 := by
  have hcast : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hcast, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
  ring_nf

/-- The Gaussian contour mean square bound is false at `δ = 0`. -/
theorem not_gaussian_contour_mean_square :
    ¬ (type_of% @SplitGaussian123.gaussian_contour_mean_square) := by
  intro hbound
  have h0 := hbound 0
  set F : ℝ → ℝ := fun t =>
    ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) /
      ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 with hF
  have h0' : Real.sqrt (∫ t : ℝ, F t) ≤ Real.sqrt (Real.sqrt Real.pi / 4) := by
    have hfun : (fun t : ℝ =>
        ‖(gaussianMellin 0 ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I + 2) -
          (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) *
            gaussianMellin 0 ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I + 1)) /
          ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) = F := by
      funext t
      rw [hF]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
      congr 2
      ring
    rw [← hfun]
    simpa using h0
  have hGcont : Continuous (fun t : ℝ =>
      gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)) :=
    gaussianMellin_zero_three_half_continuous_z9r4
  have hscont : Continuous (fun t : ℝ => (-1 / 2 : ℂ) + (t : ℝ) * Complex.I) := by fun_prop
  have hsne : ∀ t : ℝ, (-1 / 2 : ℂ) + (t : ℝ) * Complex.I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hFcont : Continuous F := by
    rw [hF]
    exact ((hGcont.div hscont hsne).norm.pow 2)
  have hintG : Integrable (fun t : ℝ =>
      ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) := by
    apply Integrable.of_integral_ne_zero
    have hw : (∫ t : ℝ, ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) =
        2 * Real.pi * (Real.sqrt Real.pi / 4) := by
      have hfun : (fun t : ℝ => ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) =
          (fun t : ℝ => ‖LeanLab.HelfgottMajor.Decomp269a.gaussianMellin 0
            ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2) := by
        funext t
        rfl
      rw [hfun]
      exact LeanLab.HelfgottMajor.Weighted457.weighted_line_integral (0 : ℝ)
    rw [hw]
    have hp : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hintF : Integrable F := by
    refine (hintG.const_mul 4).mono' hFcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [hF]
    have hnonneg : 0 ≤ ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) /
        ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    rw [norm_div, div_pow]
    set s : ℂ := (-1 / 2 : ℂ) + (t : ℝ) * Complex.I
    have hsSq : (1 / 4 : ℝ) ≤ ‖s‖ ^ 2 := by
      have hnorm : ‖s‖ ^ 2 = 1 / 4 + t ^ 2 := by
        rw [show s = (-1 / 2 : ℂ) + (t : ℝ) * Complex.I from rfl]
        exact norm_half_line_sq_z9r4 t
      rw [hnorm]
      nlinarith [sq_nonneg t]
    have hspos : 0 < ‖s‖ ^ 2 := by linarith
    have hG2 : 0 ≤ ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 := sq_nonneg _
    rw [div_le_iff₀ hspos]
    nlinarith [hsSq, hG2]
  have hf_lower : ∀ t : ℝ, |t| ≤ 1 / 4 → (6 / 5 : ℝ) ≤ F t := by
    intro t ht
    change (6 / 5 : ℝ) ≤ ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I) /
      ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2
    have hden := gaussianMellin_zero_three_half_sq_ge_z9r4 t ht
    have hden_sq : ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 ≤ 5 / 16 := by
      rw [norm_half_line_sq_z9r4 t]
      have ht2 : t ^ 2 ≤ 1 / 16 := by
        have := abs_le.mp ht
        nlinarith [this.1, this.2]
      nlinarith
    have hsne' : (-1 / 2 : ℂ) + (t : ℝ) * Complex.I ≠ 0 := by
      intro hh
      have := congrArg Complex.re hh
      simp at this
    have hspos : 0 < ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hsne')
    rw [norm_div, div_pow]
    have h1 : (3 / 8 : ℝ) / ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 ≤
        ‖gaussianMellin 0 ((3 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ^ 2 /
          ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 :=
      div_le_div_of_nonneg_right hden hspos.le
    have h2 : (3 / 8 : ℝ) / (5 / 16) ≤
        (3 / 8 : ℝ) / ‖(-1 / 2 : ℂ) + (t : ℝ) * Complex.I‖ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) hspos hden_sq
    have hval : (3 / 8 : ℝ) / (5 / 16) = 6 / 5 := by norm_num
    linarith
  have hIoc_ge : (3 / 5 : ℝ) ≤ ∫ t in (-1 / 4 : ℝ)..(1 / 4), F t := by
    have hmono : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (6 / 5 : ℝ) ≤
        ∫ t in (-1 / 4 : ℝ)..(1 / 4), F t := by
      refine intervalIntegral.integral_mono_on (μ := volume)
        (f := fun _ : ℝ => (6 / 5 : ℝ)) (g := F) (by norm_num)
        intervalIntegrable_const (hFcont.intervalIntegrable _ _) ?_
      intro t ht
      exact hf_lower t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    have hconst : ∫ t in (-1 / 4 : ℝ)..(1 / 4), (6 / 5 : ℝ) = 3 / 5 := by
      rw [intervalIntegral.integral_const]
      norm_num
    linarith
  have hnonneg_ae : ∀ᵐ t ∂volume, (0 : ℝ) ≤ F t :=
    Filter.Eventually.of_forall (fun t => by
      rw [hF]; exact sq_nonneg _)
  have hIoc_eq : (∫ t in (-1 / 4 : ℝ)..(1 / 4), F t) =
      ∫ t in Set.Ioc (-1 / 4 : ℝ) (1 / 4), F t :=
    intervalIntegral.integral_of_le (by norm_num)
  have hwhole_ge : (3 / 5 : ℝ) ≤ ∫ t : ℝ, F t := by
    refine hIoc_ge.trans ?_
    rw [hIoc_eq]
    exact setIntegral_le_integral hintF hnonneg_ae
  have hpi4_lt : Real.sqrt Real.pi / 4 < 3 / 5 := by
    have hsqrtpi_lt : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4]
      exact Real.pi_lt_four
    linarith
  have hwhole_gt : Real.sqrt Real.pi / 4 < ∫ t : ℝ, F t := lt_of_lt_of_le hpi4_lt hwhole_ge
  have hsqrt_gt : Real.sqrt (Real.sqrt Real.pi / 4) < Real.sqrt (∫ t : ℝ, F t) := by
    apply Real.sqrt_lt_sqrt
    · positivity
    · exact hwhole_gt
  linarith

end LeanLab.HelfgottMajor

#print axioms LeanLab.HelfgottMajor.not_gaussian_contour_mean_square
