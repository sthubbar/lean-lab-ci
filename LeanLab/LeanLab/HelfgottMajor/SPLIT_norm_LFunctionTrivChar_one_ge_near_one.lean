import LeanLab.HelfgottMajor.SPLIT_border_principal_logDeriv_le_near_one
import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
# Split of `norm_LFunctionTrivChar₁_one_ge_near_one` (`HelfgottMajor/SPLIT_border_principal_logDeriv_le_near_one`)

The target bounds `‖g(u)‖` below by `1/2` for `g(s) = (s - 1) ζ(s)`, Mathlib's
`LFunctionTrivChar₁ 1`, on the two short pieces `1 ≤ Re u ≤ 6/5`, `Im u = ± 3/2`.

The cut is the first order Euler Maclaurin formula at `N = 10`, Titchmarsh, The Theory of the
Riemann Zeta Function, section 2.1, the partial summation behind display 2.1.5 with lower limit `N` in place of `1`:
`ζ(s) = ∑_{n ≤ N} n^{-s} + N^{1-s}/(s - 1) - s ∫_N^∞ {x} x^{-s-1} dx` on `Re s > 0`, `s ≠ 1`.
Multiplied by `s - 1` it splits `g(u)` into the main part
`(u - 1) ∑_{n ≤ 10} n^{-u} + 10^{1-u}` and the error `u (u - 1) ∫_10^∞ {x} x^{-u-1} dx`.

* `riemannZeta_eq_euler_maclaurin`: the formula, a leaf, MEDIUM;
* `norm_integral_fract_le`: `‖∫_N^∞ {x} x^{-s-1} dx‖ ≤ N^{-σ}/σ`, a leaf, EASY, since
  `0 ≤ {x} < 1`;
* `norm_main_part_ge`: the main part has norm at least `1` on the pieces, a leaf, MEDIUM, a
  finite computation; mpmath on 401 points per piece gives the minimum `1.1479`.

Proved here: `‖u‖ ‖u - 1‖ ≤ 3` on the pieces and `10^{-σ}/σ ≤ 1/10` on `σ ≥ 1`, so the error is
at most `3/10`, and `1 - 3/10 ≥ 1/2`.  The twin `norm_LFunctionTrivChar₁_one_ge_near_one_of_leaves`
proves the target statement verbatim from the three leaves.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.SplitPrincipalLowerEM

open Real Complex MeasureTheory

private lemma cpow_ofReal_eq_exp (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = ((x ^ s.re : ℝ) : ℂ) *
      ((Real.cos (s.im * Real.log x) : ℂ) + (Real.sin (s.im * Real.log x) : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  have hsplit : (↑(Real.log x) : ℂ) * s
      = ((Real.log x * s.re : ℝ) : ℂ) + ((Real.log x * s.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.rpow_def_of_pos hx]
  congr 3 <;> ring

private lemma one_div_cpow_eq (n : ℕ) (hn : 1 ≤ n) (δ t : ℝ) :
    1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ)
      = (((n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (t * Real.log (n : ℝ)) : ℝ) : ℂ)
        - (((n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
  have hneg : -(⟨1 + δ, t⟩ : ℂ) = ⟨-(1 + δ), -t⟩ := by
    apply Complex.ext <;> simp
  rw [one_div, ← Complex.cpow_neg, hcast, hneg, cpow_ofReal_eq_exp (n : ℝ) hn0 ⟨-(1 + δ), -t⟩]
  change (((n : ℝ) ^ (-(1 + δ)) : ℝ) : ℂ) *
      (((Real.cos ((-t) * Real.log (n : ℝ)) : ℝ) : ℂ)
        + ((Real.sin ((-t) * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I)
    = (((n : ℝ) ^ (-(1 + δ)) * Real.cos (t * Real.log (n : ℝ)) : ℝ) : ℂ)
        - (((n : ℝ) ^ (-(1 + δ)) * Real.sin (t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I
  rw [show (-t) * Real.log (n : ℝ) = -(t * Real.log (n : ℝ)) from by ring, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma re_main_part (δ t : ℝ) :
    (((⟨1 + δ, t⟩ : ℂ) - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ))
      + (10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).re
    = δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (t * Real.log (n : ℝ)))
      + t * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (t * Real.log (n : ℝ)))
      + (10 : ℝ) ^ (-δ : ℝ) * Real.cos (t * Real.log 10) := by
  have hA : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ)).re
      = ∑ n ∈ Finset.Icc (1 : ℕ) 10,
          (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (t * Real.log (n : ℝ)) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun n hn => by
      rw [one_div_cpow_eq n (Finset.mem_Icc.mp hn).1 δ t]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero]
      ring)
  have hB : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ)).im
      = -∑ n ∈ Finset.Icc (1 : ℕ) 10,
          (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (t * Real.log (n : ℝ)) := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n hn => by
      rw [one_div_cpow_eq n (Finset.mem_Icc.mp hn).1 δ t]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, zero_sub]
      ring)
  have hT : ((10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).re
      = (10 : ℝ) ^ (-δ : ℝ) * Real.cos (t * Real.log 10) := by
    have h1 : (1 : ℂ) - (⟨1 + δ, t⟩ : ℂ) = ⟨-δ, -t⟩ := by
      apply Complex.ext <;> simp
    have hbase : (10 : ℂ) = ((10 : ℝ) : ℂ) := by norm_num
    rw [h1, hbase, cpow_ofReal_eq_exp 10 (by norm_num) ⟨-δ, -t⟩]
    change ((((10 : ℝ) ^ (-δ) : ℝ) : ℂ) *
        (((Real.cos ((-t) * Real.log (10 : ℝ)) : ℝ) : ℂ)
          + ((Real.sin ((-t) * Real.log (10 : ℝ)) : ℝ) : ℂ) * Complex.I)).re
      = (10 : ℝ) ^ (-δ) * Real.cos (t * Real.log 10)
    rw [show (-t) * Real.log (10 : ℝ) = -(t * Real.log 10) from by ring, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
    ring
  have hsub : (⟨1 + δ, t⟩ : ℂ) - 1 = ⟨δ, t⟩ := by
    apply Complex.ext <;> simp
  rw [Complex.add_re, hsub, Complex.mul_re, hA, hB, hT]
  simp only [Complex.ofReal_re, Complex.one_re, Complex.sub_re, Complex.re_ofNat]
  ring


private lemma im_main_part (δ t : ℝ) :
    (((⟨1 + δ, t⟩ : ℂ) - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ))
      + (10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).im
    = t * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (t * Real.log (n : ℝ)))
      - δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (t * Real.log (n : ℝ)))
      - (10 : ℝ) ^ (-δ : ℝ) * Real.sin (t * Real.log 10) := by
  have hA : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ)).re
      = ∑ n ∈ Finset.Icc (1 : ℕ) 10,
          (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (t * Real.log (n : ℝ)) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun n hn => by
      rw [one_div_cpow_eq n (Finset.mem_Icc.mp hn).1 δ t]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero]
      ring)
  have hB : (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ)).im
      = -∑ n ∈ Finset.Icc (1 : ℕ) 10,
          (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (t * Real.log (n : ℝ)) := by
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n hn => by
      rw [one_div_cpow_eq n (Finset.mem_Icc.mp hn).1 δ t]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, zero_sub]
      ring)
  have hT : ((10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).im
      = -(10 : ℝ) ^ (-δ : ℝ) * Real.sin (t * Real.log 10) := by
    have h1 : (1 : ℂ) - (⟨1 + δ, t⟩ : ℂ) = ⟨-δ, -t⟩ := by
      apply Complex.ext <;> simp
    have hbase : (10 : ℂ) = ((10 : ℝ) : ℂ) := by norm_num
    rw [h1, hbase, cpow_ofReal_eq_exp 10 (by norm_num) ⟨-δ, -t⟩]
    change ((((10 : ℝ) ^ (-δ) : ℝ) : ℂ) *
        (((Real.cos ((-t) * Real.log (10 : ℝ)) : ℝ) : ℂ)
          + ((Real.sin ((-t) * Real.log (10 : ℝ)) : ℝ) : ℂ) * Complex.I)).im
      = -(10 : ℝ) ^ (-δ) * Real.sin (t * Real.log 10)
    rw [show (-t) * Real.log (10 : ℝ) = -(t * Real.log 10) from by ring, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_add, mul_one]
    ring
  have hsub : (⟨1 + δ, t⟩ : ℂ) - 1 = ⟨δ, t⟩ := by
    apply Complex.ext <;> simp
  rw [Complex.add_im, hsub, Complex.mul_im, hA, hB, hT]
  simp only [Complex.one_im, Complex.sub_im, Complex.re_ofNat]
  ring


/-- `log 7` to 2e-9, from `log 7 = 3 log 2 - log (1 + 1/7)` and the log series at `-1/7`. -/
private lemma log_seven_bounds : (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < (1.945910150 : ℝ) := by
  have hx : |(-1 / 7 : ℝ)| < 1 := by norm_num
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1 / 7 : ℝ)) hx 13
  have hsum : (∑ i ∈ Finset.range 13, (-1 / 7 : ℝ) ^ (i + 1) / ((i : ℝ) + 1))
      = -(666034056728087 / 4987846255752360) := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  rw [show (1 : ℝ) - (-1 / 7) = 8 / 7 by norm_num] at h
  have h87 : Real.log (8 / 7) = 3 * Real.log 2 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h87] at h
  have hA : |-(666034056728087 / 4987846255752360) + (3 * Real.log 2 - Real.log 7)| ≤ 1 / 83047723206 := by
    refine h.trans ?_
    have habs : |(-1 / 7 : ℝ)| = 1 / 7 := by rw [abs_of_neg (by norm_num)]; norm_num
    rw [habs]
    norm_num
  have h1 := abs_le.1 hA
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  constructor <;> linarith [h1.1, h1.2, hl2a, hl2b]

private lemma sqrt_two_bounds : (1.4142135 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4142136 : ℝ) := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith [h, h0]

private lemma sqrt_three_bounds : (1.7320508 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ (1.7320509 : ℝ) := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith [h, h0]

/-- `cos` and `sin` of `3/2 log 2`: the shift `Real.pi / 3`. -/
private lemma cos_sin_theta_2 :
    (0.5064609 : ℝ) ≤ Real.cos (3 / 2 * Real.log 2) ∧ Real.cos (3 / 2 * Real.log 2) ≤ (0.5064613 : ℝ) ∧
    (0.8622627 : ℝ) ≤ Real.sin (3 / 2 * Real.log 2) ∧ Real.sin (3 / 2 * Real.log 2) ≤ (0.862263 : ℝ) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  have hsq := sqrt_three_bounds
  set e : ℝ := (Real.pi / 3) - 3 / 2 * Real.log 2 with he
  have he0 : (0.007476778 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.007476782 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 2 = (Real.pi / 3) - e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.003738391 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000000417969079183034483768 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.007476782 : ℝ) ^ 3 = 0.000000417969079183034483768 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000000052246134897879310471 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.003738391 : ℝ) ^ 3 = 0.000000052246134897879310471 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.007476708338486 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.007476782 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.00373838029231 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.003738391 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.000013975567268881 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.003738391 : ℝ) ^ 2 = 0.000013975567268881 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.0000139754872099318010451361 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.00373838029231 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.00373838029231 : ℝ) ^ 2 = 0.0000139754872099318010451361 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.999972048865462238 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.9999720490255801363979097278 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_lo : (0.5 : ℝ) * 0.999972048865462238 ≤ (1 / 2) * Real.cos e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hce_lo (by norm_num) (by positivity)
  have hT1_hi : (1 / 2) * Real.cos e ≤ (0.5 : ℝ) * 0.9999720490255801363979097278 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT2_lo : (0.8660254 : ℝ) * 0.007476708338486 ≤ (Real.sqrt 3 / 2) * Real.sin e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hse_lo (by norm_num) (by positivity)
  have hT2_hi : (Real.sqrt 3 / 2) * Real.sin e ≤ (0.86602545 : ℝ) * 0.007476782 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT3_lo : (0.8660254 : ℝ) * 0.999972048865462238 ≤ (Real.sqrt 3 / 2) * Real.cos e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hce_lo (by norm_num) (by positivity)
  have hT3_hi : (Real.sqrt 3 / 2) * Real.cos e ≤ (0.86602545 : ℝ) * 0.9999720490255801363979097278 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT4_lo : (0.5 : ℝ) * 0.007476708338486 ≤ (1 / 2) * Real.sin e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hse_lo (by norm_num) (by positivity)
  have hT4_hi : (1 / 2) * Real.sin e ≤ (0.5 : ℝ) * 0.007476782 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hcA : Real.cos (Real.pi / 3) = 1 / 2 := by rw [Real.cos_pi_div_three]
  have hsA : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := by rw [Real.sin_pi_div_three]
  have hcos_eq : Real.cos (3 / 2 * Real.log 2) = (1 / 2) * Real.cos e + (Real.sqrt 3 / 2) * Real.sin e := by
    rw [hth, Real.cos_sub, hcA, hsA]
  have hsin_eq : Real.sin (3 / 2 * Real.log 2) = (Real.sqrt 3 / 2) * Real.cos e - (1 / 2) * Real.sin e := by
    rw [hth, Real.sin_sub, hcA, hsA]
  rw [hcos_eq, hsin_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2_lo]
  · linarith [hT1_hi, hT2_hi]
  · linarith [hT3_lo, hT4_hi]
  · linarith [hT3_hi, hT4_lo]

/-- `cos` and `sin` of `3/2 log 3`: the shift `Real.pi / 2`. -/
private lemma cos_sin_theta_3 :
    (-0.0771223 : ℝ) ≤ Real.cos (3 / 2 * Real.log 3) ∧ Real.cos (3 / 2 * Real.log 3) ≤ (-0.0770455 : ℝ) ∧
    (0.9970259 : ℝ) ≤ Real.sin (3 / 2 * Real.log 3) ∧ Real.sin (3 / 2 * Real.log 3) ≤ (0.9970277 : ℝ) := by
  have hl3a := Real.log_three_gt_d9
  have hl3b := Real.log_three_lt_d9
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  
  set e : ℝ := 3 / 2 * Real.log 3 - (Real.pi / 2) with he
  have he0 : (0.077122104 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.077122108 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 3 = (Real.pi / 2) + e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.038561054 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000458708381110681070283712 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.077122108 : ℝ) ^ 3 = 0.000458708381110681070283712 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000057338547638835133785464 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.038561054 : ℝ) ^ 3 = 0.000057338547638835133785464 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.077045652603148 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.077122108 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.038551495575393 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.038561054 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.001486954885590916 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.038561054 : ℝ) ^ 2 = 0.001486954885590916 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.001486217811099546056147104449 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.038551495575393 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.038551495575393 : ℝ) ^ 2 = 0.001486217811099546056147104449 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.997026090228818168 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.997027564377800907887705791102 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1 : (0 : ℝ) * Real.cos e = 0 := by ring
  have hT2_lo : (1 : ℝ) * 0.077045652603148 ≤ (1) * Real.sin e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hse_lo (by norm_num) (by positivity)
  have hT2_hi : (1) * Real.sin e ≤ (1 : ℝ) * 0.077122108 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT3_lo : (1 : ℝ) * 0.997026090228818168 ≤ (1) * Real.cos e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hce_lo (by norm_num) (by positivity)
  have hT3_hi : (1) * Real.cos e ≤ (1 : ℝ) * 0.997027564377800907887705791102 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT4 : (0 : ℝ) * Real.sin e = 0 := by ring
  have hcA : Real.cos (Real.pi / 2) = 0 := by rw [Real.cos_pi_div_two]
  have hsA : Real.sin (Real.pi / 2) = 1 := by rw [Real.sin_pi_div_two]
  have hcos_eq' : Real.cos (3 / 2 * Real.log 3) = (0) * Real.cos e - (1) * Real.sin e := by
    rw [hth, Real.cos_add, hcA, hsA]
  have hsin_eq' : Real.sin (3 / 2 * Real.log 3) = (1) * Real.cos e + (0) * Real.sin e := by
    rw [hth, Real.sin_add, hcA, hsA]
  rw [hcos_eq', hsin_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1, hT2_hi]
  · linarith [hT1, hT2_lo]
  · linarith [hT3_lo, hT4]
  · linarith [hT3_hi, hT4]

/-- `cos` and `sin` of `3/2 log 4`: the shift `Real.pi - Real.pi / 3`. -/
private lemma cos_sin_theta_4 :
    (-0.4869946 : ℝ) ≤ Real.cos (3 / 2 * Real.log 4) ∧ Real.cos (3 / 2 * Real.log 4) ≤ (-0.4869938 : ℝ) ∧
    (0.8734049 : ℝ) ≤ Real.sin (3 / 2 * Real.log 4) ∧ Real.sin (3 / 2 * Real.log 4) ≤ (0.8734056 : ℝ) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  have hsq := sqrt_three_bounds
  set e : ℝ := (Real.pi - Real.pi / 3) - 3 / 2 * Real.log 4 with he
  have he0 : (0.014953558 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.014953563 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 4 = (Real.pi - Real.pi / 3) - e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.0074767815 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000003343751962637091824547 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.014953563 : ℝ) ^ 3 = 0.000003343751962637091824547 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000000417968995329636478068375 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.0074767815 : ℝ) ^ 3 = 0.000000417968995329636478068375 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.014953000708006 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.014953563 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.0074767093385 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.0074767815 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.00005590226159874225 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.0074767815 : ℝ) ^ 2 = 0.00005590226159874225 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.00005590118253241310758225 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.0074767093385 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.0074767093385 : ℝ) ^ 2 = 0.00005590118253241310758225 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.9998881954768025155 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.9998881976349351737848355 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-1 / 2) * Real.cos e = -((1 / 2) * Real.cos e) := by ring
  have hT1_plo : (0.5 : ℝ) * 0.9998881954768025155 ≤ (1 / 2) * Real.cos e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (1 / 2) * Real.cos e ≤ (0.5 : ℝ) * 0.9998881976349351737848355 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((0.5 : ℝ) * 0.9998881976349351737848355) ≤ (-1 / 2) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-1 / 2) * Real.cos e ≤ -((0.5 : ℝ) * 0.9998881954768025155) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2_lo : (0.8660254 : ℝ) * 0.014953000708006 ≤ (Real.sqrt 3 / 2) * Real.sin e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hse_lo (by norm_num) (by positivity)
  have hT2_hi : (Real.sqrt 3 / 2) * Real.sin e ≤ (0.86602545 : ℝ) * 0.014953563 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT3_lo : (0.8660254 : ℝ) * 0.9998881954768025155 ≤ (Real.sqrt 3 / 2) * Real.cos e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hce_lo (by norm_num) (by positivity)
  have hT3_hi : (Real.sqrt 3 / 2) * Real.cos e ≤ (0.86602545 : ℝ) * 0.9998881976349351737848355 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT4_eq : (-1 / 2) * Real.sin e = -((1 / 2) * Real.sin e) := by ring
  have hT4_plo : (0.5 : ℝ) * 0.014953000708006 ≤ (1 / 2) * Real.sin e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (1 / 2) * Real.sin e ≤ (0.5 : ℝ) * 0.014953563 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((0.5 : ℝ) * 0.014953563) ≤ (-1 / 2) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-1 / 2) * Real.sin e ≤ -((0.5 : ℝ) * 0.014953000708006) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi - Real.pi / 3) = -1 / 2 := by rw [Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hsA : Real.sin (Real.pi - Real.pi / 3) = Real.sqrt 3 / 2 := by rw [Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos_eq : Real.cos (3 / 2 * Real.log 4) = (-1 / 2) * Real.cos e + (Real.sqrt 3 / 2) * Real.sin e := by
    rw [hth, Real.cos_sub, hcA, hsA]
  have hsin_eq : Real.sin (3 / 2 * Real.log 4) = (Real.sqrt 3 / 2) * Real.cos e - (-1 / 2) * Real.sin e := by
    rw [hth, Real.sin_sub, hcA, hsA]
  rw [hcos_eq, hsin_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2_lo]
  · linarith [hT1_hi, hT2_hi]
  · linarith [hT3_lo, hT4_hi]
  · linarith [hT3_hi, hT4_lo]

/-- `cos` and `sin` of `3/2 log 5`: the shift `Real.pi - Real.pi / 4`. -/
private lemma cos_sin_theta_5 :
    (-0.7469051 : ℝ) ≤ Real.cos (3 / 2 * Real.log 5) ∧ Real.cos (3 / 2 * Real.log 5) ≤ (-0.7468814 : ℝ) ∧
    (0.6649332 : ℝ) ≤ Real.sin (3 / 2 * Real.log 5) ∧ Real.sin (3 / 2 * Real.log 5) ≤ (0.6649568 : ℝ) := by
  have hl5a := Real.log_five_gt_d9
  have hl5b := Real.log_five_lt_d9
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  have hsq := sqrt_two_bounds
  set e : ℝ := 3 / 2 * Real.log 5 - (Real.pi - Real.pi / 4) with he
  have he0 : (0.057962377 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.05796238 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 5 = (Real.pi - Real.pi / 4) + e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.02898119 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000194732585162763353272 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.05796238 : ℝ) ^ 3 = 0.000194732585162763353272 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000024341573145345419159 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.02898119 : ℝ) ^ 3 = 0.000024341573145345419159 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.057929921569139 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.05796238 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.028977131571142 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.02898119 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.0008399093738161 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.02898119 : ℝ) ^ 2 = 0.0008399093738161 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.000839674154091274433407184164 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.028977131571142 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.028977131571142 : ℝ) ^ 2 = 0.000839674154091274433407184164 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.9983201812523678 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.998320651691817451133185631672 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-(Real.sqrt 2 / 2)) * Real.cos e = -((Real.sqrt 2 / 2) * Real.cos e) := by ring
  have hT1_plo : (0.70710675 : ℝ) * 0.9983201812523678 ≤ (Real.sqrt 2 / 2) * Real.cos e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.70710675 : ℝ) ≤ Real.sqrt 2 / 2) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (Real.sqrt 2 / 2) * Real.cos e ≤ (0.7071068 : ℝ) * 0.998320651691817451133185631672 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 2 / 2 ≤ (0.7071068 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((0.7071068 : ℝ) * 0.998320651691817451133185631672) ≤ (-(Real.sqrt 2 / 2)) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-(Real.sqrt 2 / 2)) * Real.cos e ≤ -((0.70710675 : ℝ) * 0.9983201812523678) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2_lo : (0.70710675 : ℝ) * 0.057929921569139 ≤ (Real.sqrt 2 / 2) * Real.sin e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.70710675 : ℝ) ≤ Real.sqrt 2 / 2) hse_lo (by norm_num) (by positivity)
  have hT2_hi : (Real.sqrt 2 / 2) * Real.sin e ≤ (0.7071068 : ℝ) * 0.05796238 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 2 / 2 ≤ (0.7071068 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT3_lo : (0.70710675 : ℝ) * 0.9983201812523678 ≤ (Real.sqrt 2 / 2) * Real.cos e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.70710675 : ℝ) ≤ Real.sqrt 2 / 2) hce_lo (by norm_num) (by positivity)
  have hT3_hi : (Real.sqrt 2 / 2) * Real.cos e ≤ (0.7071068 : ℝ) * 0.998320651691817451133185631672 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 2 / 2 ≤ (0.7071068 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT4_eq : (-(Real.sqrt 2 / 2)) * Real.sin e = -((Real.sqrt 2 / 2) * Real.sin e) := by ring
  have hT4_plo : (0.70710675 : ℝ) * 0.057929921569139 ≤ (Real.sqrt 2 / 2) * Real.sin e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.70710675 : ℝ) ≤ Real.sqrt 2 / 2) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (Real.sqrt 2 / 2) * Real.sin e ≤ (0.7071068 : ℝ) * 0.05796238 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 2 / 2 ≤ (0.7071068 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((0.7071068 : ℝ) * 0.05796238) ≤ (-(Real.sqrt 2 / 2)) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-(Real.sqrt 2 / 2)) * Real.sin e ≤ -((0.70710675 : ℝ) * 0.057929921569139) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi - Real.pi / 4) = -(Real.sqrt 2 / 2) := by rw [Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsA : Real.sin (Real.pi - Real.pi / 4) = Real.sqrt 2 / 2 := by rw [Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos_eq' : Real.cos (3 / 2 * Real.log 5) = (-(Real.sqrt 2 / 2)) * Real.cos e - (Real.sqrt 2 / 2) * Real.sin e := by
    rw [hth, Real.cos_add, hcA, hsA]
  have hsin_eq' : Real.sin (3 / 2 * Real.log 5) = (Real.sqrt 2 / 2) * Real.cos e + (-(Real.sqrt 2 / 2)) * Real.sin e := by
    rw [hth, Real.sin_add, hcA, hsA]
  rw [hcos_eq', hsin_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2_hi]
  · linarith [hT1_hi, hT2_lo]
  · linarith [hT3_lo, hT4_lo]
  · linarith [hT3_hi, hT4_hi]

/-- `cos` and `sin` of `3/2 log 6`: the shift `Real.pi - Real.pi / 6`. -/
private lemma cos_sin_theta_6 :
    (-0.8987488 : ℝ) ≤ Real.cos (3 / 2 * Real.log 6) ∧ Real.cos (3 / 2 * Real.log 6) ≤ (-0.8987194 : ℝ) ∧
    (0.4384726 : ℝ) ≤ Real.sin (3 / 2 * Real.log 6) ∧ Real.sin (3 / 2 * Real.log 6) ≤ (0.4385222 : ℝ) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl3a := Real.log_three_gt_d9
  have hl3b := Real.log_three_lt_d9
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  have hsq := sqrt_three_bounds
  set e : ℝ := 3 / 2 * Real.log 6 - (Real.pi - Real.pi / 6) with he
  have he0 : (0.069645324 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.069645328 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 6 = (Real.pi - Real.pi / 6) + e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.034822664 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000337812693352811698327552 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.069645328 : ℝ) ^ 3 = 0.000337812693352811698327552 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000042226586669101462290944 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.034822664 : ℝ) ^ 3 = 0.000042226586669101462290944 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.069589021884441 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.069645328 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.034815624235555 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.034822664 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.001212617928056896 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.034822664 : ℝ) ^ 2 = 0.001212617928056896 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.001212127690911364678126158025 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.034815624235555 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.034815624235555 : ℝ) ^ 2 = 0.001212127690911364678126158025 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.997574764143886208 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.99757574461817727064374768395 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-(Real.sqrt 3 / 2)) * Real.cos e = -((Real.sqrt 3 / 2) * Real.cos e) := by ring
  have hT1_plo : (0.8660254 : ℝ) * 0.997574764143886208 ≤ (Real.sqrt 3 / 2) * Real.cos e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (Real.sqrt 3 / 2) * Real.cos e ≤ (0.86602545 : ℝ) * 0.99757574461817727064374768395 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((0.86602545 : ℝ) * 0.99757574461817727064374768395) ≤ (-(Real.sqrt 3 / 2)) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-(Real.sqrt 3 / 2)) * Real.cos e ≤ -((0.8660254 : ℝ) * 0.997574764143886208) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2_lo : (0.5 : ℝ) * 0.069589021884441 ≤ (1 / 2) * Real.sin e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hse_lo (by norm_num) (by positivity)
  have hT2_hi : (1 / 2) * Real.sin e ≤ (0.5 : ℝ) * 0.069645328 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT3_lo : (0.5 : ℝ) * 0.997574764143886208 ≤ (1 / 2) * Real.cos e := by
    refine mul_le_mul (by norm_num : (0.5 : ℝ) ≤ 1 / 2) hce_lo (by norm_num) (by positivity)
  have hT3_hi : (1 / 2) * Real.cos e ≤ (0.5 : ℝ) * 0.99757574461817727064374768395 := by
    refine mul_le_mul (by norm_num : 1 / 2 ≤ (0.5 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT4_eq : (-(Real.sqrt 3 / 2)) * Real.sin e = -((Real.sqrt 3 / 2) * Real.sin e) := by ring
  have hT4_plo : (0.8660254 : ℝ) * 0.069589021884441 ≤ (Real.sqrt 3 / 2) * Real.sin e := by
    refine mul_le_mul (by linarith [hsq.1] : (0.8660254 : ℝ) ≤ Real.sqrt 3 / 2) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (Real.sqrt 3 / 2) * Real.sin e ≤ (0.86602545 : ℝ) * 0.069645328 := by
    refine mul_le_mul (by linarith [hsq.2] : Real.sqrt 3 / 2 ≤ (0.86602545 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((0.86602545 : ℝ) * 0.069645328) ≤ (-(Real.sqrt 3 / 2)) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-(Real.sqrt 3 / 2)) * Real.sin e ≤ -((0.8660254 : ℝ) * 0.069589021884441) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi - Real.pi / 6) = -(Real.sqrt 3 / 2) := by rw [Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsA : Real.sin (Real.pi - Real.pi / 6) = 1 / 2 := by rw [Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos_eq' : Real.cos (3 / 2 * Real.log 6) = (-(Real.sqrt 3 / 2)) * Real.cos e - (1 / 2) * Real.sin e := by
    rw [hth, Real.cos_add, hcA, hsA]
  have hsin_eq' : Real.sin (3 / 2 * Real.log 6) = (1 / 2) * Real.cos e + (-(Real.sqrt 3 / 2)) * Real.sin e := by
    rw [hth, Real.sin_add, hcA, hsA]
  rw [hcos_eq', hsin_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2_hi]
  · linarith [hT1_hi, hT2_lo]
  · linarith [hT3_lo, hT4_lo]
  · linarith [hT3_hi, hT4_hi]

/-- `cos` and `sin` of `3/2 log 7`: the shift `Real.pi`. -/
private lemma cos_sin_theta_7 :
    (-0.9752988 : ℝ) ≤ Real.cos (3 / 2 * Real.log 7) ∧ Real.cos (3 / 2 * Real.log 7) ≤ (-0.9751961 : ℝ) ∧
    (0.2208858 : ℝ) ≤ Real.sin (3 / 2 * Real.log 7) ∧ Real.sin (3 / 2 * Real.log 7) ≤ (0.2227276 : ℝ) := by
  have hl7a := log_seven_bounds.1
  have hl7b := log_seven_bounds.2
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  
  set e : ℝ := (Real.pi) - 3 / 2 * Real.log 7 with he
  have he0 : (0.222727427 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.222727433 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 7 = (Real.pi) - e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.1113637165 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.011048953228584030839691737 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.222727433 : ℝ) ^ 3 = 0.011048953228584030839691737 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.001381119153573003854961467125 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.1113637165 : ℝ) ^ 3 = 0.001381119153573003854961467125 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.220885934795235 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.222727433 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.111133526974404 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.1113637165 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.01240187735269237225 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.1113637165 : ℝ) ^ 2 = 0.01240187735269237225 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.012350660817770581486471155216 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.111133526974404 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.111133526974404 : ℝ) ^ 2 = 0.012350660817770581486471155216 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.9751962452946152555 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.975298678364458837027057689568 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-1) * Real.cos e = -((1) * Real.cos e) := by ring
  have hT1_plo : (1 : ℝ) * 0.9751962452946152555 ≤ (1) * Real.cos e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (1) * Real.cos e ≤ (1 : ℝ) * 0.975298678364458837027057689568 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((1 : ℝ) * 0.975298678364458837027057689568) ≤ (-1) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-1) * Real.cos e ≤ -((1 : ℝ) * 0.9751962452946152555) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2 : (0 : ℝ) * Real.sin e = 0 := by ring
  have hT3 : (0 : ℝ) * Real.cos e = 0 := by ring
  have hT4_eq : (-1) * Real.sin e = -((1) * Real.sin e) := by ring
  have hT4_plo : (1 : ℝ) * 0.220885934795235 ≤ (1) * Real.sin e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (1) * Real.sin e ≤ (1 : ℝ) * 0.222727433 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((1 : ℝ) * 0.222727433) ≤ (-1) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-1) * Real.sin e ≤ -((1 : ℝ) * 0.220885934795235) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi) = -1 := by rw [Real.cos_pi]
  have hsA : Real.sin (Real.pi) = 0 := by rw [Real.sin_pi]
  have hcos_eq : Real.cos (3 / 2 * Real.log 7) = (-1) * Real.cos e + (0) * Real.sin e := by
    rw [hth, Real.cos_sub, hcA, hsA]
  have hsin_eq : Real.sin (3 / 2 * Real.log 7) = (0) * Real.cos e - (-1) * Real.sin e := by
    rw [hth, Real.sin_sub, hcA, hsA]
  rw [hcos_eq, hsin_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2]
  · linarith [hT1_hi, hT2]
  · linarith [hT3, hT4_hi]
  · linarith [hT3, hT4_lo]

/-- `cos` and `sin` of `3/2 log 8`: the shift `Real.pi`. -/
private lemma cos_sin_theta_8 :
    (-0.9997486 : ℝ) ≤ Real.cos (3 / 2 * Real.log 8) ∧ Real.cos (3 / 2 * Real.log 8) ≤ (-0.9997483 : ℝ) ∧
    (0.0224283 : ℝ) ≤ Real.sin (3 / 2 * Real.log 8) ∧ Real.sin (3 / 2 * Real.log 8) ≤ (0.0224305 : ℝ) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  
  set e : ℝ := (Real.pi) - 3 / 2 * Real.log 8 with he
  have he0 : (0.022430338 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.022430344 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 8 = (Real.pi) - e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.011215172 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.000011285162119219670147584 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.022430344 : ℝ) ^ 3 = 0.000011285162119219670147584 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000001410645264902458768448 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.011215172 : ℝ) ^ 3 = 0.000001410645264902458768448 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.022428457139646 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.022430344 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.011214933892455 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.011215172 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.000125780082989584 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.011215172 : ℝ) ^ 2 = 0.000125780082989584 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.000125774742212135857505927025 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.011214933892455 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.011214933892455 : ℝ) ^ 2 = 0.000125774742212135857505927025 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.999748439834020832 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.99974845051557572828498814595 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-1) * Real.cos e = -((1) * Real.cos e) := by ring
  have hT1_plo : (1 : ℝ) * 0.999748439834020832 ≤ (1) * Real.cos e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (1) * Real.cos e ≤ (1 : ℝ) * 0.99974845051557572828498814595 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((1 : ℝ) * 0.99974845051557572828498814595) ≤ (-1) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-1) * Real.cos e ≤ -((1 : ℝ) * 0.999748439834020832) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2 : (0 : ℝ) * Real.sin e = 0 := by ring
  have hT3 : (0 : ℝ) * Real.cos e = 0 := by ring
  have hT4_eq : (-1) * Real.sin e = -((1) * Real.sin e) := by ring
  have hT4_plo : (1 : ℝ) * 0.022428457139646 ≤ (1) * Real.sin e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (1) * Real.sin e ≤ (1 : ℝ) * 0.022430344 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((1 : ℝ) * 0.022430344) ≤ (-1) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-1) * Real.sin e ≤ -((1 : ℝ) * 0.022428457139646) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi) = -1 := by rw [Real.cos_pi]
  have hsA : Real.sin (Real.pi) = 0 := by rw [Real.sin_pi]
  have hcos_eq : Real.cos (3 / 2 * Real.log 8) = (-1) * Real.cos e + (0) * Real.sin e := by
    rw [hth, Real.cos_sub, hcA, hsA]
  have hsin_eq : Real.sin (3 / 2 * Real.log 8) = (0) * Real.cos e - (-1) * Real.sin e := by
    rw [hth, Real.sin_sub, hcA, hsA]
  rw [hcos_eq, hsin_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2]
  · linarith [hT1_hi, hT2]
  · linarith [hT3, hT4_hi]
  · linarith [hT3, hT4_lo]

/-- `cos` and `sin` of `3/2 log 9`: the shift `Real.pi`. -/
private lemma cos_sin_theta_9 :
    (-0.9881281 : ℝ) ≤ Real.cos (3 / 2 * Real.log 9) ∧ Real.cos (3 / 2 * Real.log 9) ≤ (-0.9881042 : ℝ) ∧
    (-0.1542444 : ℝ) ≤ Real.sin (3 / 2 * Real.log 9) ∧ Real.sin (3 / 2 * Real.log 9) ≤ (-0.1536324 : ℝ) := by
  have hl3a := Real.log_three_gt_d9
  have hl3b := Real.log_three_lt_d9
  have hl9 : Real.log 9 = 2 * Real.log 3 := by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  
  set e : ℝ := 3 / 2 * Real.log 9 - (Real.pi) with he
  have he0 : (0.15424421 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.154244214 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 9 = (Real.pi) + e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.077122107 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.003669666906137781396472344 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.154244214 : ℝ) ^ 3 = 0.003669666906137781396472344 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.000458708363267222674559043 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.077122107 : ℝ) ^ 3 = 0.000458708363267222674559043 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.153632598848977 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.154244214 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.077045653606122 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.077122107 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.005947819388119449 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.077122107 : ℝ) ^ 2 = 0.005947819388119449 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.005936032739594539942715878884 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.077045653606122 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.077045653606122 : ℝ) ^ 2 = 0.005936032739594539942715878884 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.988104361223761102 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.988127934520810920114568242232 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-1) * Real.cos e = -((1) * Real.cos e) := by ring
  have hT1_plo : (1 : ℝ) * 0.988104361223761102 ≤ (1) * Real.cos e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (1) * Real.cos e ≤ (1 : ℝ) * 0.988127934520810920114568242232 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((1 : ℝ) * 0.988127934520810920114568242232) ≤ (-1) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-1) * Real.cos e ≤ -((1 : ℝ) * 0.988104361223761102) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2 : (0 : ℝ) * Real.sin e = 0 := by ring
  have hT3 : (0 : ℝ) * Real.cos e = 0 := by ring
  have hT4_eq : (-1) * Real.sin e = -((1) * Real.sin e) := by ring
  have hT4_plo : (1 : ℝ) * 0.153632598848977 ≤ (1) * Real.sin e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (1) * Real.sin e ≤ (1 : ℝ) * 0.154244214 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((1 : ℝ) * 0.154244214) ≤ (-1) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-1) * Real.sin e ≤ -((1 : ℝ) * 0.153632598848977) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi) = -1 := by rw [Real.cos_pi]
  have hsA : Real.sin (Real.pi) = 0 := by rw [Real.sin_pi]
  have hcos_eq' : Real.cos (3 / 2 * Real.log 9) = (-1) * Real.cos e - (0) * Real.sin e := by
    rw [hth, Real.cos_add, hcA, hsA]
  have hsin_eq' : Real.sin (3 / 2 * Real.log 9) = (0) * Real.cos e + (-1) * Real.sin e := by
    rw [hth, Real.sin_add, hcA, hsA]
  rw [hcos_eq', hsin_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2]
  · linarith [hT1_hi, hT2]
  · linarith [hT3, hT4_lo]
  · linarith [hT3, hT4_hi]

/-- `cos` and `sin` of `3/2 log 10`: the shift `Real.pi`. -/
private lemma cos_sin_theta_10 :
    (-0.9516347 : ℝ) ≤ Real.cos (3 / 2 * Real.log 10) ∧ Real.cos (3 / 2 * Real.log 10) ≤ (-0.9512389 : ℝ) ∧
    (-0.3122851 : ℝ) ≤ Real.sin (3 / 2 * Real.log 10) ∧ Real.sin (3 / 2 * Real.log 10) ≤ (-0.3072091 : ℝ) := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl5a := Real.log_five_gt_d9
  have hl5b := Real.log_five_lt_d9
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hpia := Real.pi_gt_d20
  have hpib := Real.pi_lt_d20
  
  set e : ℝ := 3 / 2 * Real.log 10 - (Real.pi) with he
  have he0 : (0.312284984 : ℝ) ≤ e := by rw [he]; linarith
  have he1 : e ≤ (0.312284988 : ℝ) := by rw [he]; linarith
  have hth : 3 / 2 * Real.log 10 = (Real.pi) + e := by rw [he]; ring
  have hepos : (0 : ℝ) ≤ e := by linarith
  have he2pos : (0 : ℝ) ≤ e / 2 := by linarith
  have h2le : e / 2 ≤ (0.156142494 : ℝ) := by linarith
  have hcube : e ^ 3 ≤ (0.030454629658960095807118272 : ℝ) := by
    have h := pow_le_pow_left₀ hepos he1 3
    have h2 : (0.312284988 : ℝ) ^ 3 = 0.030454629658960095807118272 := by norm_num
    linarith [h, h2]
  have hcube2 : (e / 2) ^ 3 ≤ (0.003806828707370011975889784 : ℝ) := by
    have h := pow_le_pow_left₀ he2pos h2le 3
    have h2 : (0.156142494 : ℝ) ^ 3 = 0.003806828707370011975889784 := by norm_num
    linarith [h, h2]
  have hse_lo : (0.307209212390173 : ℝ) ≤ Real.sin e := by
    have h := Real.sin_ge_sub_cube hepos
    nlinarith [h, he0, hcube]
  have hse_hi : Real.sin e ≤ (0.312284988 : ℝ) := by
    have h := Real.sin_le hepos
    linarith
  have hs2_lo : (0.155508020548771 : ℝ) ≤ Real.sin (e / 2) := by
    have h := Real.sin_ge_sub_cube he2pos
    nlinarith [h, he0, hcube2]
  have hs2_hi : Real.sin (e / 2) ≤ (0.156142494 : ℝ) := by
    have h := Real.sin_le he2pos
    linarith
  have hs2pos : (0 : ℝ) ≤ Real.sin (e / 2) := le_trans (by norm_num) hs2_lo
  have hs2sq_hi : Real.sin (e / 2) ^ 2 ≤ (0.024380478432540036 : ℝ) := by
    have h := pow_le_pow_left₀ hs2pos hs2_hi 2
    have h2 : (0.156142494 : ℝ) ^ 2 = 0.024380478432540036 := by norm_num
    linarith [h, h2]
  have hs2sq_lo : (0.024182744454996983587989610441 : ℝ) ≤ Real.sin (e / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ (0.155508020548771 : ℝ) by norm_num) hs2_lo 2
    have h2 : (0.155508020548771 : ℝ) ^ 2 = 0.024182744454996983587989610441 := by norm_num
    linarith [h, h2]
  have hce : Real.cos e = 1 - 2 * Real.sin (e / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (e / 2)
    have h2 : 2 * (e / 2) = e := by ring
    rw [h2] at h1
    have h3 := Real.cos_sq' (e / 2)
    linarith [h1, h3]
  have hce_lo : (0.951239043134919928 : ℝ) ≤ Real.cos e := by rw [hce]; linarith [hs2sq_hi]
  have hce_hi : Real.cos e ≤ (0.951634511090006032824020779118 : ℝ) := by rw [hce]; linarith [hs2sq_lo]
  have hT1_eq : (-1) * Real.cos e = -((1) * Real.cos e) := by ring
  have hT1_plo : (1 : ℝ) * 0.951239043134919928 ≤ (1) * Real.cos e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hce_lo (by norm_num) (by positivity)
  have hT1_phi : (1) * Real.cos e ≤ (1 : ℝ) * 0.951634511090006032824020779118 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hce_hi (by positivity) (by norm_num)
  have hT1_lo : -((1 : ℝ) * 0.951634511090006032824020779118) ≤ (-1) * Real.cos e := by rw [hT1_eq]; linarith [hT1_phi]
  have hT1_hi : (-1) * Real.cos e ≤ -((1 : ℝ) * 0.951239043134919928) := by rw [hT1_eq]; linarith [hT1_plo]
  have hT2 : (0 : ℝ) * Real.sin e = 0 := by ring
  have hT3 : (0 : ℝ) * Real.cos e = 0 := by ring
  have hT4_eq : (-1) * Real.sin e = -((1) * Real.sin e) := by ring
  have hT4_plo : (1 : ℝ) * 0.307209212390173 ≤ (1) * Real.sin e := by
    refine mul_le_mul (by norm_num : (1 : ℝ) ≤ 1) hse_lo (by norm_num) (by positivity)
  have hT4_phi : (1) * Real.sin e ≤ (1 : ℝ) * 0.312284988 := by
    refine mul_le_mul (by norm_num : 1 ≤ (1 : ℝ)) hse_hi (by positivity) (by norm_num)
  have hT4_lo : -((1 : ℝ) * 0.312284988) ≤ (-1) * Real.sin e := by rw [hT4_eq]; linarith [hT4_phi]
  have hT4_hi : (-1) * Real.sin e ≤ -((1 : ℝ) * 0.307209212390173) := by rw [hT4_eq]; linarith [hT4_plo]
  have hcA : Real.cos (Real.pi) = -1 := by rw [Real.cos_pi]
  have hsA : Real.sin (Real.pi) = 0 := by rw [Real.sin_pi]
  have hcos_eq' : Real.cos (3 / 2 * Real.log 10) = (-1) * Real.cos e - (0) * Real.sin e := by
    rw [hth, Real.cos_add, hcA, hsA]
  have hsin_eq' : Real.sin (3 / 2 * Real.log 10) = (0) * Real.cos e + (-1) * Real.sin e := by
    rw [hth, Real.sin_add, hcA, hsA]
  rw [hcos_eq', hsin_eq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hT1_lo, hT2]
  · linarith [hT1_hi, hT2]
  · linarith [hT3, hT4_lo]
  · linarith [hT3, hT4_hi]


/-- The `n = 4` Taylor bound for `exp (-y)` (`Real.exp_bound`). -/
private lemma exp_neg_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + (5 / 96) * y ^ 4 ∧
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 - (5 / 96) * y ^ 4 ≤ Real.exp (-y) := by
  have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  have e1 : (∑ m ∈ Finset.range 4, (-y) ^ m / (m.factorial : ℝ)) = 1 - y + y ^ 2 / 2 - y ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have e2 : y ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * ((4 : ℕ) : ℝ))) = (5 / 96) * y ^ 4 := by
    push_cast
    ring
  rw [e1, e2] at h
  constructor <;> linarith [abs_le.1 h]

/-- `n = 2`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_2 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) ≤ (2 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (2 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.5 : ℝ) + δ * (-0.34652191134718378975) + δ ^ 2 * (0.1201107649) + δ ^ 3 * (-0.02775119186092866666)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hu0 : (0 : ℝ) ≤ δ * (0.69315) := by linarith [h0]
  have hu1 : δ * (0.69315) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (0.69314) := by linarith [h0]
  have hl1 : δ * (0.69314) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (0.69315))) ≤ Real.exp (-(δ * Real.log 2)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b])
  have hm2 : Real.exp (-(δ * Real.log 2)) ≤ Real.exp (-(δ * (0.69314))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (2 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 2) * Real.exp (-(δ * Real.log 2)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 3`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_3 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) ≤ (3 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (3 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) := by
  have hl3a : (1.09861 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3b : Real.log 3 ≤ (1.09862 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hu0 : (0 : ℝ) ≤ δ * (1.09862) := by linarith [h0]
  have hu1 : δ * (1.09862) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (1.09861) := by linarith [h0]
  have hl1 : δ * (1.09861) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (1.09862))) ≤ Real.exp (-(δ * Real.log 3)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl3a, hl3b])
  have hm2 : Real.exp (-(δ * Real.log 3)) ≤ Real.exp (-(δ * (1.09861))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl3a, hl3b])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (3 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 3) * Real.exp (-(δ * Real.log 3)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 4`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_4 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) ≤ (4 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (4 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl4 : Real.log 4 = 2 * Real.log 2 := Real.log_four_eq
  have hu0 : (0 : ℝ) ≤ δ * (1.3863) := by linarith [h0]
  have hu1 : δ * (1.3863) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (1.38628) := by linarith [h0]
  have hl1 : δ * (1.38628) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (1.3863))) ≤ Real.exp (-(δ * Real.log 4)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl4])
  have hm2 : Real.exp (-(δ * Real.log 4)) ≤ Real.exp (-(δ * (1.38628))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl4])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (4 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 4) * Real.exp (-(δ * Real.log 4)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 5`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_5 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) ≤ (5 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (5 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) := by
  have hl5a : (1.60943 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hl5b : Real.log 5 ≤ (1.60944 : ℝ) := by linarith [Real.log_five_lt_d9]
  have hu0 : (0 : ℝ) ≤ δ * (1.60944) := by linarith [h0]
  have hu1 : δ * (1.60944) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (1.60943) := by linarith [h0]
  have hl1 : δ * (1.60943) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (1.60944))) ≤ Real.exp (-(δ * Real.log 5)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl5a, hl5b])
  have hm2 : Real.exp (-(δ * Real.log 5)) ≤ Real.exp (-(δ * (1.60943))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl5a, hl5b])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (5 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 5) * Real.exp (-(δ * Real.log 5)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 6`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_6 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) ≤ (6 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (6 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3a : (1.09861 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3b : Real.log 3 ≤ (1.09862 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hu0 : (0 : ℝ) ≤ δ * (1.79177) := by linarith [h0]
  have hu1 : δ * (1.79177) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (1.79175) := by linarith [h0]
  have hl1 : δ * (1.79175) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (1.79177))) ≤ Real.exp (-(δ * Real.log 6)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl3a, hl3b, hl6])
  have hm2 : Real.exp (-(δ * Real.log 6)) ≤ Real.exp (-(δ * (1.79175))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl3a, hl3b, hl6])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (6 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 6) * Real.exp (-(δ * Real.log 6)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 7`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_7 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) ≤ (7 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (7 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) := by
  have hl7a : (1.94591 : ℝ) ≤ Real.log 7 := by linarith [log_seven_bounds.1]
  have hl7b : Real.log 7 ≤ (1.94592 : ℝ) := by linarith [log_seven_bounds.2]
  have hu0 : (0 : ℝ) ≤ δ * (1.94592) := by linarith [h0]
  have hu1 : δ * (1.94592) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (1.94591) := by linarith [h0]
  have hl1 : δ * (1.94591) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (1.94592))) ≤ Real.exp (-(δ * Real.log 7)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl7a, hl7b])
  have hm2 : Real.exp (-(δ * Real.log 7)) ≤ Real.exp (-(δ * (1.94591))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl7a, hl7b])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (7 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 7) * Real.exp (-(δ * Real.log 7)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 8`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_8 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.125 : ℝ) + δ * (-0.26090510141690790894) + δ ^ 2 * (0.27025701890625) + δ ^ 3 * (-0.1873286526548671875)) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (8 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hu0 : (0 : ℝ) ≤ δ * (2.07945) := by linarith [h0]
  have hu1 : δ * (2.07945) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (2.07942) := by linarith [h0]
  have hl1 : δ * (2.07942) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (2.07945))) ≤ Real.exp (-(δ * Real.log 8)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl8])
  have hm2 : Real.exp (-(δ * Real.log 8)) ≤ Real.exp (-(δ * (2.07942))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl8])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (8 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 8) * Real.exp (-(δ * Real.log 8)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 9`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_9 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.11111111111111111111 : ℝ) + δ * (-0.24521686421806230366) + δ ^ 2 * (0.26821464542222222222) + δ ^ 3 * (-0.19644398250250785186)) ≤ (9 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (9 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) := by
  have hl3a : (1.09861 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3b : Real.log 3 ≤ (1.09862 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hl9 : Real.log 9 = 2 * Real.log 3 := by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hu0 : (0 : ℝ) ≤ δ * (2.19724) := by linarith [h0]
  have hu1 : δ * (2.19724) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (2.19722) := by linarith [h0]
  have hl1 : δ * (2.19722) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (2.19724))) ≤ Real.exp (-(δ * Real.log 9)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl3a, hl3b, hl9])
  have hm2 : Real.exp (-(δ * Real.log 9)) ≤ Real.exp (-(δ * (2.19722))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl3a, hl3b, hl9])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (9 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 9) * Real.exp (-(δ * Real.log 9)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]

/-- `n = 10`: `n^{-(1+δ)}` in `δ ∈ [0, 1/5]`. -/
private lemma pow_box_10 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.1 : ℝ) + δ * (-0.23143026513312415023) + δ ^ 2 * (0.265096035405) + δ ^ 3 * (-0.20346916005439965)) ≤ (10 : ℝ) ^ (-(1 + δ) : ℝ) ∧
      (10 : ℝ) ^ (-(1 + δ) : ℝ) ≤ ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl5a : (1.60943 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hl5b : Real.log 5 ≤ (1.60944 : ℝ) := by linarith [Real.log_five_lt_d9]
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hu0 : (0 : ℝ) ≤ δ * (2.30259) := by linarith [h0]
  have hu1 : δ * (2.30259) ≤ 1 := by linarith [h1]
  have hl0 : (0 : ℝ) ≤ δ * (2.30257) := by linarith [h0]
  have hl1 : δ * (2.30257) ≤ 1 := by linarith [h1]
  have hexpU := exp_neg_poly hu0 hu1
  have hexpL := exp_neg_poly hl0 hl1
  have hm1 : Real.exp (-(δ * (2.30259))) ≤ Real.exp (-(δ * Real.log 10)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl5a, hl5b, hl10])
  have hm2 : Real.exp (-(δ * Real.log 10)) ≤ Real.exp (-(δ * (2.30257))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl5a, hl5b, hl10])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (10 : ℝ) ^ (-(1 + δ) : ℝ) = (1 / 10) * Real.exp (-(δ * Real.log 10)) := by
    rw [show (-(1 + δ) : ℝ) = -1 + -δ by ring, Real.rpow_add (by norm_num),
      Real.rpow_neg_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hexpU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hexpL.1
    nlinarith [h2, h0, h1]





/-- Re term `1`: exactly `δ`. -/
private lemma re_term_1 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    (δ : ℝ) ≤ (1 : ℝ) ^ (-(1 + δ) : ℝ) *
      (δ * Real.cos (3 / 2 * Real.log 1) + 3 / 2 * Real.sin (3 / 2 * Real.log 1)) := by
  simp only [Real.log_one, Real.cos_zero, Real.sin_zero, mul_zero, add_zero,
    Real.one_rpow, one_mul]
  exact le_of_eq (by ring)

/-- Re term `2` (bracket positive). -/
private lemma re_term_2 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627)) ≤ (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2)) := by
  have hb := cos_sin_theta_2
  have hp := pow_box_2 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (0.5064609) + 3 / 2 * (0.8622627) := by nlinarith [h0, h1]
  have hbrac : δ * (0.5064609) + 3 / 2 * (0.8622627) ≤ δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2) := le_trans hblo hbrac
  have s1 : ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627)) ≤ ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2)) ≤ (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 2) + 3 / 2 * Real.sin (3 / 2 * Real.log 2)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `3` (bracket positive). -/
private lemma re_term_3 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259)) ≤ (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3)) := by
  have hb := cos_sin_theta_3
  have hp := pow_box_3 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (-0.0771223) + 3 / 2 * (0.9970259) := by nlinarith [h0, h1]
  have hbrac : δ * (-0.0771223) + 3 / 2 * (0.9970259) ≤ δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3) := le_trans hblo hbrac
  have s1 : ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259)) ≤ ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3)) ≤ (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 3) + 3 / 2 * Real.sin (3 / 2 * Real.log 3)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `4` (bracket positive). -/
private lemma re_term_4 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049)) ≤ (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4)) := by
  have hb := cos_sin_theta_4
  have hp := pow_box_4 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (-0.4869946) + 3 / 2 * (0.8734049) := by nlinarith [h0, h1]
  have hbrac : δ * (-0.4869946) + 3 / 2 * (0.8734049) ≤ δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4) := le_trans hblo hbrac
  have s1 : ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049)) ≤ ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4)) ≤ (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 4) + 3 / 2 * Real.sin (3 / 2 * Real.log 4)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `5` (bracket positive). -/
private lemma re_term_5 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332)) ≤ (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5)) := by
  have hb := cos_sin_theta_5
  have hp := pow_box_5 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (-0.7469051) + 3 / 2 * (0.6649332) := by nlinarith [h0, h1]
  have hbrac : δ * (-0.7469051) + 3 / 2 * (0.6649332) ≤ δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5) := le_trans hblo hbrac
  have s1 : ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332)) ≤ ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5)) ≤ (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 5) + 3 / 2 * Real.sin (3 / 2 * Real.log 5)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `6` (bracket positive). -/
private lemma re_term_6 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726)) ≤ (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6)) := by
  have hb := cos_sin_theta_6
  have hp := pow_box_6 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (-0.8987488) + 3 / 2 * (0.4384726) := by nlinarith [h0, h1]
  have hbrac : δ * (-0.8987488) + 3 / 2 * (0.4384726) ≤ δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6) := le_trans hblo hbrac
  have s1 : ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726)) ≤ ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6)) ≤ (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 6) + 3 / 2 * Real.sin (3 / 2 * Real.log 6)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `7` (bracket positive). -/
private lemma re_term_7 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858)) ≤ (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7)) := by
  have hb := cos_sin_theta_7
  have hp := pow_box_7 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ δ * (-0.9752988) + 3 / 2 * (0.2208858) := by nlinarith [h0, h1]
  have hbrac : δ * (-0.9752988) + 3 / 2 * (0.2208858) ≤ δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7) := by nlinarith [hb.1, hb.2.2.1, h0]
  have hsgn : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7) := le_trans hblo hbrac
  have s1 : ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858)) ≤ ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7)) ≤ (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 7) + 3 / 2 * Real.sin (3 / 2 * Real.log 7)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Re term `9` (bracket negative). -/
private lemma re_term_9 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444)) ≤ (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9)) := by
  have hb := cos_sin_theta_9
  have hp := pow_box_9 δ h0 h1
  have hpos : (0 : ℝ) < (9 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481) := le_trans (le_of_lt hpos) hp.2
  have hbhi : δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.2, h0]
  have hbrac : δ * (-0.9881281) + 3 / 2 * (-0.1542444) ≤ δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9) := by nlinarith [hb.2.1, hb.2.2.2, h0]
  have hsgn : δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9) ≤ (0 : ℝ) := hbhi
  have s1 : ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444)) ≤ ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9)) ≤ (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 9) + 3 / 2 * Real.sin (3 / 2 * Real.log 9)) :=
    mul_le_mul_of_nonpos_right hp.2 hsgn
  linarith [s1, s2]

/-- Re term `10` (bracket negative). -/
private lemma re_term_10 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851)) ≤ (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10)) := by
  have hb := cos_sin_theta_10
  have hp := pow_box_10 δ h0 h1
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666) := le_trans (le_of_lt hpos) hp.2
  have hbhi : δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.2, h0]
  have hbrac : δ * (-0.9516347) + 3 / 2 * (-0.3122851) ≤ δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10) := by nlinarith [hb.2.1, hb.2.2.2, h0]
  have hsgn : δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10) ≤ (0 : ℝ) := hbhi
  have s1 : ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851)) ≤ ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10)) ≤ (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 10) + 3 / 2 * Real.sin (3 / 2 * Real.log 10)) :=
    mul_le_mul_of_nonpos_right hp.2 hsgn
  linarith [s1, s2]


/-- Re term `n = 8`: the bracket changes sign on `[0, 1/5]`, so only a crude constant. -/
private lemma re_term_8 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    (-(0.021) : ℝ) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) *
      (δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8)) := by
  have hb := cos_sin_theta_8
  have hp := pow_box_8 δ h0 h1
  have h0m : (0 : ℝ) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hm1 : (8 : ℝ) ^ (-(1 + δ) : ℝ) ≤ 0.125 := by nlinarith [hp.2, h0, h1]
  have hblo : (-0.167 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8) := by
    nlinarith [hb.1, hb.2.2.1, h0, h1]
  by_cases hB : (0 : ℝ) ≤ δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8)
  · have : (0 : ℝ) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) *
        (δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8)) :=
      mul_nonneg h0m hB
    linarith
  · have hstep : (0.125 : ℝ) * (δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8))
        ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log 8) + 3 / 2 * Real.sin (3 / 2 * Real.log 8)) :=
      mul_le_mul_of_nonpos_right hm1 (not_le.1 hB).le
    nlinarith [hstep, hblo]


/-- `10^{-δ}` on `δ ∈ [0, 1/5]`. -/
private lemma ten_box (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) ≤ (10 : ℝ) ^ (-δ : ℝ) ∧ (10 : ℝ) ^ (-δ : ℝ) ≤ ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) := by
  have hl2a : (0.69314 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2b : Real.log 2 ≤ (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl5a : (1.60943 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hl5b : Real.log 5 ≤ (1.60944 : ℝ) := by linarith [Real.log_five_lt_d9]
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hl0 : (0 : ℝ) ≤ δ * (2.30257) := by linarith
  have hl1 : δ * (2.30257) ≤ 1 := by linarith
  have hu0 : (0 : ℝ) ≤ δ * (2.30259) := by linarith
  have hu1 : δ * (2.30259) ≤ 1 := by linarith
  have hL := exp_neg_poly hl0 hl1
  have hU := exp_neg_poly hu0 hu1
  have hm1 : Real.exp (-(δ * (2.30259))) ≤ Real.exp (-(δ * Real.log 10)) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl5a, hl5b, hl10])
  have hm2 : Real.exp (-(δ * Real.log 10)) ≤ Real.exp (-(δ * (2.30257))) :=
    Real.exp_le_exp.mpr (by nlinarith [h0, hl2a, hl2b, hl5a, hl5b, hl10])
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hrw : (10 : ℝ) ^ (-δ : ℝ) = Real.exp (-(δ * Real.log 10)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    ring
  rw [hrw]
  constructor
  · have h2 := le_trans hU.2 hm1
    nlinarith [h2, h0, h1, hd3]
  · have h2 := le_trans hm2 hL.1
    nlinarith [h2, h0, h1]

/-- Im term `n = 1`: exactly `3/2`. -/
private lemma im_term_1 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    (3 / 2 : ℝ) ≤ (1 : ℝ) ^ (-(1 + δ) : ℝ) *
      (3 / 2 * Real.cos (3 / 2 * Real.log 1) - δ * Real.sin (3 / 2 * Real.log 1)) := by
  simp only [Real.log_one, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
  norm_num

/-- Im term `2` (bracket positive). -/
private lemma im_term_2 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263)) ≤ (2 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2)) := by
  have hb := cos_sin_theta_2
  have hp := pow_box_2 δ h0 h1
  have hpl : (0 : ℝ) ≤ (0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625) := by nlinarith [h0, h1]
  have hblo : (0 : ℝ) ≤ 3 / 2 * (0.5064609) - δ * (0.862263) := by nlinarith [h0, h1]
  have hbrac : 3 / 2 * (0.5064609) - δ * (0.862263) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2) := by nlinarith [hb.1, hb.2.2.2, h0]
  have hsgn : (0 : ℝ) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2) := le_trans hblo hbrac
  have s1 : ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263)) ≤ ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2)) := mul_le_mul_of_nonneg_left hbrac hpl
  have s2 : ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2)) ≤ (2 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 2) - δ * Real.sin (3 / 2 * Real.log 2)) :=
    mul_le_mul_of_nonneg_right hp.1 hsgn
  linarith [s1, s2]

/-- Im term `3` (bracket negative). -/
private lemma im_term_3 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277)) ≤ (3 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3)) := by
  have hb := cos_sin_theta_3
  have hp := pow_box_3 δ h0 h1
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.0771223) - δ * (0.9970277) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277)) ≤ ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3)) ≤ (3 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 3) - δ * Real.sin (3 / 2 * Real.log 3)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `4` (bracket negative). -/
private lemma im_term_4 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056)) ≤ (4 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4)) := by
  have hb := cos_sin_theta_4
  have hp := pow_box_4 δ h0 h1
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.4869946) - δ * (0.8734056) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056)) ≤ ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4)) ≤ (4 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 4) - δ * Real.sin (3 / 2 * Real.log 4)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `5` (bracket negative). -/
private lemma im_term_5 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568)) ≤ (5 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5)) := by
  have hb := cos_sin_theta_5
  have hp := pow_box_5 δ h0 h1
  have hpos : (0 : ℝ) < (5 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.7469051) - δ * (0.6649568) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568)) ≤ ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5)) ≤ (5 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 5) - δ * Real.sin (3 / 2 * Real.log 5)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `6` (bracket negative). -/
private lemma im_term_6 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222)) ≤ (6 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6)) := by
  have hb := cos_sin_theta_6
  have hp := pow_box_6 δ h0 h1
  have hpos : (0 : ℝ) < (6 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.8987488) - δ * (0.4385222) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222)) ≤ ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6)) ≤ (6 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 6) - δ * Real.sin (3 / 2 * Real.log 6)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `7` (bracket negative). -/
private lemma im_term_7 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276)) ≤ (7 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7)) := by
  have hb := cos_sin_theta_7
  have hp := pow_box_7 δ h0 h1
  have hpos : (0 : ℝ) < (7 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.9752988) - δ * (0.2227276) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276)) ≤ ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7)) ≤ (7 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 7) - δ * Real.sin (3 / 2 * Real.log 7)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `8` (bracket negative). -/
private lemma im_term_8 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305)) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8)) := by
  have hb := cos_sin_theta_8
  have hp := pow_box_8 δ h0 h1
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.9997486) - δ * (0.0224305) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305)) ≤ ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8)) ≤ (8 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 8) - δ * Real.sin (3 / 2 * Real.log 8)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `9` (bracket negative). -/
private lemma im_term_9 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324)) ≤ (9 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9)) := by
  have hb := cos_sin_theta_9
  have hp := pow_box_9 δ h0 h1
  have hpos : (0 : ℝ) < (9 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.9881281) - δ * (-0.1536324) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324)) ≤ ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9)) ≤ (9 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 9) - δ * Real.sin (3 / 2 * Real.log 9)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im term `10` (bracket negative). -/
private lemma im_term_10 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091)) ≤ (10 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10)) := by
  have hb := cos_sin_theta_10
  have hp := pow_box_10 δ h0 h1
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-(1 + δ) : ℝ) := by positivity
  have hphi : (0 : ℝ) ≤ (0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666) := le_trans (le_of_lt hpos) hp.2
  have hbhi : (3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10)) ≤ (0 : ℝ) := by nlinarith [hb.2.1, hb.2.2.1, h0, h1]
  have hbrac : 3 / 2 * (-0.9516347) - δ * (-0.3072091) ≤ 3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10) := by nlinarith [hb.1, hb.2.2.2, h0]
  have s1 : ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091)) ≤ ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10)) := mul_le_mul_of_nonneg_left hbrac hphi
  have s2 : ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10)) ≤ (10 : ℝ) ^ (-(1 + δ) : ℝ) * (3 / 2 * Real.cos (3 / 2 * Real.log 10) - δ * Real.sin (3 / 2 * Real.log 10)) :=
    mul_le_mul_of_nonpos_right hp.2 hbhi
  linarith [s1, s2]

/-- Im: the `10^{-δ}` term, positive because `sin (3/2 log 10) < 0`. -/
private lemma im_ten (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209) ≤ (10 : ℝ) ^ (-δ : ℝ) * (-Real.sin (3 / 2 * Real.log 10)) := by
  have ht := ten_box δ h0 h1
  have hb := cos_sin_theta_10
  have htlo : (0 : ℝ) ≤ (1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965) := by nlinarith [h0, h1]
  have hsin : (0.307209 : ℝ) ≤ -Real.sin (3 / 2 * Real.log 10) := by linarith [hb.2.2.2]
  have s1 : ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209) ≤ ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (-Real.sin (3 / 2 * Real.log 10)) :=
    mul_le_mul_of_nonneg_left hsin htlo
  have s2 : ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (-Real.sin (3 / 2 * Real.log 10)) ≤ (10 : ℝ) ^ (-δ : ℝ) * (-Real.sin (3 / 2 * Real.log 10)) :=
    mul_le_mul_of_nonneg_right ht.1 (by linarith [hsin])
  linarith [s1, s2]


/-- Grouping: `Re` part as a single sum. -/
private lemma main_part_group_re (δ : ℝ) :
    δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10,
        (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (3 / 2 * Real.log (n : ℝ)))
      + (3 / 2) * (∑ n ∈ Finset.Icc (1 : ℕ) 10,
        (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (3 / 2 * Real.log (n : ℝ)))
    = ∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) *
        (δ * Real.cos (3 / 2 * Real.log (n : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (n : ℝ))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)

/-- Grouping: `Im` part as a single sum. -/
private lemma main_part_group_im (δ : ℝ) :
    (3 / 2) * (∑ n ∈ Finset.Icc (1 : ℕ) 10,
        (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (3 / 2 * Real.log (n : ℝ)))
      - δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10,
        (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (3 / 2 * Real.log (n : ℝ)))
    = ∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) *
        ((3 / 2) * Real.cos (3 / 2 * Real.log (n : ℝ)) - δ * Real.sin (3 / 2 * Real.log (n : ℝ))) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)


/-- Re side: `3/4 <= delta * Sum cos + 3/2 * Sum sin + 10^{-δ} cos (3/2 log 10)`. -/
private lemma re_main_ge (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    (3 / 4 : ℝ) ≤
      δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (3 / 2 * Real.log (n : ℝ)))
      + (3 / 2) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (3 / 2 * Real.log (n : ℝ)))
      + (10 : ℝ) ^ (-δ : ℝ) * Real.cos (3 / 2 * Real.log 10) := by
  rw [main_part_group_re]
  have hexp : (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) *
      (δ * Real.cos (3 / 2 * Real.log (n : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (n : ℝ))))
      = (1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (9 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (9 : ℝ))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (10 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (10 : ℝ))) := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hexp]
  have ht := ten_box δ h0 h1
  have hbx := cos_sin_theta_10
  have hten : ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347) ≤ (10 : ℝ) ^ (-δ : ℝ) * Real.cos (3 / 2 * Real.log 10) := by
    have hphi : (0 : ℝ) ≤ (1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666) :=
      le_trans (le_of_lt (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-δ : ℝ))) ht.2
    have hc : Real.cos (3 / 2 * Real.log 10) ≤ 0 := by linarith [hbx.2.1]
    have h1' : ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * Real.cos (3 / 2 * Real.log 10) ≤
        (10 : ℝ) ^ (-δ : ℝ) * Real.cos (3 / 2 * Real.log 10) :=
      mul_le_mul_of_nonpos_right ht.2 hc
    have h2' : ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347) ≤ ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * Real.cos (3 / 2 * Real.log 10) :=
      mul_le_mul_of_nonneg_left hbx.1 hphi
    linarith [h1', h2']
  have hd2 : δ ^ 2 ≤ (1 / 25 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 2
    have h2 : ((1 : ℝ) / 5) ^ 2 = 1 / 25 := by norm_num
    linarith [h, h2]
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hd4 : δ ^ 4 ≤ (1 / 625 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 4
    have h2 : ((1 : ℝ) / 5) ^ 4 = 1 / 625 := by norm_num
    linarith [h, h2]
  have hd5 : δ ^ 5 ≤ (1 / 3125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 5
    have h2 : ((1 : ℝ) / 5) ^ 5 = 1 / 3125 := by norm_num
    linarith [h, h2]
  have hid : ((0.7839827289285714285590554705 : ℝ) + δ ^ 1 * (0.7441910198287605699314679035) + δ ^ 2 * (-0.152397748059281367082592651) + δ ^ 3 * (0.1969886748290587676462165225) + δ ^ 4 * (0.85192435695877775365412489)) = (((((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851))) + ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347)) := by ring
  have hQ : (3 / 4 : ℝ) ≤ ((0.7839827289285714285590554705 : ℝ) + δ ^ 1 * (0.7441910198287605699314679035) + δ ^ 2 * (-0.152397748059281367082592651) + δ ^ 3 * (0.1969886748290587676462165225) + δ ^ 4 * (0.85192435695877775365412489)) := by
    nlinarith [h0, h1, hd2, hd3, hd4, hd5]
  have hsum : (((((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851))) + ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347)) ≤ (((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (9 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (10 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (10 : ℝ)))) + (10 : ℝ) ^ (-δ : ℝ) * Real.cos (3 / 2 * Real.log 10)) := by
    have a2 : ((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) ≤ ((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) := add_le_add (re_term_1 δ h0 h1) (re_term_2 δ h0 h1)
    have a3 : (((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) ≤ (((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) := add_le_add a2 (re_term_3 δ h0 h1)
    have a4 : ((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) ≤ ((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) := add_le_add a3 (re_term_4 δ h0 h1)
    have a5 : (((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) ≤ (((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) := add_le_add a4 (re_term_5 δ h0 h1)
    have a6 : ((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) ≤ ((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) := add_le_add a5 (re_term_6 δ h0 h1)
    have a7 : (((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) ≤ (((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) := add_le_add a6 (re_term_7 δ h0 h1)
    have a8 : ((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) ≤ ((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ)))) := add_le_add a7 (re_term_8 δ h0 h1)
    have a9 : (((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) ≤ (((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (9 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (9 : ℝ)))) := add_le_add a8 (re_term_9 δ h0 h1)
    have a10 : ((((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851))) ≤ ((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (9 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (10 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (10 : ℝ)))) := add_le_add a9 (re_term_10 δ h0 h1)
    have a11 : (((((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851))) + ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347)) ≤ (((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (1 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (2 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (3 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (4 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (5 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (6 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (7 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (8 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (9 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * (δ * Real.cos (3 / 2 * Real.log (10 : ℝ)) + (3 / 2) * Real.sin (3 / 2 * Real.log (10 : ℝ)))) + (10 : ℝ) ^ (-δ : ℝ) * Real.cos (3 / 2 * Real.log 10)) := add_le_add a10 (hten)
    exact a11
  calc (3 / 4 : ℝ) ≤ ((0.7839827289285714285590554705 : ℝ) + δ ^ 1 * (0.7441910198287605699314679035) + δ ^ 2 * (-0.152397748059281367082592651) + δ ^ 3 * (0.1969886748290587676462165225) + δ ^ 4 * (0.85192435695877775365412489)) := hQ
    _ = (((((((((((δ : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (δ * (0.5064609) + 3 / 2 * (0.8622627))) + ((0.33333333333333333333 : ℝ) + δ * (-0.36640899537422001527) + δ ^ 2 * (0.20116098406666666666) + δ ^ 3 * (-0.07366649343844044445)) * (δ * (-0.0771223) + 3 / 2 * (0.9970259))) + ((0.25 : ℝ) + δ * (-0.34695973142396361835) + δ ^ 2 * (0.24022846125) + δ ^ 3 * (-0.111009571943625)) * (δ * (-0.4869946) + 3 / 2 * (0.8734049))) + ((0.2 : ℝ) + δ * (-0.32244713659472704095) + δ ^ 2 * (0.25902971136) + δ ^ 3 * (-0.1389642595504128)) * (δ * (-0.7469051) + 3 / 2 * (0.6649332))) + ((0.16666666666666666666 : ℝ) + δ * (-0.29934409189434604329) + δ ^ 2 * (0.26753664440833333333) + δ ^ 3 * (-0.15978804445050647223)) * (δ * (-0.8987488) + 3 / 2 * (0.4384726))) + ((0.14285714285714285714 : ℝ) + δ * (-0.27884204611596059935) + δ ^ 2 * (0.27047176045714285714) + δ ^ 3 * (-0.17543880270292114286)) * (δ * (-0.9752988) + 3 / 2 * (0.2208858))) + (-(0.021) : ℝ)) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (δ * (-0.9881281) + 3 / 2 * (-0.1542444))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (δ * (-0.9516347) + 3 / 2 * (-0.3122851))) + ((1 : ℝ) + δ * (-2.29085775560177671653) + δ ^ 2 * (2.65091430245) + δ ^ 3 * (-2.03463858179743216666)) * (-0.9516347)) := hid
    _ ≤ _ := hsum


/-- Im side, `3/4 <= 3/2 Sum cos - delta Sum sin + 10^{-δ} (-sin (3/2 log 10))`. -/
private lemma im_main_ge' (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 5) :
    (3 / 4 : ℝ) ≤
      (3 / 2) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.cos (3 / 2 * Real.log (n : ℝ)))
      - δ * (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) * Real.sin (3 / 2 * Real.log (n : ℝ)))
      + (10 : ℝ) ^ (-δ : ℝ) * (-Real.sin (3 / 2 * Real.log 10)) := by
  rw [main_part_group_im]
  have hexp : (∑ n ∈ Finset.Icc (1 : ℕ) 10, (n : ℝ) ^ (-(1 + δ) : ℝ) *
      ((3 / 2) * Real.cos (3 / 2 * Real.log (n : ℝ)) - δ * Real.sin (3 / 2 * Real.log (n : ℝ))))
      = (1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (9 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (9 : ℝ))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (10 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (10 : ℝ))) := by
    norm_num [Finset.sum_Icc_succ_top]
  rw [hexp]
  have hd2 : δ ^ 2 ≤ (1 / 25 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 2
    have h2 : ((1 : ℝ) / 5) ^ 2 = 1 / 25 := by norm_num
    linarith [h, h2]
  have hd3 : δ ^ 3 ≤ (1 / 125 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 3
    have h2 : ((1 : ℝ) / 5) ^ 3 = 1 / 125 := by norm_num
    linarith [h, h2]
  have hd4 : δ ^ 4 ≤ (1 / 625 : ℝ) := by
    have h := pow_le_pow_left₀ h0 h1 4
    have h2 : ((1 : ℝ) / 5) ^ 4 = 1 / 625 := by norm_num
    linarith [h, h2]
  have hid : ((0.813233135833333333304443695 : ℝ) + δ ^ 1 * (0.3888398879068614893888180995) + δ ^ 2 * (-0.250589090739786006513820926) + δ ^ 3 * (0.186544930436176296249426872) + δ ^ 4 * (0.307390210787036891474552713)) = (((((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091))) + ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209)) := by ring_nf
  have hQ : (3 / 4 : ℝ) ≤ ((0.813233135833333333304443695 : ℝ) + δ ^ 1 * (0.3888398879068614893888180995) + δ ^ 2 * (-0.250589090739786006513820926) + δ ^ 3 * (0.186544930436176296249426872) + δ ^ 4 * (0.307390210787036891474552713)) := by
    nlinarith [h0, h1, hd2, hd3, hd4]
  have hsum : (((((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091))) + ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209)) ≤ (((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (9 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (10 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (10 : ℝ)))) + (10 : ℝ) ^ (-δ : ℝ) * (-Real.sin (3 / 2 * Real.log 10))) := by
    have a2 : ((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) ≤ ((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) := add_le_add (im_term_1 δ h0 h1) (im_term_2 δ h0 h1)
    have a3 : (((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) ≤ (((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) := add_le_add a2 (im_term_3 δ h0 h1)
    have a4 : ((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) ≤ ((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) := add_le_add a3 (im_term_4 δ h0 h1)
    have a5 : (((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) ≤ (((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) := add_le_add a4 (im_term_5 δ h0 h1)
    have a6 : ((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) ≤ ((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) := add_le_add a5 (im_term_6 δ h0 h1)
    have a7 : (((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) ≤ (((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) := add_le_add a6 (im_term_7 δ h0 h1)
    have a8 : ((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) ≤ ((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ)))) := add_le_add a7 (im_term_8 δ h0 h1)
    have a9 : (((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) ≤ (((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (9 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (9 : ℝ)))) := add_le_add a8 (im_term_9 δ h0 h1)
    have a10 : ((((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091))) ≤ ((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (9 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (10 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (10 : ℝ)))) := add_le_add a9 (im_term_10 δ h0 h1)
    have a11 : (((((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091))) + ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209)) ≤ (((((((((((1 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (1 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (1 : ℝ))) + (2 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (2 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (2 : ℝ)))) + (3 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (3 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (3 : ℝ)))) + (4 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (4 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (4 : ℝ)))) + (5 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (5 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (5 : ℝ)))) + (6 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (6 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (6 : ℝ)))) + (7 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (7 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (7 : ℝ)))) + (8 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (8 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (8 : ℝ)))) + (9 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (9 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (9 : ℝ)))) + (10 : ℝ) ^ (-(1 + δ) : ℝ) * ((3 / 2) * Real.cos (3 / 2 * Real.log (10 : ℝ)) - δ * Real.sin (3 / 2 * Real.log (10 : ℝ)))) + (10 : ℝ) ^ (-δ : ℝ) * (-Real.sin (3 / 2 * Real.log 10))) := add_le_add a10 (im_ten δ h0 h1)
    exact a11
  calc (3 / 4 : ℝ) ≤ ((0.813233135833333333304443695 : ℝ) + δ ^ 1 * (0.3888398879068614893888180995) + δ ^ 2 * (-0.250589090739786006513820926) + δ ^ 3 * (0.186544930436176296249426872) + δ ^ 4 * (0.307390210787036891474552713)) := hQ
    _ = (((((((((((3 / 2 : ℝ) + ((0.5 : ℝ) + δ * (-0.3466230914279954523) + δ ^ 2 * (0.120114230625) + δ ^ 3 * (-0.02775239298590625)) * (3 / 2 * (0.5064609) - δ * (0.862263))) + ((0.33333333333333333334 : ℝ) + δ * (-0.36600101199232874869) + δ ^ 2 * (0.20115732201666666667) + δ ^ 3 * (-0.07366448184691005555)) * (3 / 2 * (-0.0771223) - δ * (0.9970277))) + ((0.25 : ℝ) + δ * (-0.34618529077747031807) + δ ^ 2 * (0.2402215298) + δ ^ 3 * (-0.11100476744371466666)) * (3 / 2 * (-0.4869946) - δ * (0.8734056))) + ((0.2 : ℝ) + δ * (-0.32132687730156939977) + δ ^ 2 * (0.25902649249) + δ ^ 3 * (-0.13896166926939356666)) * (3 / 2 * (-0.7469051) - δ * (0.6649568))) + ((0.16666666666666666667 : ℝ) + δ * (-0.29790927339606111083) + δ ^ 2 * (0.267530671875) + δ ^ 3 * (-0.15978269377734375)) * (3 / 2 * (-0.8987488) - δ * (0.4385222))) + ((0.14285714285714285715 : ℝ) + δ * (-0.27713368571349872124) + δ ^ 2 * (0.27046898057857142858) + δ ^ 3 * (-0.17543609799921597619)) * (3 / 2 * (-0.9752988) - δ * (0.2227276))) + ((0.125 : ℝ) + δ * (-0.25895370478047174263) + δ ^ 2 * (0.270249221025) + δ ^ 3 * (-0.1873205450612685)) * (3 / 2 * (-0.9997486) - δ * (0.0224305))) + ((0.11111111111111111112 : ℝ) + δ * (-0.24305650840353110414) + δ ^ 2 * (0.26820976268888888889) + δ ^ 3 * (-0.19643861825842681481)) * (3 / 2 * (-0.9881281) - δ * (-0.1536324))) + ((0.1 : ℝ) + δ * (-0.22908577556017767165) + δ ^ 2 * (0.265091430245) + δ ^ 3 * (-0.20346385817974321666)) * (3 / 2 * (-0.9516347) - δ * (-0.3072091))) + ((1 : ℝ) + δ * (-2.31430265133124150226) + δ ^ 2 * (2.65096035405) + δ ^ 3 * (-2.0346916005439965)) * (0.307209)) := hid
    _ ≤ _ := hsum


/-- The leaf statement, from the two halves. -/
private lemma leaf_proof (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    1 ≤ ‖(u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) + (10 : ℂ) ^ (1 - u)‖ := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, u.re = 1 + δ := ⟨u.re - 1, by ring⟩
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 / 5 := by linarith
  have hfin : ∀ (t : ℝ), u.im = t → (3 / 4 : ℝ) ≤
      ((⟨1 + δ, t⟩ - 1 : ℂ) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ))
        + (10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).re ∧
      ((3 / 4 : ℝ) ≤ ((⟨1 + δ, t⟩ - 1 : ℂ) *
          (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ))
          + (10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).im ∨
        ((⟨1 + δ, t⟩ - 1 : ℂ) *
          (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ (⟨1 + δ, t⟩ : ℂ))
          + (10 : ℂ) ^ (1 - (⟨1 + δ, t⟩ : ℂ))).im ≤ -(3 / 4)) := by
    intro t ht
    have hRe := re_main_part δ t
    have hIm := im_main_part δ t
    rcases him with him3 | him3
    · rw [him3] at ht
      have ht' : t = 3 / 2 := ht.symm
      subst ht'
      constructor
      · rw [hRe]; exact re_main_ge δ hδ0 hδ1
      · left
        rw [hIm]; linarith [im_main_ge' δ hδ0 hδ1]
    · rw [him3] at ht
      have ht' : t = -(3 / 2) := ht.symm
      subst ht'
      constructor
      · rw [hRe]
        simp only [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg, Finset.sum_neg_distrib, mul_one]
        linarith [re_main_ge δ hδ0 hδ1]
      · right
        rw [hIm]
        simp only [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg, Finset.sum_neg_distrib, mul_one]
        linarith [im_main_ge' δ hδ0 hδ1]
  have hu : u = ⟨1 + δ, u.im⟩ := by
    apply Complex.ext <;> simp [hδ]
  have := hfin u.im rfl
  rw [← hu] at this
  have hsq : (1 : ℝ) ≤ ‖(u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u)
      + (10 : ℂ) ^ (1 - u)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases this with ⟨ha, hb | hb⟩ <;> nlinarith [ha, hb]
  nlinarith [norm_nonneg ((u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u)
      + (10 : ℂ) ^ (1 - u)), hsq]


/-- LEAF: the first order Euler Maclaurin formula for `ζ`, Titchmarsh, The Theory of the Riemann
Zeta Function, section 2.1, the derivation of display 2.1.5 with lower limit `N` in place of `1`, valid on `Re s > 0`, `s ≠ 1`, for every
`N ≥ 1`; proved on `Re s > 1` by partial summation and extended by analytic continuation.
MEDIUM. -/
theorem riemannZeta_eq_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.Icc (1 : ℕ) N, 1 / (n : ℂ) ^ s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hre : (-(s + 1) : ℂ).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  -- the pure power integral
  have hP : ∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1)) = (N : ℂ) ^ (-s) / s := by
    rw [integral_Ioi_cpow_of_lt hre hNr]
    have e : (-(s + 1) + 1 : ℂ) = -s := by ring
    rw [e, neg_div_neg_eq]
    simp
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt hre hNr
  -- the first Bernoulli function is `1/2 - {x}`
  have hpt : ∀ x : ℝ, (⌊x⌋ + 1 / 2 - x : ℂ) = 1 / 2 - ((Int.fract x : ℝ) : ℂ) := by
    intro x
    have hR : ((⌊x⌋ : ℝ) + 1 / 2 - x) = 1 / 2 - Int.fract x := by
      have h := Int.floor_add_fract x
      linarith
    calc (⌊x⌋ + 1 / 2 - x : ℂ) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by push_cast; ring
      _ = ((1 / 2 - Int.fract x : ℝ) : ℂ) := by rw [hR]
      _ = 1 / 2 - ((Int.fract x : ℝ) : ℂ) := by push_cast; ring
  -- integrability of the fractional part integrand
  have hZ := integrableOn_of_Zeta0_fun (N := N) hNpos hs
  have hFint : IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
    have hsub : IntegrableOn
        (fun x : ℝ => (1 / 2 : ℂ) * (x : ℂ) ^ (-(s + 1)) -
          (⌊x⌋ + 1 / 2 - x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
      (hint.const_mul (1 / 2 : ℂ)).sub hZ
    refine IntegrableOn.congr_fun hsub (fun x _ => ?_) measurableSet_Ioi
    rw [hpt x, sub_mul]
    ring
  -- splitting the integral
  have hsplit : ∫ x in Set.Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x : ℂ) * (x : ℂ) ^ (-(s + 1))
      = (1 / 2 : ℂ) * (∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1))) -
        ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    have h1 : (∫ x in Set.Ioi (N : ℝ), (1 / 2 : ℂ) * (x : ℂ) ^ (-(s + 1)) -
          ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) =
        (1 / 2 : ℂ) * (∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1))) -
          ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [integral_sub (hint.const_mul _) hFint, integral_const_mul]
    rw [← h1]
    apply integral_congr_ae
    filter_upwards with x
    rw [hpt x, sub_mul]
  -- the main computation on the integral
  have hJ : s * ∫ x in Set.Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x : ℂ) * (x : ℂ) ^ (-(s + 1))
      = (N : ℂ) ^ (-s) / 2 -
        s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [hsplit, mul_sub]
    have key2 : s * ((1 / 2 : ℂ) * ∫ x in Set.Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1))) =
        (N : ℂ) ^ (-s) / 2 := by
      rw [hP]
      field_simp
    rw [key2]
  -- the finite sum
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.Icc (1 : ℕ) N, 1 / (n : ℂ) ^ s := by
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (1 : ℂ) / (((0 : ℕ)) : ℂ) ^ s = 0 := by
      have hz : (((0 : ℕ)) : ℂ) = 0 := by norm_num
      rw [hz, Complex.zero_cpow hs0, div_zero]
    rw [hset, Finset.sum_insert (by simp), h0, zero_add]
  have hexp : (-(N : ℂ) ^ (1 - s)) / (1 - s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [show (1 - s : ℂ) = -(s - 1) from by ring]
    exact neg_div_neg_eq _ _
  rw [← Zeta0EqZeta hNpos hs hs1, riemannZeta0_apply, hsum,
    show (-s - 1 : ℂ) = -(s + 1) from by ring, hJ, hexp]
  ring

/-- LEAF: the tail integral of the Euler Maclaurin formula is at most `N^{-σ}/σ` in norm, since
`0 ≤ {x} < 1` and `∫_N^∞ x^{-σ-1} dx = N^{-σ}/σ`, Titchmarsh section 2.1.  EASY. -/
theorem norm_integral_fract_le (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
      (N : ℝ) ^ (-s.re) / s.re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : -s.re - 1 < -1 := by linarith
  refine (norm_integral_le_integral_norm _).trans ?_
  have hg : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha hN0
  have hmono : ∫ x in Set.Ioi (N : ℝ), ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
      ∫ x in Set.Ioi (N : ℝ), x ^ (-s.re - 1) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) hg ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx0 : (0 : ℝ) < x := lt_trans hN0 hx
    simp only
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Real.norm_of_nonneg (Int.fract_nonneg x)]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one x).le
  refine hmono.trans (le_of_eq ?_)
  rw [integral_Ioi_rpow_of_lt ha hN0]
  have : -s.re - 1 + 1 = -s.re := by ring
  rw [this, neg_div, div_neg, neg_neg]

/-- LEAF: the main part `(u - 1) ∑_{n ≤ 10} n^{-u} + 10^{1-u}` of `(u - 1) ζ(u)` has norm at least
`1` on the two pieces `1 ≤ Re u ≤ 6/5`, `Im u = ± 3/2`; a finite computation with ten terms,
by interval arithmetic on the segments.  mpmath gives the minimum `1.1479`.  MEDIUM. -/
theorem norm_main_part_ge (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    1 ≤ ‖(u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) + (10 : ℂ) ^ (1 - u)‖ :=
  leaf_proof u h1 h2 him

/-- `‖u‖ ‖u - 1‖ ≤ 3` on the two pieces.  Proved. -/
theorem norm_mul_norm_sub_one_le (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) : ‖u‖ * ‖u - 1‖ ≤ 3 := by
  have hsq : u.im ^ 2 = 9 / 4 := by rcases him with h | h <;> rw [h] <;> norm_num
  have ha : ‖u‖ ^ 2 ≤ 37 / 10 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have hb : ‖u - 1‖ ^ 2 ≤ 23 / 10 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]; nlinarith
  have hp : (‖u‖ * ‖u - 1‖) ^ 2 ≤ 9 := by
    rw [mul_pow]
    calc ‖u‖ ^ 2 * ‖u - 1‖ ^ 2 ≤ 37 / 10 * (23 / 10) :=
          mul_le_mul ha hb (sq_nonneg _) (by norm_num)
      _ ≤ 9 := by norm_num
  nlinarith [norm_nonneg u, norm_nonneg (u - 1), mul_nonneg (norm_nonneg u) (norm_nonneg (u - 1))]

/-- `10^{-σ}/σ ≤ 1/10` on `σ ≥ 1`.  Proved. -/
theorem ten_rpow_neg_div_le {σ : ℝ} (hσ : 1 ≤ σ) : (10 : ℝ) ^ (-σ) / σ ≤ 1 / 10 := by
  have h1 : (10 : ℝ) ^ (-σ) ≤ (10 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (10 : ℝ) ^ (-1 : ℝ) = 1 / 10 := by rw [Real.rpow_neg_one]; norm_num
  have hpos : 0 ≤ (10 : ℝ) ^ (-σ) := by positivity
  rw [div_le_iff₀ (by linarith)]
  rw [h2] at h1
  linarith

/-- The target `SplitPrincipalNearOne.norm_LFunctionTrivChar₁_one_ge_near_one`, verbatim, from
the three leaves: `‖g(u)‖ ≥ 1 - 3 · (1/10) ≥ 1/2`. -/
theorem norm_LFunctionTrivChar₁_one_ge_near_one_of_leaves (u : ℂ) (h1 : 1 ≤ u.re)
    (h2 : u.re ≤ 6 / 5) (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 u‖ := by
  have hu1 : u ≠ 1 := by
    intro h; rw [h] at him; norm_num at him
  have hv : DirichletCharacter.LFunctionTrivChar₁ 1 u =
      (u - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) u :=
    Function.update_of_ne hu1 _ _
  rw [hv, DirichletCharacter.LFunction_modOne_eq,
    riemannZeta_eq_euler_maclaurin 10 (by norm_num) (by linarith) hu1]
  set I := ∫ x in Set.Ioi ((10 : ℕ) : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-u - 1) with hI
  have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hexp : (u - 1) * ((∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
      ((10 : ℕ) : ℂ) ^ (1 - u) / (u - 1) - u * I) =
      ((u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) + (10 : ℂ) ^ (1 - u)) -
        (u * (u - 1)) * I := by
    push_cast
    field_simp
  rw [hexp]
  have hM := norm_main_part_ge u h1 h2 him
  have hE : ‖(u * (u - 1)) * I‖ ≤ 3 / 10 := by
    rw [norm_mul, norm_mul]
    have a := norm_mul_norm_sub_one_le u h1 h2 him
    have b := norm_integral_fract_le 10 (by norm_num) (s := u) (by linarith)
    have c := ten_rpow_neg_div_le h1
    push_cast at b
    have hIb : ‖I‖ ≤ 1 / 10 := b.trans c
    calc ‖u‖ * ‖u - 1‖ * ‖I‖ ≤ 3 * (1 / 10) :=
          mul_le_mul a hIb (norm_nonneg _) (by norm_num)
      _ = 3 / 10 := by norm_num
  have := norm_sub_norm_le ((u - 1) * (∑ n ∈ Finset.Icc (1 : ℕ) 10, 1 / (n : ℂ) ^ u) +
    (10 : ℂ) ^ (1 - u)) ((u * (u - 1)) * I)
  linarith

end LeanLab.HelfgottMajor.SplitPrincipalLowerEM
