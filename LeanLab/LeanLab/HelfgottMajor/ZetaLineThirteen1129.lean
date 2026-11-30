import LeanLab.HelfgottMajor.ZetaLineEMN1129

/-!
# The critical line range `(13, 27/2]`

Burst fable-20261129 S3, step zetaline-p3. Source: Gram 1903 as cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56, by the Euler Maclaurin formula started at `N = 3` with two
Bernoulli terms, `ZetaLineEMN1129.riemannZeta_eq_EM4N`.

* PROVED `zeta_line_EM4_three_trig_gt_thirteen_27_2`, `zeta_line_EM4_three_main_gt_thirteen_27_2`:
  the finite inequality on the range, through the real part minus the imaginary part of the
  main term.
* PROVED `riemannZeta_critical_line_ne_zero_thirteen_27_2`: for `13 < t ≤ 27/2`,
  `ζ(1/2 + it) ≠ 0`.

No open step in this file. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLineThirteen1129
open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 2000000 in
/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite computation on
the range `(13, 27/2]` of the critical line, in polar form, for the Euler Maclaurin formula
started at `N = 3` with two Bernoulli terms. Proof: the real part minus the imaginary part of
the main term `M` is `1 + sin(t log 2 + π/4) + 3^{-1/2}((cr - ci) cos(t log 3) +
(cr + ci) sin(t log 3))` with `c(s) = cr + i ci`. On the range `sin(t log 2 + π/4) ≥ -0.72`,
`sin(t log 3) ≥ √2/2`, `cos(t log 3) ≥ -√2/2`, `cr ≥ 1/2 ≥ ci ≥ 0.238`, so the bracket is at
least `√2 ci`, the difference is at least `0.47` and `|M| ≥ 0.47/√2 > 0.30`, the remainder
bound. mpmath screen on 401 points: `(Re M - Im M)/√2` at least 0.429, bound at most 0.298. -/
theorem zeta_line_EM4_three_trig_gt_thirteen_27_2 {t : ℝ} (ht0 : 13 < t) (ht : t ≤ 27 / 2) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) +
        (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I) *
          (1 / 2 + 3 / ((1 / 2 + t * I : ℂ) - 1) + (1 / 2 + t * I : ℂ) / 36 -
            (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) /
              19440)‖ := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hs
  have hre : s.re = 1 / 2 := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : t ^ 2 ≤ 729 / 4 := by nlinarith
  have ht2' : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : t ^ 3 ≤ 19683 / 8 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ t by linarith) (show 0 ≤ 729 / 4 - t ^ 2 by linarith)]
  have ht3' : (2197 : ℝ) ≤ t ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ t by linarith) (show 0 ≤ t ^ 2 - 169 by linarith)]
  have h0 : ‖s‖ ≤ 1351 / 100 := hup _ _ (by norm_num) (by rw [hre, him]; nlinarith)
  have h1 : ‖s + 1‖ ≤ 1359 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im, hre, him]; nlinarith)
  have h2 : ‖s + 2‖ ≤ 1373 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  have h3 : ‖s + 3‖ ≤ 1395 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]; nlinarith)
  -- the constants 3^(-1/2) and 2^(-1/2)
  have h5 : (500 / 289 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 289 / 500 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have ha2mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha2eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    linear_combination (Real.sqrt 2 / 2) * ha2mul - ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2) * h22
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 := by
    rw [hre, Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  -- enclosures of log 2, log 3, pi
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hl3 : Real.log 3 = (3 * Real.log 2 + Real.log (9 / 8)) / 2 := by
    have e1 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have e3 : Real.log 9 = Real.log 8 + Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl98a : Real.log (9 / 8) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  have hl98b : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    norm_num at this
    linarith
  have hl3a : (1.0952 : ℝ) ≤ Real.log 3 := by rw [hl3]; linarith
  have hl3b : Real.log 3 ≤ (1.1023 : ℝ) := by rw [hl3]; linarith
  have hθ2lo : 13 * (0.6931 : ℝ) ≤ t * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθ2hi : t * Real.log 2 ≤ 27 / 2 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hθ3lo : 13 * (1.0952 : ℝ) ≤ t * Real.log 3 :=
    mul_le_mul ht0.le hl3a (by norm_num) (by linarith)
  have hθ3hi : t * Real.log 3 ≤ 27 / 2 * (1.1023 : ℝ) :=
    mul_le_mul ht hl3b (by linarith) (by norm_num)
  -- the first two terms: a2 (cos + sin) = sin(θ + π/4) ≥ -0.373
  have hid : (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
      (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) =
      Real.sin (t * Real.log 2 + Real.pi / 4) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, ha2eq]
    ring
  have hsin2 : -(720 / 1000 : ℝ) ≤ Real.sin (t * Real.log 2 + Real.pi / 4) := by
    have e : Real.sin (t * Real.log 2 + Real.pi / 4) =
        -Real.sin (t * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_two_pi, neg_neg]
    rw [e]
    rcases le_or_gt 0 (t * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) with hy | hy
    · have := Real.sin_le hy
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hy (by linarith)
      linarith
  -- the angle t log 3
  have hsin3 : Real.sqrt 2 / 2 ≤ Real.sin (t * Real.log 3) := by
    have e : Real.sin (t * Real.log 3) =
        Real.cos (|t * Real.log 3 - 2 * Real.pi - 2 * Real.pi - Real.pi / 2|) := by
      rw [Real.cos_abs, Real.cos_sub_pi_div_two, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [e, ← Real.cos_pi_div_four]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> linarith
  have hcos3 : -(Real.sqrt 2 / 2) ≤ Real.cos (t * Real.log 3) := by
    have hval : Real.cos (Real.pi - Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_four]
    have e : Real.cos (t * Real.log 3) = Real.cos (t * Real.log 3 - 2 * Real.pi - 2 * Real.pi) := by
      rw [Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    rw [e, ← hval]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hr2 : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h5' : Real.sqrt 3 ≤ 17321 / 10000 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3lo : (5773 / 10000 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5')]
  -- the bracket c = cr + i ci, with cr ≥ 1/2 ≥ ci ≥ 0
  set E3 : ℂ := (Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I with hE3
  set E2 : ℂ := (Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I with hE2
  have e3r : E3.re = Real.cos (t * Real.log 3) := by
    simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e3i : E3.im = -Real.sin (t * Real.log 3) := by
    simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e2r : E2.re = Real.cos (t * Real.log 2) := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e2i : E2.im = -Real.sin (t * Real.log 2) := by
    simp only [hE2, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have hne : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hre] at this; linarith
  set w : ℂ := 3 / (s - 1) with hw
  have hwmul : w * (s - 1) = 3 := by rw [hw]; field_simp
  have E1 : w.re * (-(1 / 2)) - w.im * t = 3 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re, hre, him] at this
    linear_combination this
  have E2' : w.re * t + w.im * (-(1 / 2)) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im, hre, him] at this
    linear_combination this
  have hwre : w.re * (1 + 4 * t ^ 2) = -6 := by linear_combination (-2) * E1 + (4 * t) * E2'
  have hwim : w.im * (1 + 4 * t ^ 2) = -(12 * t) := by
    linear_combination (-4 * t) * E1 + (-2) * E2'
  have hwre_lo : -(1 / 72 : ℝ) ≤ w.re := by nlinarith
  have hwim_lo : -(1 / 4 : ℝ) ≤ w.im := by nlinarith
  have hwim_hi : w.im ≤ 0 := by nlinarith
  have hwim_lo2 : -(232 / 1000 : ℝ) ≤ w.im := by nlinarith
  set q : ℂ := s * (s + 1) * (s + 2) with hq
  have hqre : q.re = 15 / 8 - 9 * t ^ 2 / 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    ring
  have hqim : q.im = 23 * t / 4 - t ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    ring
  set c : ℂ := 1 / 2 + w + s / 36 - q / 19440 with hc
  have hc' : c = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 36 : ℝ) : ℂ) * s - ((1 / 19440 : ℝ) : ℂ) * q := by
    rw [hc]; push_cast; ring
  have hcre : c.re = 1 / 2 + w.re + 1 / 36 * (1 / 2) - 1 / 19440 * (15 / 8 - 9 * t ^ 2 / 2) := by
    rw [hc', Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre, hqre]
  have hcim : c.im = w.im + 1 / 36 * t - 1 / 19440 * (23 * t / 4 - t ^ 3) := by
    rw [hc', Complex.sub_im, Complex.add_im, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, him, hqim]
    ring
  have hcr : (1 / 2 : ℝ) ≤ c.re := by rw [hcre]; nlinarith
  have hci0 : 0 ≤ c.im := by rw [hcim]; nlinarith
  have hci1 : c.im ≤ 1 / 2 := by rw [hcim]; nlinarith
  have hci2 : (238 / 1000 : ℝ) ≤ c.im := by rw [hcim]; nlinarith
  -- the remainder side
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1351 / 100 * (1359 / 100) := mul_le_mul h0 h1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1351 / 100 * (1359 / 100) * (1373 / 100) :=
    mul_le_mul p2 h2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1351 / 100 * (1359 / 100) * (1373 / 100) * (1395 / 100) :=
    mul_le_mul p3 h3 n3 (by norm_num)
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 30 / 100 := by
    rw [hpw, hre, div_le_iff₀ (by norm_num)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 27 ≤ 289 / 500 / 27 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part minus the imaginary part
  set Mn : ℂ := (1 : ℂ) + (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * E3 * c with hMn
  have hMre : Mn.re = 1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log 2) +
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.cos (t * Real.log 3) * c.re +
        Real.sin (t * Real.log 3) * c.im) := by
    rw [hMn, mul_assoc, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.mul_re, e3r, e3i, e2r]
    ring
  have hMim : Mn.im = -((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 2)) +
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.cos (t * Real.log 3) * c.im -
        Real.sin (t * Real.log 3) * c.re) := by
    rw [hMn, mul_assoc, Complex.add_im, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.mul_im, e3r, e3i, e2i]
    ring
  have hbr : Real.sqrt 2 * c.im ≤ (c.re - c.im) * Real.cos (t * Real.log 3) +
      (c.re + c.im) * Real.sin (t * Real.log 3) := by
    nlinarith [mul_nonneg (show 0 ≤ c.re - c.im by linarith)
      (show 0 ≤ Real.cos (t * Real.log 3) + Real.sqrt 2 / 2 by linarith),
      mul_nonneg (show 0 ≤ c.re + c.im by linarith)
      (show 0 ≤ Real.sin (t * Real.log 3) - Real.sqrt 2 / 2 by linarith)]
  have hpr : (1414 / 1000 : ℝ) * (238 / 1000) ≤ Real.sqrt 2 * c.im :=
    mul_le_mul hr2 hci2 (by norm_num) (Real.sqrt_nonneg 2)
  have hpr2 : (5773 / 10000 : ℝ) * (1414 / 1000 * (238 / 1000)) ≤
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * ((c.re - c.im) * Real.cos (t * Real.log 3) +
      (c.re + c.im) * Real.sin (t * Real.log 3)) :=
    mul_le_mul ha3lo (le_trans hpr hbr) (by norm_num) ha3pos.le
  have hD : (47 / 100 : ℝ) ≤ Mn.re - Mn.im := by
    rw [hMre, hMim]
    have e : 1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log 2) +
        (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.cos (t * Real.log 3) * c.re +
          Real.sin (t * Real.log 3) * c.im) -
        (-((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log 2)) +
        (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.cos (t * Real.log 3) * c.im -
          Real.sin (t * Real.log 3) * c.re)) =
        1 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) +
        (3 : ℝ) ^ (-(1 / 2 : ℝ)) * ((c.re - c.im) * Real.cos (t * Real.log 3) +
          (c.re + c.im) * Real.sin (t * Real.log 3)) := by ring
    rw [e, hid]
    linarith [hsin2, hpr2]
  by_contra hcon
  rw [not_lt] at hcon
  have hMle : ‖Mn‖ ≤ 30 / 100 := le_trans hcon hL
  have q1 : ‖Mn‖ ^ 2 ≤ (30 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg Mn) hMle 2
  have q2 : (47 / 100 : ℝ) ^ 2 ≤ (Mn.re - Mn.im) ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have q3 : (Mn.re - Mn.im) ^ 2 + (Mn.re + Mn.im) ^ 2 = 2 * (Mn.re ^ 2 + Mn.im ^ 2) := by ring
  have q4 := sq_nonneg (Mn.re + Mn.im)
  have q5 := hsq Mn
  norm_num at q1 q2
  linarith

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56: the finite inequality on
the range `(13, 27/2]` in the form the criterion `riemannZeta_ne_zero_of_EM4N_main_gt` takes at
`N = 3`, from the polar form above. The powers `3^{1-s}`, `3^{-s-1}`, `3^{-s-3}` are
`3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_line_EM4_three_main_gt_thirteen_27_2 {t : ℝ} (ht0 : 13 < t) (ht : t ≤ 27 / 2) :
    ‖(1 / 2 + t * I : ℂ)‖ * ‖(1 / 2 + t * I : ℂ) + 1‖ * ‖(1 / 2 + t * I : ℂ) + 2‖ *
        ‖(1 / 2 + t * I : ℂ) + 3‖ * ((3 : ℕ) : ℝ) ^ (-(1 / 2 + t * I : ℂ).re - 3) /
        (720 * ((1 / 2 + t * I : ℂ).re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + t * I : ℂ)) +
        ((3 : ℕ) : ℂ) ^ (1 - (1 / 2 + t * I : ℂ)) / ((1 / 2 + t * I : ℂ) - 1) -
        ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ)) / 2 +
        (1 / 2 + t * I : ℂ) * ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 1) / 12 -
        (1 / 2 + t * I : ℂ) * ((1 / 2 + t * I : ℂ) + 1) * ((1 / 2 + t * I : ℂ) + 2) / 720 *
          ((3 : ℕ) : ℂ) ^ (-(1 / 2 + t * I : ℂ) - 3)‖ := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - (1 / 2 + (t : ℂ) * I)) = 3 * (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    rw [show (1 - (1 / 2 + (t : ℂ) * I)) = 1 + -(1 / 2 + (t : ℂ) * I) by ring,
      Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 1) = (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) - 3) =
      (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ (1 / 2 + (t : ℂ) * I)) =
      1 + (2 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) + (3 : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) := by
    have hz : (0 : ℂ) ^ (2⁻¹ + (t : ℂ) * I) = 0 :=
      Complex.zero_cpow (by rw [← one_div]; exact hs0)
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have p2 := ZetaLineEMN1129.cpow_neg_line (x := 2) (by norm_num) t
  have p3 := ZetaLineEMN1129.cpow_neg_line (x := 3) (by norm_num) t
  rw [Complex.ofReal_ofNat] at p2 p3
  have key := zeta_line_EM4_three_trig_gt_thirteen_27_2 ht0 ht
  rw [hsum, e0, e1, e2, e3, p2, p3]
  convert key using 2
  ring

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the lower half `(13, 27/2]`
of the range `(13, 14]` of the critical line, from the proved formula started at `N = 3` and
the finite inequality above: for `13 < t ≤ 27/2`, `ζ(1/2 + it) ≠ 0`. No open step. -/
theorem riemannZeta_critical_line_ne_zero_thirteen_27_2 {t : ℝ} (ht0 : 13 < t)
    (ht : t ≤ 27 / 2) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  exact ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) _ (by rw [hre]; norm_num) h1
    (zeta_line_EM4_three_main_gt_thirteen_27_2 ht0 ht)

end LeanLab.HelfgottMajor.ZetaLineThirteen1129

#print axioms LeanLab.HelfgottMajor.ZetaLineThirteen1129.zeta_line_EM4_three_trig_gt_thirteen_27_2
#print axioms LeanLab.HelfgottMajor.ZetaLineThirteen1129.zeta_line_EM4_three_main_gt_thirteen_27_2
#print axioms LeanLab.HelfgottMajor.ZetaLineThirteen1129.riemannZeta_critical_line_ne_zero_thirteen_27_2
