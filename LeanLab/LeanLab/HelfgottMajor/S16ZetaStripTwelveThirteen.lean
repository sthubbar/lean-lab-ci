import LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

/-!
# The box `1/2 ≤ Re < 1`, `12 < Im ≤ 13` is free of zeros of zeta, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited to [Gra03] and [Edw74, section 6.1]. This file PROVES the LEAF
`S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_twelve_thirteen` by the method of Edwards 1974
Chapter 6: the Euler Maclaurin formula `ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 3`
with two Bernoulli terms, main term `M = 1 + 2^{-s} + 3^{-s} c(s)`,
`c(s) = 1/2 + 3/(s-1) + s/36 - s(s+1)(s+2)/19440 = cr + i ci`. With `σ = Re s`, `t = Im s`,
`Re M - Im M = 1 + 2^{-σ} √2 sin(t log 2 + π/4) + 3^{-σ}((cr - ci) cos(t log 3) +
(cr + ci) sin(t log 3))`. On the box `sin(t log 2 + π/4) ≥ -0.373` and `2^{-σ} √2 ≤ 1`,
`sin(t log 3) ≥ 1/2`, `cos(t log 3) ≥ -1/2` and `cr ≥ 1/2 ≥ ci ≥ 0`, so the difference is at
least `0.627`, hence `|M| ≥ 0.443`, while the remainder bound is at most `0.265`. This is the
proof of the line range `ZetaLineTwelveThirteen1129.zeta_line_EM4_three_trig_gt_twelve_thirteen`
with the bracket bounded in both variables. The mpmath screen gave `(Re M - Im M)/√2 ≥ 0.70`
and bound at most `0.2575`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen
open Complex
open LeanLab.HelfgottMajor.ZetaLineEMN1129
open LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `12 < Im s ≤ 13`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
theorem zeta_box_EM4_three_gt_twelve_thirteen {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 12 < s.im) (ht : s.im ≤ 13) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) *
          (1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)‖ := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : s.im ^ 2 ≤ 169 := by nlinarith
  have ht2' : (144 : ℝ) ≤ s.im ^ 2 := by nlinarith
  have ht3 : s.im ^ 3 ≤ 2197 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  have hr3 : s.re ^ 3 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1304 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 1316 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1335 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1361 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  -- the powers 3^(-Re s) and 2^(-Re s)
  have h5 : (500 / 289 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos' : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3' : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 289 / 500 := by
    nlinarith [mul_nonneg ha3pos'.le (sub_nonneg.mpr h5)]
  have ha3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3 : (3 : ℝ) ^ (-s.re) ≤ 289 / 500 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha3'
  have ha2mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ha2pos : 0 < (2 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have ha2le : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hk0 : 0 ≤ (2 : ℝ) ^ (-s.re) * Real.sqrt 2 := mul_nonneg ha2pos.le hs2
  have hk1 : (2 : ℝ) ^ (-s.re) * Real.sqrt 2 ≤ 1 := by
    rw [← ha2mul]
    exact mul_le_mul_of_nonneg_right ha2le hs2
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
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
  have hθ2lo : 12 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθ2hi : s.im * Real.log 2 ≤ 13 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hθ3lo : 12 * (1.0952 : ℝ) ≤ s.im * Real.log 3 :=
    mul_le_mul ht0.le hl3a (by norm_num) (by linarith)
  have hθ3hi : s.im * Real.log 3 ≤ 13 * (1.1023 : ℝ) :=
    mul_le_mul ht hl3b (by linarith) (by norm_num)
  -- the first two terms: cos + sin = √2 sin(θ + π/4), and sin(θ + π/4) ≥ -0.373
  have hid : Real.sqrt 2 * Real.sin (s.im * Real.log 2 + Real.pi / 4) =
      Real.cos (s.im * Real.log 2) + Real.sin (s.im * Real.log 2) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination ((Real.sin (s.im * Real.log 2) + Real.cos (s.im * Real.log 2)) / 2) * h22
  have hsin2 : -(373 / 1000 : ℝ) ≤ Real.sin (s.im * Real.log 2 + Real.pi / 4) := by
    have e : Real.sin (s.im * Real.log 2 + Real.pi / 4) =
        -Real.sin (s.im * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_two_pi, neg_neg]
    rw [e]
    rcases le_or_gt 0 (s.im * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) with hy | hy
    · have := Real.sin_le hy
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hy (by linarith)
      linarith
  have hfirst : -(373 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-s.re) *
      (Real.cos (s.im * Real.log 2) + Real.sin (s.im * Real.log 2)) := by
    rw [← hid]
    have := mul_nonneg hk0 (show 0 ≤ Real.sin (s.im * Real.log 2 + Real.pi / 4) + 373 / 1000 by
      linarith)
    nlinarith
  -- the angle s.im log 3
  have hsin3 : (1 / 2 : ℝ) ≤ Real.sin (s.im * Real.log 3) := by
    have e : Real.sin (s.im * Real.log 3) =
        Real.cos (|s.im * Real.log 3 - 2 * Real.pi - 2 * Real.pi - Real.pi / 2|) := by
      rw [Real.cos_abs, Real.cos_sub_pi_div_two, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [e, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> linarith
  have hcos3 : -(1 / 2 : ℝ) ≤ Real.cos (s.im * Real.log 3) := by
    have hval : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2) := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    have e : Real.cos (s.im * Real.log 3) = Real.cos (s.im * Real.log 3 - 2 * Real.pi - 2 * Real.pi) := by
      rw [Real.cos_sub_two_pi, Real.cos_sub_two_pi]
    rw [e, ← hval]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- the polar forms
  set E3 : ℂ := (Real.cos (s.im * Real.log 3) : ℝ) - (Real.sin (s.im * Real.log 3) : ℝ) * I with hE3
  set E2 : ℂ := (Real.cos (s.im * Real.log 2) : ℝ) - (Real.sin (s.im * Real.log 2) : ℝ) * I with hE2
  have e3r : E3.re = Real.cos (s.im * Real.log 3) := by
    simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e3i : E3.im = -Real.sin (s.im * Real.log 3) := by
    simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e2r : E2.re = Real.cos (s.im * Real.log 2) := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e2i : E2.im = -Real.sin (s.im * Real.log 2) := by
    simp only [hE2, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have p2 : (2 : ℂ) ^ (-s) = (((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E2 := by
    have := cpow_neg_polar (x := 2) (by norm_num) s
    rw [Complex.ofReal_ofNat] at this
    exact this
  have p3 : (3 : ℂ) ^ (-s) = (((3 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E3 := by
    have := cpow_neg_polar (x := 3) (by norm_num) s
    rw [Complex.ofReal_ofNat] at this
    exact this
  -- the bracket c = cr + i ci, with cr ≥ 1/2 ≥ ci ≥ 0
  have hne : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set w : ℂ := 3 / (s - 1) with hw
  have hwmul : w * (s - 1) = 3 := by rw [hw]; field_simp
  have E1 : w.re * (s.re - 1) - w.im * s.im = 3 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re] at this
    linear_combination this
  have E2' : w.re * s.im + w.im * (s.re - 1) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im] at this
    linear_combination this
  have hwre : w.re * ((s.re - 1) ^ 2 + s.im ^ 2) = 3 * (s.re - 1) := by
    linear_combination (s.re - 1) * E1 + s.im * E2'
  have hwim : w.im * ((s.re - 1) ^ 2 + s.im ^ 2) = -(3 * s.im) := by
    linear_combination (-s.im) * E1 + (s.re - 1) * E2'
  have hD1 : (144 : ℝ) ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hD2 : 12 * s.im ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hwre_lo : -(1 / 72 : ℝ) ≤ w.re := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(1 / 72) - w.re by linarith)
      (show (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 by linarith)]
  have hwim_hi : w.im ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hcon (show (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 by linarith)]
  have hwim_lo : -(1 / 4 : ℝ) ≤ w.im := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(1 / 4) - w.im by linarith)
      (show (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 by linarith),
      mul_nonneg (show (0 : ℝ) ≤ -w.im by linarith) (sub_nonneg.mpr hD2)]
  set q : ℂ := s * (s + 1) * (s + 2) with hq
  have hqre : q.re = s.re ^ 3 + 3 * s.re ^ 2 + 2 * s.re - 3 * (s.re + 1) * s.im ^ 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqim : q.im = s.im * (3 * s.re ^ 2 + 6 * s.re + 2) - s.im ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqre0 : q.re ≤ 0 := by
    rw [hqre]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s.re by linarith) (show (0 : ℝ) ≤ s.im ^ 2 by positivity)]
  have hqim0 : q.im ≤ 0 := by
    rw [hqim]
    have hA : s.im * (3 * s.re ^ 2 + 6 * s.re + 2) ≤ s.im * 11 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have hB : s.im * 144 ≤ s.im * s.im ^ 2 := mul_le_mul_of_nonneg_left ht2' (by linarith)
    nlinarith
  have hqim1 : -(2197 : ℝ) ≤ q.im := by
    rw [hqim]
    have hA : 0 ≤ s.im * (3 * s.re ^ 2 + 6 * s.re + 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  set c : ℂ := 1 / 2 + w + s / 36 - q / 19440 with hc
  have hc' : c = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 36 : ℝ) : ℂ) * s - ((1 / 19440 : ℝ) : ℂ) * q := by
    rw [hc]; push_cast; ring
  have hcre : c.re = 1 / 2 + w.re + 1 / 36 * s.re - 1 / 19440 * q.re := by
    rw [hc', Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hcim : c.im = w.im + 1 / 36 * s.im - 1 / 19440 * q.im := by
    rw [hc', Complex.sub_im, Complex.add_im, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcr : (1 / 2 : ℝ) ≤ c.re := by rw [hcre]; linarith
  have hci0 : 0 ≤ c.im := by rw [hcim]; linarith
  have hci1 : c.im ≤ 1 / 2 := by rw [hcim]; linarith
  -- the remainder side
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have q2 : ‖s‖ * ‖s + 1‖ ≤ 1304 / 100 * (1316 / 100) := mul_le_mul b0 b1 n1 (by norm_num)
  have q3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1304 / 100 * (1316 / 100) * (1335 / 100) :=
    mul_le_mul q2 b2 n2 (by norm_num)
  have q4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1304 / 100 * (1316 / 100) * (1335 / 100) * (1361 / 100) :=
    mul_le_mul q3 b3 n3 (by norm_num)
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 27 / 100 := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul q4 (show (3 : ℝ) ^ (-s.re) / 27 ≤ 289 / 500 / 27 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part minus the imaginary part
  rw [p2, p3]
  set Mn : ℂ := (1 : ℂ) + (((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E3 * c with hMn
  have hMre : Mn.re = 1 + (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) +
      (3 : ℝ) ^ (-s.re) * (Real.cos (s.im * Real.log 3) * c.re +
        Real.sin (s.im * Real.log 3) * c.im) := by
    rw [hMn, mul_assoc, Complex.add_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.mul_re, e3r, e3i, e2r]
    ring
  have hMim : Mn.im = -((2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2)) +
      (3 : ℝ) ^ (-s.re) * (Real.cos (s.im * Real.log 3) * c.im -
        Real.sin (s.im * Real.log 3) * c.re) := by
    rw [hMn, mul_assoc, Complex.add_im, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, Complex.mul_im, e3r, e3i, e2i]
    ring
  have P1 := mul_nonneg (show 0 ≤ c.re - c.im by linarith)
    (show 0 ≤ Real.cos (s.im * Real.log 3) + 1 / 2 by linarith)
  have P2 := mul_nonneg (show 0 ≤ c.re + c.im by linarith)
    (show 0 ≤ Real.sin (s.im * Real.log 3) - 1 / 2 by linarith)
  have hbr : 0 ≤ (c.re - c.im) * Real.cos (s.im * Real.log 3) +
      (c.re + c.im) * Real.sin (s.im * Real.log 3) := by
    linarith
  have hD : (627 / 1000 : ℝ) ≤ Mn.re - Mn.im := by
    rw [hMre, hMim]
    have h3 := mul_nonneg ha3pos.le hbr
    linarith [hfirst]
  by_contra hcon
  rw [not_lt] at hcon
  have hMle : ‖Mn‖ ≤ 27 / 100 := le_trans hcon hL
  have q1 : ‖Mn‖ ^ 2 ≤ (27 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg Mn) hMle 2
  have q2' : (627 / 1000 : ℝ) ^ 2 ≤ (Mn.re - Mn.im) ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have q3' : (Mn.re - Mn.im) ^ 2 + (Mn.re + Mn.im) ^ 2 = 2 * (Mn.re ^ 2 + Mn.im ^ 2) := by ring
  have q4' := sq_nonneg (Mn.re + Mn.im)
  have q5 := hsq Mn
  norm_num at q1 q2'
  linarith

/-- The inequality of `zeta_box_EM4_three_gt_twelve_thirteen` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_box_EM4_three_main_gt_twelve_thirteen {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 12 < s.im) (ht : s.im ≤ 13) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) +
        ((3 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((3 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((3 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((3 : ℕ) : ℂ) ^ (-s - 3)‖ := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have e0 : ((3 : ℕ) : ℂ) = 3 := by norm_num
  have e1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h3, Complex.cpow_one]
  have e2 : (3 : ℂ) ^ (-s - 1) = (3 : ℂ) ^ (-s) / 3 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
  have e3 : (3 : ℂ) ^ (-s - 3) = (3 : ℂ) ^ (-s) / 27 := by
    rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) := by
    have hz : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
    rw [Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have key := zeta_box_EM4_three_gt_twelve_thirteen h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `12 < Im ≤ 13` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
theorem riemannZeta_ne_zero_right_half_twelve_thirteen {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_twelve_thirteen h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_twelve_thirteen`, exactly its statement.
No open step. -/
theorem zeta_right_strip_ne_zero_twelve_thirteen_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_twelve_thirteen h0.le h1 ht0 ht

example : type_of% @zeta_right_strip_ne_zero_twelve_thirteen_proved =
    type_of% @S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_twelve_thirteen := rfl

end LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen

#print axioms LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen.zeta_box_EM4_three_gt_twelve_thirteen
#print axioms LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen.riemannZeta_ne_zero_right_half_twelve_thirteen
#print axioms LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen.zeta_right_strip_ne_zero_twelve_thirteen_proved
