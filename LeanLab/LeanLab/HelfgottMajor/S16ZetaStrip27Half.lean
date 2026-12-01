import LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

/-!
# The box `1/2 ≤ Re < 1`, `27/2 < Im ≤ 55/4` is free of zeros of zeta, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited to [Gra03] and [Edw74, section 6.1]. This file PROVES the LEAF
`S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_27_2_55_4` by the method of Edwards 1974
Chapter 6: the Euler Maclaurin formula `ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 4`
with two Bernoulli terms. With `A = 2^{-s}`, `c = 1/2 + 4/(s-1) + s/48 - s(s+1)(s+2)/46080
= cr + i ci`, the main term is `M = 1 + A + 3^{-s} + A² c`, and with `σ = Re s`, `t = Im s`,
`a₂ = 2^{-σ}`, `a₃ = 3^{-σ}`,
`-Im M = a₂ sin(t log 2) + a₃ sin(t log 3) + a₂² (sin(2 t log 2) cr - cos(2 t log 2) ci)`.
On the box `sin(t log 2) ≥ -0.107`, `sin(t log 3) ≥ 0.508`, `sin(2 t log 2) ≥ -0.136`,
`0 ≤ cr ≤ 0.546`, `0 ≤ ci ≤ 0.056`, so `-Im M ≥ 0.508 a₃ - 0.107 a₂ - 0.1303 a₂²`, and the
remainder bound is at most `0.24 a₂²`. Since `a₂ = (3/2)^σ a₃ ≤ 1.5 a₃` and
`a₂² = (3/4)^σ a₃ ≤ 0.8661 a₃`, the difference is at least `0.026 a₃ > 0`. This is the proof of
the line range `ZetaLine27Half1129.zeta_line_EM4_four_trig_gt_27_2_55_4` in both variables,
with the powers of 2 and 3 compared at the same abscissa. The mpmath screen gave
`-Im M ≥ 0.15` and bound at most `0.117`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaStrip27Half
open Complex
open LeanLab.HelfgottMajor.ZetaLineEMN1129
open LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 4` on the box `1/2 ≤ Re s < 1`, `27/2 < Im s ≤ 55/4`: the
main term `1 + 2^{-s} + 3^{-s} + 2^{-s} 2^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 4^{-Re s - 3} / (720 (Re s + 3))`. -/
theorem zeta_box_EM4_four_gt_27_2_55_4 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 27 / 2 < s.im) (ht : s.im ≤ 55 / 4) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((4 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) *
          (1 / 2 + 4 / (s - 1) + s / 48 - s * (s + 1) * (s + 2) / 46080)‖ := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have htp : (0 : ℝ) ≤ s.im := by linarith
  have ht2 : s.im ^ 2 ≤ 3025 / 16 := by nlinarith
  have ht2' : (729 / 4 : ℝ) ≤ s.im ^ 2 := by nlinarith
  have ht3 : s.im ^ 3 ≤ 2600 := by
    nlinarith [mul_nonneg htp (show 0 ≤ 3025 / 16 - s.im ^ 2 by linarith)]
  have ht3' : (2460 : ℝ) ≤ s.im ^ 3 := by
    nlinarith [mul_nonneg htp (show 0 ≤ s.im ^ 2 - 729 / 4 by linarith)]
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  have hr3 : s.re ^ 3 ≤ 1 := by nlinarith
  have hr3' : 0 ≤ s.re ^ 3 := by positivity
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1379 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 139 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1408 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1433 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  -- the powers 2^(-Re s), 3^(-Re s) compared at the same abscissa
  have ha3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have ha2pos : 0 < (2 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have e23 : (2 : ℝ) ^ (-s.re) = (3 / 2 : ℝ) ^ s.re * (3 : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_neg (show (0 : ℝ) ≤ 3 by norm_num),
      ← Real.inv_rpow (show (0 : ℝ) ≤ 2 by norm_num), ← Real.inv_rpow (show (0 : ℝ) ≤ 3 by norm_num),
      ← Real.mul_rpow (show (0 : ℝ) ≤ 3 / 2 by norm_num) (show (0 : ℝ) ≤ 3⁻¹ by norm_num)]
    congr 1
    norm_num
  have h32 : (3 / 2 : ℝ) ^ s.re ≤ 3 / 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 / 2 by norm_num) h1.le
    rwa [Real.rpow_one] at this
  have rA : (2 : ℝ) ^ (-s.re) ≤ 3 / 2 * (3 : ℝ) ^ (-s.re) := by
    rw [e23]
    exact mul_le_mul_of_nonneg_right h32 ha3pos.le
  have e4 : (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) = (4 : ℝ) ^ (-s.re) := by
    rw [← Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have e43 : (4 : ℝ) ^ (-s.re) = (3 / 4 : ℝ) ^ s.re * (3 : ℝ) ^ (-s.re) := by
    rw [Real.rpow_neg (show (0 : ℝ) ≤ 4 by norm_num), Real.rpow_neg (show (0 : ℝ) ≤ 3 by norm_num),
      ← Real.inv_rpow (show (0 : ℝ) ≤ 4 by norm_num), ← Real.inv_rpow (show (0 : ℝ) ≤ 3 by norm_num),
      ← Real.mul_rpow (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 3⁻¹ by norm_num)]
    congr 1
    norm_num
  have h34 : (3 / 4 : ℝ) ^ s.re ≤ 8661 / 10000 := by
    have hb := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num) h0
    have hbb : (3 / 4 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (1 / 2 : ℝ) = 3 / 4 := by
      rw [← Real.rpow_add (show (0 : ℝ) < 3 / 4 by norm_num)]
      norm_num
    have hbp : 0 ≤ (3 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have rB : (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) ≤ 8661 / 10000 * (3 : ℝ) ^ (-s.re) := by
    rw [e4, e43]
    exact mul_le_mul_of_nonneg_right h34 ha3pos.le
  have h64 : (4 : ℝ) ^ (3 : ℝ) = 64 := by
    rw [show (4 : ℝ) ^ (3 : ℝ) = (4 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((4 : ℕ) : ℝ) ^ (-s.re - 3) = (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) / 64 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h64, e4]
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
  have hθ2lo : 27 / 2 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθ2hi : s.im * Real.log 2 ≤ 55 / 4 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hθ3lo : 27 / 2 * (1.0952 : ℝ) ≤ s.im * Real.log 3 :=
    mul_le_mul ht0.le hl3a (by norm_num) (by linarith)
  have hθ3hi : s.im * Real.log 3 ≤ 55 / 4 * (1.1023 : ℝ) :=
    mul_le_mul ht hl3b (by linarith) (by norm_num)
  -- sin(t log 2) ≥ -0.107
  have hsin2 : -(107 / 1000 : ℝ) ≤ Real.sin (s.im * Real.log 2) := by
    have e : Real.sin (s.im * Real.log 2) =
        -Real.sin (s.im * Real.log 2 - 2 * Real.pi - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_two_pi, neg_neg]
    rw [e]
    rcases le_or_gt 0 (s.im * Real.log 2 - 2 * Real.pi - Real.pi) with hy | hy
    · have := Real.sin_le hy
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hy (by linarith)
      linarith
  -- sin(2 t log 2) ≥ -0.136
  have hsin22 : -(136 / 1000 : ℝ) ≤ Real.sin (2 * (s.im * Real.log 2)) := by
    have e : Real.sin (2 * (s.im * Real.log 2)) =
        Real.sin (2 * (s.im * Real.log 2) - 2 * Real.pi - 2 * Real.pi - 2 * Real.pi) := by
      rw [Real.sin_sub_two_pi, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [e]
    rcases le_or_gt 0 (2 * (s.im * Real.log 2) - 2 * Real.pi - 2 * Real.pi - 2 * Real.pi)
      with hy | hy
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
      linarith
    · have := Real.sin_le (x := -(2 * (s.im * Real.log 2) - 2 * Real.pi - 2 * Real.pi -
        2 * Real.pi)) (by linarith)
      rw [Real.sin_neg] at this
      linarith
  have hcos22 : Real.cos (2 * (s.im * Real.log 2)) ≤ 1 := Real.cos_le_one _
  -- sin(t log 3) ≥ 0.508
  have hsin3 : (508 / 1000 : ℝ) ≤ Real.sin (s.im * Real.log 3) := by
    have e : Real.sin (s.im * Real.log 3) =
        Real.sin (Real.pi - (s.im * Real.log 3 - 2 * Real.pi - 2 * Real.pi)) := by
      rw [Real.sin_pi_sub, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    have hm : Real.sin (55 / 100) ≤
        Real.sin (Real.pi - (s.im * Real.log 3 - 2 * Real.pi - 2 * Real.pi)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hc := Real.sin_gt_sub_cube (x := 55 / 100) (by norm_num)
    rw [e]
    norm_num at hc
    linarith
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
  -- the bracket c = cr + i ci
  have hne : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set w : ℂ := 4 / (s - 1) with hw
  have hwmul : w * (s - 1) = 4 := by rw [hw]; field_simp
  have E1 : w.re * (s.re - 1) - w.im * s.im = 4 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re] at this
    linear_combination this
  have E2' : w.re * s.im + w.im * (s.re - 1) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im] at this
    linear_combination this
  have hwre : w.re * ((s.re - 1) ^ 2 + s.im ^ 2) = 4 * (s.re - 1) := by
    linear_combination (s.re - 1) * E1 + s.im * E2'
  have hwim : w.im * ((s.re - 1) ^ 2 + s.im ^ 2) = -(4 * s.im) := by
    linear_combination (-s.im) * E1 + (s.re - 1) * E2'
  have hD1 : (729 / 4 : ℝ) ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hD2 : 27 / 2 * s.im ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hD3 : (s.re - 1) ^ 2 + s.im ^ 2 ≤ 55 / 4 * s.im + 1 / 4 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s.re - 1 / 2 by linarith)
      (show (0 : ℝ) ≤ 3 / 2 - s.re by linarith),
      mul_nonneg (show (0 : ℝ) ≤ 55 / 4 - s.im by linarith) htp]
  have hDpos : (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 := by linarith
  have hwre_lo : -(1 / 72 : ℝ) ≤ w.re := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(1 / 72) - w.re by linarith) hDpos]
  have hwre_hi : w.re ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hcon hDpos]
  have hwim_lo : -(297 / 1000 : ℝ) ≤ w.im := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(297 / 1000) - w.im by linarith) hDpos]
  have hwim_hi : w.im ≤ -(29 / 100 : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < w.im + 29 / 100 by linarith) hDpos]
  set q : ℂ := s * (s + 1) * (s + 2) with hq
  have hqre : q.re = s.re ^ 3 + 3 * s.re ^ 2 + 2 * s.re - 3 * (s.re + 1) * s.im ^ 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqim : q.im = s.im * (3 * s.re ^ 2 + 6 * s.re + 2) - s.im ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hσt : 0 ≤ s.re * s.im ^ 2 := mul_nonneg (by linarith) (by positivity)
  have hσt' : s.re * s.im ^ 2 ≤ 3025 / 16 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith) (sq_nonneg s.im)]
  have hqre0 : q.re ≤ -814 := by
    rw [hqre]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s.re - 1 / 2 by linarith)
      (show (0 : ℝ) ≤ s.im ^ 2 - 729 / 4 by linarith)]
  have hqre1 : -(1135 : ℝ) ≤ q.re := by
    rw [hqre]
    nlinarith [sq_nonneg s.re]
  have hA1 : s.im * (3 * s.re ^ 2 + 6 * s.re + 2) ≤ s.im * 11 :=
    mul_le_mul_of_nonneg_left (by nlinarith) htp
  have hA0 : 0 ≤ s.im * (3 * s.re ^ 2 + 6 * s.re + 2) :=
    mul_nonneg htp (by nlinarith)
  have hqim0 : q.im ≤ -2308 := by rw [hqim]; linarith
  have hqim1 : -(2600 : ℝ) ≤ q.im := by rw [hqim]; linarith
  set c : ℂ := 1 / 2 + w + s / 48 - q / 46080 with hc
  have hc' : c = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 48 : ℝ) : ℂ) * s - ((1 / 46080 : ℝ) : ℂ) * q := by
    rw [hc]; push_cast; ring
  have hcre : c.re = 1 / 2 + w.re + 1 / 48 * s.re - 1 / 46080 * q.re := by
    rw [hc', Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hcim : c.im = w.im + 1 / 48 * s.im - 1 / 46080 * q.im := by
    rw [hc', Complex.sub_im, Complex.add_im, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hcr0 : (0 : ℝ) ≤ c.re := by rw [hcre]; linarith
  have hcr1 : c.re ≤ 546 / 1000 := by rw [hcre]; linarith
  have hci0 : 0 ≤ c.im := by rw [hcim]; linarith
  have hci1 : c.im ≤ 56 / 1000 := by rw [hcim]; linarith
  -- the remainder side
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have q2 : ‖s‖ * ‖s + 1‖ ≤ 1379 / 100 * (139 / 10) := mul_le_mul b0 b1 n1 (by norm_num)
  have q3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1379 / 100 * (139 / 10) * (1408 / 100) :=
    mul_le_mul q2 b2 n2 (by norm_num)
  have q4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1379 / 100 * (139 / 10) * (1408 / 100) * (1433 / 100) :=
    mul_le_mul q3 b3 n3 (by norm_num)
  have haa : 0 ≤ (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) := mul_nonneg ha2pos.le ha2pos.le
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((4 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 24 / 100 * ((2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re)) := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right q4
      (show 0 ≤ (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) / 64 by positivity)
    nlinarith [mul_nonneg haa (show (0 : ℝ) ≤ s.re - 1 / 2 by linarith)]
  -- the main side through minus the imaginary part
  rw [p2, p3]
  set Mn : ℂ := (1 : ℂ) + (((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E2 +
      (((3 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E3 +
      ((((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E2) * ((((2 : ℝ) ^ (-s.re) : ℝ) : ℂ) * E2) * c with hMn
  have hMim : Mn.im = -((2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2)) -
      (3 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 3) +
      (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) * (Real.cos (2 * (s.im * Real.log 2)) * c.im -
        Real.sin (2 * (s.im * Real.log 2)) * c.re) := by
    rw [Real.sin_two_mul, Real.cos_two_mul, hMn]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, e2r, e2i, e3r, e3i]
    linear_combination (-((2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) * c.im)) *
      Real.sin_sq_add_cos_sq (s.im * Real.log 2)
  have t1 : -(107 / 1000 : ℝ) * (2 : ℝ) ^ (-s.re) ≤
      (2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2) := by
    have hh := mul_nonneg ha2pos.le
      (show 0 ≤ Real.sin (s.im * Real.log 2) + 107 / 1000 by linarith)
    linarith
  have t2 : (508 / 1000 : ℝ) * (3 : ℝ) ^ (-s.re) ≤
      (3 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 3) := by
    have hh := mul_nonneg ha3pos.le
      (show 0 ≤ Real.sin (s.im * Real.log 3) - 508 / 1000 by linarith)
    linarith
  have t3 : -(743 / 10000 : ℝ) ≤ Real.sin (2 * (s.im * Real.log 2)) * c.re := by
    have hh := mul_nonneg hcr0
      (show 0 ≤ Real.sin (2 * (s.im * Real.log 2)) + 136 / 1000 by linarith)
    linarith
  have t4 : Real.cos (2 * (s.im * Real.log 2)) * c.im ≤ 56 / 1000 := by
    have hh := mul_nonneg hci0 (show 0 ≤ 1 - Real.cos (2 * (s.im * Real.log 2)) by linarith)
    linarith
  have t5 : (2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re) * (Real.cos (2 * (s.im * Real.log 2)) * c.im -
        Real.sin (2 * (s.im * Real.log 2)) * c.re) ≤
      1303 / 10000 * ((2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re)) := by
    have hh := mul_nonneg haa (show 0 ≤ 1303 / 10000 -
      (Real.cos (2 * (s.im * Real.log 2)) * c.im -
        Real.sin (2 * (s.im * Real.log 2)) * c.re) by linarith)
    linarith
  have hIm : -Mn.im ≤ ‖Mn‖ := by
    have i1 := Complex.abs_im_le_norm Mn
    have i2 := neg_abs_le Mn.im
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have hMle : ‖Mn‖ ≤ 24 / 100 * ((2 : ℝ) ^ (-s.re) * (2 : ℝ) ^ (-s.re)) := le_trans hcon hL
  rw [hMim] at hIm
  linarith

/-- The inequality of `zeta_box_EM4_four_gt_27_2_55_4` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 4`, with
`4^{-s} = 2^{-s} 2^{-s}`. -/
theorem zeta_box_EM4_four_main_gt_27_2_55_4 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 27 / 2 < s.im) (ht : s.im ≤ 55 / 4) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((4 : ℕ) : ℝ) ^ (-s.re - 3) / (720 * (s.re + 3)) <
      ‖(∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ s) +
        ((4 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((4 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((4 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((4 : ℕ) : ℂ) ^ (-s - 3)‖ := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; norm_num at h0
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have e0 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  have e1 : (4 : ℂ) ^ (1 - s) = 4 * (4 : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h4, Complex.cpow_one]
  have e2 : (4 : ℂ) ^ (-s - 1) = (4 : ℂ) ^ (-s) / 4 := by
    rw [Complex.cpow_sub _ _ h4, Complex.cpow_one]
  have e3 : (4 : ℂ) ^ (-s - 3) = (4 : ℂ) ^ (-s) / 64 := by
    rw [Complex.cpow_sub _ _ h4, Complex.cpow_ofNat]
    norm_num
  have hsum : (∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ s) =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) + (4 : ℂ) ^ (-s) := by
    have hz : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
    rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have p4 : (4 : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (2 : ℂ) ^ (-s) := by
    have := Complex.mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 2 by norm_num) (-s)
    simp only [Complex.ofReal_ofNat] at this
    rw [← this]
    norm_num
  have key := zeta_box_EM4_four_gt_27_2_55_4 h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3, p4]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `27/2 < Im ≤ 55/4` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
theorem riemannZeta_ne_zero_right_half_27_2_55_4 {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 4) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_four_main_gt_27_2_55_4 h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_27_2_55_4`, exactly its statement.
No open step. -/
theorem zeta_right_strip_ne_zero_27_2_55_4_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_27_2_55_4 h0.le h1 ht0 ht

example : type_of% @zeta_right_strip_ne_zero_27_2_55_4_proved =
    type_of% @S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_27_2_55_4 := rfl

end LeanLab.HelfgottMajor.S16ZetaStrip27Half

#print axioms LeanLab.HelfgottMajor.S16ZetaStrip27Half.zeta_box_EM4_four_gt_27_2_55_4
#print axioms LeanLab.HelfgottMajor.S16ZetaStrip27Half.riemannZeta_ne_zero_right_half_27_2_55_4
#print axioms LeanLab.HelfgottMajor.S16ZetaStrip27Half.zeta_right_strip_ne_zero_27_2_55_4_proved
