import LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

/-!
# The box `1/2 ≤ Re < 1`, `10 < Im ≤ 12` is free of zeros of zeta, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited to [Gra03] and [Edw74, section 6.1]. This file PROVES the LEAF
`S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_ten_twelve` by the method of Edwards 1974
Chapter 6: the Euler Maclaurin formula `ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 3`
with two Bernoulli terms. With `c(s) = 1/2 + 3/(s-1) + s/36 - s(s+1)(s+2)/19440` the main term
is `1 + 2^{-s} + 3^{-s} c(s)`. On the box `Im s · log 2 - 2π` lies between `0` and `2π/3`, so
`Re 2^{-s} ≥ -2^{-1/2}/2 ≥ -0.3536`. The identity `3/(s-1) + s/36 = (108 + s(s-1))/(36(s-1))`
with `|108 + s(s-1)| ≤ 38.2` gives `|c(s)| ≤ 7/10`, so `|3^{-s} c(s)| ≤ 0.4046` and the real
part of the main term is at least `0.2418`, while the remainder bound is at most `0.195`. The
mpmath screen gave real part at least `0.96` and bound at most `0.19`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaStripTenTwelve
open Complex
open LeanLab.HelfgottMajor.ZetaLineEMN1129
open LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

set_option maxHeartbeats 1000000 in
/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `10 < Im s ≤ 12`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
theorem zeta_box_EM4_three_gt_ten_twelve {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 10 < s.im) (ht : s.im ≤ 12) :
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
  have ht2 : s.im ^ 2 ≤ 144 := by nlinarith
  have ht2' : (100 : ℝ) ≤ s.im ^ 2 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1205 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 1217 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1237 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1265 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hm : (10 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at h
    have := le_abs_self s.im
    linarith
  -- the powers 3^(-Re s) and 2^(-Re s)
  have h5 : (500 / 289 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 289 / 500 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have hw3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hw3 : (3 : ℝ) ^ (-s.re) ≤ 289 / 500 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha3
  have ha2 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h6 : (625 / 442 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have ha2mul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha2le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 442 / 625 := by
    nlinarith [mul_nonneg ha2 (sub_nonneg.mpr h6)]
  have hw2 : 0 ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have hw2le : (2 : ℝ) ^ (-s.re) ≤ 442 / 625 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha2le
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  have hn3 : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) (-s)
    rw [Complex.ofReal_ofNat, Complex.neg_re] at this
    exact this
  -- the cosine of Im s · log 2 is at least -1/2 on the box
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 10 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : s.im * Real.log 2 ≤ 12 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : -(1 / 2) ≤ Real.cos (s.im * Real.log 2) := by
    have hπ1 := Real.pi_gt_d2
    have hπ2 := Real.pi_lt_d2
    have hval : Real.cos (Real.pi - Real.pi / 3) = -(1 / 2) := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← Real.cos_sub_two_pi, ← hval]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2re : -(221 / 625) ≤ ((2 : ℂ) ^ (-s)).re := by
    have p2 := cpow_neg_polar (x := 2) (by norm_num) s
    rw [Complex.ofReal_ofNat] at p2
    rw [p2, Complex.re_ofReal_mul]
    have e1 : (((Real.cos (s.im * Real.log 2) : ℝ) : ℂ) -
        ((Real.sin (s.im * Real.log 2) : ℝ) : ℂ) * I).re = Real.cos (s.im * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    rw [e1]
    have := mul_nonneg hw2 (show 0 ≤ Real.cos (s.im * Real.log 2) + 1 / 2 by linarith)
    linarith
  -- the bracket
  have hne : s - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ : ‖108 + s * (s - 1)‖ ≤ 382 / 10 := by
    have eR : (108 + s * (s - 1)).re = 108 + s.re ^ 2 - s.re - s.im ^ 2 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.re_ofNat]
      ring
    have eI : (108 + s * (s - 1)).im = s.im * (2 * s.re - 1) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.im_ofNat]
      ring
    have r1 : -(145 / 4) ≤ 108 + s.re ^ 2 - s.re - s.im ^ 2 := by nlinarith
    have r2 : 108 + s.re ^ 2 - s.re - s.im ^ 2 ≤ 8 := by nlinarith
    have i1 : 0 ≤ s.im * (2 * s.re - 1) := mul_nonneg (by linarith) (by linarith)
    have i2 : s.im * (2 * s.re - 1) ≤ 12 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0 : ℝ) ≤ 2 * s.re - 1 by linarith)]
    refine hup _ _ (by norm_num) ?_
    rw [eR, eI]
    nlinarith [mul_nonneg (sub_nonneg.mpr r1) (show (0 : ℝ) ≤ 145 / 4 -
      (108 + s.re ^ 2 - s.re - s.im ^ 2) by linarith),
      mul_nonneg i1 (sub_nonneg.mpr i2), mul_nonneg (sub_nonneg.mpr i2) (sub_nonneg.mpr i2)]
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 382 / 3600 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1) + s / 36‖ := by
      rw [add_assoc]
      exact norm_add_le _ _
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have hI : 3 / (s - 1) + s / 36 = (108 + s * (s - 1)) / (36 * (s - 1)) := by
      have h3 : 3 / (s - 1) * (s - 1) = 3 := div_mul_cancel₀ 3 hne
      rw [eq_div_iff (mul_ne_zero (by norm_num) hne)]
      linear_combination 36 * h3
    have e2 : ‖3 / (s - 1) + s / 36‖ ≤ 382 / 3600 := by
      rw [hI, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
      nlinarith
    have e4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1205 / 100 * (1217 / 100) := mul_le_mul b0 b1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1205 / 100 * (1217 / 100) * (1237 / 100) :=
    mul_le_mul p2 b2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1205 / 100 * (1217 / 100) * (1237 / 100) * (1265 / 100) :=
    mul_le_mul p3 b3 n3 (by norm_num)
  have hK : ‖c‖ ≤ 7 / 10 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 195 / 1000 := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-s.re) / 27 ≤ 289 / 500 / 27 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(289 / 500 * (7 / 10)) ≤ ((3 : ℂ) ^ (-s) * c).re := by
    have hn : ‖(3 : ℂ) ^ (-s) * c‖ ≤ 289 / 500 * (7 / 10) := by
      rw [norm_mul, hn3]
      exact mul_le_mul hw3 hK (norm_nonneg _) (by norm_num)
    have := Complex.abs_re_le_norm ((3 : ℂ) ^ (-s) * c)
    have := neg_abs_le ((3 : ℂ) ^ (-s) * c).re
    linarith
  have hMre : ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c).re =
      1 + ((2 : ℂ) ^ (-s)).re + ((3 : ℂ) ^ (-s) * c).re := by
    rw [Complex.add_re, Complex.add_re, Complex.one_re]
  have hge := le_trans (le_abs_self _)
    (Complex.abs_re_le_norm ((1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * c))
  rw [hMre] at hge
  linarith

/-- The inequality of `zeta_box_EM4_three_gt_ten_twelve` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_box_EM4_three_main_gt_ten_twelve {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 10 < s.im) (ht : s.im ≤ 12) :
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
  have key := zeta_box_EM4_three_gt_ten_twelve h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `10 < Im ≤ 12` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
theorem riemannZeta_ne_zero_right_half_ten_twelve {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 10 < ρ.im) (ht : ρ.im ≤ 12) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_ten_twelve h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_ten_twelve`, exactly its statement.
No open step. -/
theorem zeta_right_strip_ne_zero_ten_twelve_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 10 < ρ.im) (ht : ρ.im ≤ 12) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_ten_twelve h0.le h1 ht0 ht

example : type_of% @zeta_right_strip_ne_zero_ten_twelve_proved =
    type_of% @S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_ten_twelve := rfl

end LeanLab.HelfgottMajor.S16ZetaStripTenTwelve

#print axioms LeanLab.HelfgottMajor.S16ZetaStripTenTwelve.zeta_box_EM4_three_gt_ten_twelve
#print axioms LeanLab.HelfgottMajor.S16ZetaStripTenTwelve.riemannZeta_ne_zero_right_half_ten_twelve
#print axioms LeanLab.HelfgottMajor.S16ZetaStripTenTwelve.zeta_right_strip_ne_zero_ten_twelve_proved
