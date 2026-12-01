import LeanLab.HelfgottMajor.S16ZetaFirstZeroWire

/-!
# The box `1/2 ≤ Re < 1`, `15/2 < Im ≤ 10` is free of zeros of zeta, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited to [Gra03] and [Edw74, section 6.1]. This file PROVES the LEAF
`S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_seven_half_ten` by the method of Edwards 1974
Chapter 6: the Euler Maclaurin formula `ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 3`
with two Bernoulli terms. With `c(s) = 1/2 + 3/(s-1) + s/36 - s(s+1)(s+2)/19440` the main term
is `1 + 2^{-s} + 3^{-s} c(s)`. On the box `Im s · log 2` lies between `3π/2` and `5π/2`, so
`Re 2^{-s} ≥ 0`, and `|3^{-s} c(s)| ≤ (3/5)(5/4)`, so the real part of the main term is at
least `1/4`, while the remainder bound is at most `11/100`. The mpmath screen gave real part
at least `1.11` and bound at most `0.094`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen
open Complex
open LeanLab.HelfgottMajor.ZetaLineEMN1129

/-- The polar form `x^{-s} = x^{-Re s} (cos(Im s · log x) - i sin(Im s · log x))` for real
`x > 0`, the form in which Gram 1903 and Edwards 1974 Section 6.4 evaluate the terms `n^{-s}`;
`ZetaLineEMN1129.cpow_neg_line` off the critical line. -/
lemma cpow_neg_polar {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = ((x ^ (-s.re) : ℝ) : ℂ) *
      ((Real.cos (s.im * Real.log x) : ℝ) - (Real.sin (s.im * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -s =
      ((Real.log x * -s.re : ℝ) : ℂ) + ((-(s.im * Real.log x) : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `15/2 < Im s ≤ 10`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
theorem zeta_box_EM4_three_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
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
  have ht2 : s.im ^ 2 ≤ 100 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1005 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 102 / 10 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1045 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1078 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hm : (15 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at h
    have := le_abs_self s.im
    linarith
  -- the power 3^(-Re s)
  have h5 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have ha3pos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ha3mul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  have ha3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 5 := by
    nlinarith [mul_nonneg ha3pos.le (sub_nonneg.mpr h5)]
  have hw3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hw3 : (3 : ℝ) ^ (-s.re) ≤ 3 / 5 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) ha3
  have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
    rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpw : ((3 : ℕ) : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
    rw [Nat.cast_ofNat, Real.rpow_sub (by norm_num), h27]
  have hn3 : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 3 by norm_num) (-s)
    rw [Complex.ofReal_ofNat, Complex.neg_re] at this
    exact this
  -- the cosine of Im s · log 2 is nonnegative on the box
  have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hθlo : 15 / 2 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθhi : s.im * Real.log 2 ≤ 10 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hcos : 0 ≤ Real.cos (s.im * Real.log 2) := by
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have hπ1 := Real.pi_gt_three
    have hπ2 := Real.pi_lt_d2
    constructor <;> linarith
  have hw2 : 0 ≤ (2 : ℝ) ^ (-s.re) := Real.rpow_nonneg (by norm_num) _
  have h2re : 0 ≤ ((2 : ℂ) ^ (-s)).re := by
    have p2 := cpow_neg_polar (x := 2) (by norm_num) s
    rw [Complex.ofReal_ofNat] at p2
    rw [p2, Complex.re_ofReal_mul]
    have e1 : (((Real.cos (s.im * Real.log 2) : ℝ) : ℂ) -
        ((Real.sin (s.im * Real.log 2) : ℝ) : ℂ) * I).re = Real.cos (s.im * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, sub_zero]
    rw [e1]
    exact mul_nonneg hw2 hcos
  -- the bracket
  set c : ℂ := 1 / 2 + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hc
  have hcn : ‖c‖ ≤ 1 / 2 + 3 / ‖s - 1‖ + ‖s‖ / 36 + ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
    have a1 : ‖c‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ + ‖s / 36‖ :=
      norm_add_le _ _
    have a3 : ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1)‖ := norm_add_le _ _
    have e1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have e2 : ‖3 / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have e3 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have e4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have p2 : ‖s‖ * ‖s + 1‖ ≤ 1005 / 100 * (102 / 10) := mul_le_mul b0 b1 n1 (by norm_num)
  have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1005 / 100 * (102 / 10) * (1045 / 100) :=
    mul_le_mul p2 b2 n2 (by norm_num)
  have p4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1005 / 100 * (102 / 10) * (1045 / 100) * (1078 / 100) :=
    mul_le_mul p3 b3 n3 (by norm_num)
  have hdiv : 3 / ‖s - 1‖ ≤ 2 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hK : ‖c‖ ≤ 5 / 4 := by linarith
  -- the remainder side
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 11 / 100 := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul p4 (show (3 : ℝ) ^ (-s.re) / 27 ≤ 1 / 45 by linarith)
      (by positivity) (by norm_num)
    linarith
  -- the main side through the real part
  have hthird : -(3 / 5 * (5 / 4)) ≤ ((3 : ℂ) ^ (-s) * c).re := by
    have hn : ‖(3 : ℂ) ^ (-s) * c‖ ≤ 3 / 5 * (5 / 4) := by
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

/-- The inequality of `zeta_box_EM4_three_gt_seven_half_ten` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
theorem zeta_box_EM4_three_main_gt_seven_half_ten {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 15 / 2 < s.im) (ht : s.im ≤ 10) :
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
  have key := zeta_box_EM4_three_gt_seven_half_ten h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `15/2 < Im ≤ 10` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
theorem riemannZeta_ne_zero_right_half_seven_half_ten {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_seven_half_ten h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_seven_half_ten`, exactly its statement.
No open step. -/
theorem zeta_right_strip_ne_zero_seven_half_ten_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_seven_half_ten h0.le h1 ht0 ht

example : type_of% @zeta_right_strip_ne_zero_seven_half_ten_proved =
    type_of% @S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_seven_half_ten := rfl

end LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen

#print axioms LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen.cpow_neg_polar
#print axioms LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen.zeta_box_EM4_three_gt_seven_half_ten
#print axioms LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen.riemannZeta_ne_zero_right_half_seven_half_ten
#print axioms LeanLab.HelfgottMajor.S16ZetaStripSevenHalfTen.zeta_right_strip_ne_zero_seven_half_ten_proved
