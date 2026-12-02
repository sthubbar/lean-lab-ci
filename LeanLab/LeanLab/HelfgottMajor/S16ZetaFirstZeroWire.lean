import LeanLab.HelfgottMajor.ZetaRealSegment1123
import LeanLab.HelfgottMajor.ZetaLine27Half1129
import LeanLab.HelfgottMajor.ZetaLineTwelveThirteen1129

/-!
# Wiring of `BookZeroSplit1122.zeta_first_zero` on the best live leaves, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited there to [Gra03] and [Edw74, section 6.1]. The lab leaf
`BookZeroSplit1122.zeta_first_zero` asks only for `14.13 < |Im ρ|`.

Before this file the best assembly, `SplitZetaFirstZeroOpenQuadrant.zeta_first_zero_of_leaves`,
went through sealed leaves that are stronger than the book step needs: Backlund's statement up
to height `200` and Gram's line statement up to `14.134`. Since then the lab has PROVED

* the real segment, `ZetaRealSegment1123.zeta_ne_zero_of_real`;
* the whole open strip up to height `15/2`,
  `SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half`;
* the critical line on `(15/2, 55/4]`, six ranges in the files `ZetaLine*1129.lean`.

This file proves the exact statement of `zeta_first_zero` from those proved pieces and from
leaves cut to the height `14.13` that the book step needs:

* the existing line LEAF `ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen`;
* the new line LEAF `zeta_line_ne_zero_fourteen_height`, the range `(14, 14.13]`;
* eight new LEAFs for the open right half `1/2 < Re < 1` of the strip, one per range of the
  ordinate, the same cuts as on the line, the top range cut once more at `Re = 3/5`.

The numbers in the doc comments come from an mpmath screen, 20 digits, on a grid of 11 abscissas
and 27 to 41 ordinates per box. `M` is the main term and `B` the remainder bound of the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` started at `N`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaFirstZeroWire
open Complex
open scoped ComplexConjugate

/-! ## The critical line up to height 14.13 -/

/-- LEAF: book Part I section 3.7.3.3 page 86, the first zero of zeta has ordinate 14.13472...,
[Gra03], the range `(14, 14.13]` of the critical line. Class HARD. Weaker than the sealed
`ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_fourteen_first_zero`, which goes to
`14.134`: here `|ζ(1/2+it)| ≥ 0.0037`, against `0.00057` there. The certificate is a sign:
the real part of `e^{i 80°} ζ(s)` is at least `0.0037` on the range. The two term formula
`riemannZeta_eq_EM4N` has remainder bound `0.0115` at `N = 8`, too large; with three Bernoulli
terms started at `N = 10` the bound is `1.8e-4`. For `14 < t ≤ 14.13`, `ζ(1/2 + it) ≠ 0`. -/
theorem zeta_line_ne_zero_fourteen_height {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  sorry

/-- The critical line on `(15/2, 14.13]`: six proved ranges of the files `ZetaLine*1129.lean`,
the sealed LEAF for `(55/4, 14]` and the LEAF `zeta_line_ne_zero_fourteen_height`. -/
theorem zeta_line_ne_zero_seven_half_height {t : ℝ} (ht0 : 15 / 2 < t) (ht : t ≤ 14.13) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  by_cases h1 : t ≤ 33 / 4
  · exact ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_seven_half_33_4 ht0 h1
  by_cases h2 : t ≤ 10
  · exact ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_33_4_ten_proved (not_le.mp h1) h2
  by_cases h3 : t ≤ 12
  · exact ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_ten_twelve_proved (not_le.mp h2) h3
  by_cases h4 : t ≤ 13
  · exact ZetaLineTwelveThirteen1129.riemannZeta_critical_line_ne_zero_twelve_thirteen_proved
      (not_le.mp h3) h4
  by_cases h5 : t ≤ 27 / 2
  · exact ZetaLineThirteen1129.riemannZeta_critical_line_ne_zero_thirteen_27_2 (not_le.mp h4) h5
  by_cases h6 : t ≤ 55 / 4
  · exact ZetaLine27Half1129.riemannZeta_critical_line_ne_zero_27_2_55_4_proved (not_le.mp h5) h6
  by_cases h7 : t ≤ 14
  · exact ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen
      (not_le.mp h6) h7
  · exact zeta_line_ne_zero_fourteen_height (not_le.mp h7) ht

/-! ## The open right half of the strip, `1/2 < Re < 1`, up to height 14.13

Backlund, Acta Math. 41 1918, proves that all zeros up to height 200 are on the line by a zero
count. For the book step only the height `14.13` is needed, and there the direct route of
Gram and of Edwards 1974 Chapter 6 is open: the Euler Maclaurin formula bounds zeta away from
zero on each box. -/

/-- The strip form of the polar expression `ZetaLineEMN1129.cpow_neg_line`: for real `x > 0` and
reals `σ`, `t`, `x^{-(σ+it)} = x^{-σ}(cos(t log x) - i sin(t log x))`. -/
private lemma cpow_neg_strip {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) = ((x ^ (-σ) : ℝ) : ℂ) *
      ((Real.cos (t * Real.log x) : ℝ) - (Real.sin (t * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -((σ : ℂ) + (t : ℂ) * I) =
      ((Real.log x * -σ : ℝ) : ℂ) + ((-(t * Real.log x) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `15/2 < Im ≤ 10`. Class EASY. The proof of the line range
`ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_33_4_ten` carries over: at `N = 3` the angle
`t log 2` lies between `3π/2` and `5π/2`, so `Re M ≥ 1 - 3^{-σ} |c(s)|` with `|c(s)| ≤ 5/4`.
Screen: `Re M ≥ 1.11`, `B ≤ 0.094`. -/
theorem zeta_right_strip_ne_zero_seven_half_ten {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 := by
  obtain ⟨σ, t, hσt⟩ : ∃ σ t : ℝ, ρ = (σ : ℂ) + (t : ℂ) * I := ⟨ρ.re, ρ.im, by apply Complex.ext <;> simp⟩
  subst hσt
  have hσ0 : 1 / 2 < σ := by simpa using h0
  have hσ1 : σ < 1 := by simpa using h1
  have ht0' : 15 / 2 < t := by simpa using ht0
  have ht10 : t ≤ 10 := by simpa using ht
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hs
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hs0 : s ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    rw [hre] at this
    simp at this
    linarith
  have hsp1 : s ≠ 1 := by
    intro hh
    have := congrArg Complex.re hh
    rw [hre] at this
    simp at this
    linarith
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hsp1
  have hsre : 0 < s.re := by rw [hre]; linarith
  refine ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) s hsre
    hsp1 ?_
  set M : ℂ := (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) +
        ((3 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((3 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((3 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((3 : ℕ) : ℂ) ^ (-s - 3) with hMdef
  -- norms of the linear factors on the box, from `σ ^ 2 < 1` and `t ^ 2 ≤ 100`
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have hσ2 : σ ^ 2 < 1 := by nlinarith [hσ0, hσ1]
  have ht2 : t ^ 2 ≤ 100 := by nlinarith [ht0', ht10]
  have hn0 : ‖s‖ ≤ 1005 / 100 := by
    refine hup s _ (by norm_num) ?_
    rw [hre, him]
    nlinarith
  have hn1 : ‖s + 1‖ ≤ 1021 / 100 := by
    refine hup (s + 1) _ (by norm_num) ?_
    simp only [add_re, add_im, one_re, one_im, hre, him]
    nlinarith
  have hn2 : ‖s + 2‖ ≤ 1045 / 100 := by
    refine hup (s + 2) _ (by norm_num) ?_
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]
    nlinarith
  have hn3 : ‖s + 3‖ ≤ 1078 / 100 := by
    refine hup (s + 3) _ (by norm_num) ?_
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]
    nlinarith
  have hsm1 : (15 / 2 : ℝ) ≤ ‖s - 1‖ := by
    by_contra hc
    rw [not_le] at hc
    have := hsq (s - 1)
    simp only [sub_re, sub_im, one_re, one_im, hre, him] at this
    nlinarith [norm_nonneg (s - 1)]
  have hp3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1005 / 100 * (1021 / 100) * (1045 / 100) := by
    have h := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
    exact mul_le_mul h hn2 (norm_nonneg _) (by norm_num)
  have hp4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1005 / 100 * (1021 / 100) * (1045 / 100) * (1078 / 100) := by
    have h := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul h hn2 (norm_nonneg _) (by norm_num)
    exact mul_le_mul h2 hn3 (norm_nonneg _) (by norm_num)
  -- `3 ^ (-1/2) ≤ 15/26`, from `sqrt 3 ≥ 26/15`
  have hr3 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 250 / 433 := by
    have hpos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3, h]
    have hmul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      exact inv_mul_cancel₀ (by positivity)
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs3)]
  -- the power `3 ^ (-Re s - 3) ≤ 5/234`
  have h3pow : (3 : ℝ) ^ (-s.re - 3) ≤ 250 / 11691 := by
    have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
      rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h1 : (3 : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), h27]
    rw [h1]
    have h2 : (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hre]
      linarith
    linarith
  -- the remainder bound `B ≤ 99/1000`
  have hB : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 99 / 1000 := by
    have h3r : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3r]
    have hden : (0 : ℝ) < 720 * (s.re + 3) := by rw [hre]; linarith
    rw [div_le_iff₀ hden]
    have hstep : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * (3 : ℝ) ^ (-s.re - 3) ≤
        1005 / 100 * (1021 / 100) * (1045 / 100) * (1078 / 100) * (250 / 11691) :=
      mul_le_mul hp4 h3pow (by positivity) (by norm_num)
    have hnum : 1005 / 100 * (1021 / 100) * (1045 / 100) * (1078 / 100) * (250 / 11691) ≤
        99 / 1000 * (720 * (s.re + 3)) := by
      rw [hre]
      linarith
    linarith
  -- the polar form of `2 ^ (-s)` and its real part
  have hpolar : (2 : ℂ) ^ (-s) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) := by
    have h := cpow_neg_strip (x := 2) (by norm_num) σ t
    rw [Complex.ofReal_ofNat] at h
    exact h
  have hcos : 0 ≤ Real.cos (t * Real.log 2) := by
    have hl1 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl2 : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hπ1 := Real.pi_gt_d2
    have hπ2 := Real.pi_lt_d2
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  have h2re : ((2 : ℂ) ^ (-s)).re = (2 : ℝ) ^ (-σ) * Real.cos (t * Real.log 2) := by
    rw [hpolar, Complex.re_ofReal_mul]
    have hEre : (((Real.cos (t * Real.log 2) : ℝ) : ℂ) - ((Real.sin (t * Real.log 2) : ℝ) : ℂ) * I).re =
        Real.cos (t * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        sub_zero]
    rw [hEre]
  have hE2 : 0 ≤ ((2 : ℂ) ^ (-s)).re := by
    rw [h2re]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hcos
  -- the bracket `c(s)` and its norm
  have hcC : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440‖ ≤ 31 / 25 := by
    set z : ℂ := (1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hz
    have a1 : ‖z‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ :=
      norm_sub_le _ _
    have a2 : ‖(1 / 2 : ℂ) + 3 / (s - 1) + s / 36‖ ≤ ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ + ‖s / 36‖ :=
      norm_add_le _ _
    have a3 : ‖(1 / 2 : ℂ) + 3 / (s - 1)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖3 / (s - 1)‖ := norm_add_le _ _
    have b1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat]
    have b2 : ‖3 / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have b3 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have b4 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have d2 : ‖3 / (s - 1)‖ ≤ 2 / 5 := by
      rw [b2, div_le_iff₀ (by linarith)]
      linarith
    have d3 : ‖s / 36‖ ≤ 1005 / 3600 := by
      rw [b3, div_le_iff₀ (by norm_num)]
      linarith
    have d4 : ‖s * (s + 1) * (s + 2) / 19440‖ ≤ 6 / 100 := by
      rw [b4, div_le_iff₀ (by norm_num : (0 : ℝ) < 19440)]
      linarith
    rw [b1] at a3
    rw [b3] at a2
    rw [b4] at a1
    linarith [norm_nonneg (s * (s + 1) * (s + 2) / 19440)]
  have h3norm : ‖(3 : ℂ) ^ (-s)‖ ≤ 250 / 433 := by
    have h1 : ‖(3 : ℂ) ^ (-s)‖ = (3 : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_ofNat]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
      simp [Complex.neg_re, hre]
    rw [h1]
    have h2 : (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hb3C : ‖(3 : ℂ) ^ (-s) * ((1 / 2 : ℂ) + 3 / (s - 1) + s / 36 -
      s * (s + 1) * (s + 2) / 19440)‖ ≤ 250 / 433 * (31 / 25) := by
    rw [norm_mul]
    exact mul_le_mul h3norm hcC (norm_nonneg _) (by norm_num)
  -- the main term into the three pieces
  have hMform : M = 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) *
      ((1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440) := by
    have h3n : ((3 : ℕ) : ℂ) = 3 := by norm_num
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    have e1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
      rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h3, Complex.cpow_one]
    have e2 : (3 : ℂ) ^ (-s - 1) = (3 : ℂ) ^ (-s) / 3 := by
      rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
    have e3 : (3 : ℂ) ^ (-s - 3) = (3 : ℂ) ^ (-s) / 27 := by
      rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
      norm_num
    have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) =
        1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) := by
      have hz0 : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
      rw [Complex.cpow_neg, Complex.cpow_neg]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, hz0, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
    rw [hMdef, hsum, h3n, e1, e2, e3]
    field_simp
    ring
  have hreM : (71 / 250 : ℝ) ≤ M.re := by
    set C : ℂ := (1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 with hC
    have hCsame : C = (1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440 :=
      hC
    have hnormC : ‖C‖ ≤ 31 / 25 := hCsame ▸ hcC
    have hbC : ‖(3 : ℂ) ^ (-s) * C‖ ≤ 250 / 433 * (31 / 25) := hCsame ▸ hb3C
    have hsplit : (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) * C).re =
        1 + ((2 : ℂ) ^ (-s)).re + ((3 : ℂ) ^ (-s) * C).re := by
      simp [Complex.add_re]
    rw [hMform, hCsame, hsplit, h2re]
    have h1 := Complex.abs_re_le_norm ((3 : ℂ) ^ (-s) *
      ((1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440))
    have h2 := neg_abs_le ((3 : ℂ) ^ (-s) *
      ((1 / 2 : ℂ) + 3 / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)).re
    have h3 := mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-σ)) hcos
    linarith
  have hMnorm : (71 / 250 : ℝ) ≤ ‖M‖ :=
    le_trans hreM (Complex.re_le_norm M)
  linarith [hB, hMnorm]

/-- `cos (2π/3) = -1/2`. -/
private lemma cos_two_pi_div_three' : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- `cos y ≥ -1/2` on `[0, 2π/3]`. -/
private lemma cos_ge_neg_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 * Real.pi / 3) :
    -(1 / 2 : ℝ) ≤ Real.cos y := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rwa [cos_two_pi_div_three'] at h

/-- `cos y ≥ 1/2` for `|y| ≤ π/3`. -/
private lemma cos_ge_half {y : ℝ} (h : |y| ≤ Real.pi / 3) : (1 / 2 : ℝ) ≤ Real.cos y := by
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) h
  rwa [Real.cos_pi_div_three, Real.cos_abs] at h2

/-- `cos (4π - x) = cos x`. -/
private lemma cos_four_pi_sub (x : ℝ) : Real.cos (4 * Real.pi - x) = Real.cos x := by
  have e : 4 * Real.pi - x = -x + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- `(3 : ℝ) ^ (-1/2) ≤ 250/433`. -/
private lemma three_rpow_neg_half_le : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 250 / 433 := by
  have hpos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3, h]
  have hmul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs3)]

/-- `(2 : ℝ) ^ (-1/2) ≤ 7072/10000`. -/
private lemma two_rpow_neg_half_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7072 / 10000 := by
  have hpos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hs2 : (7071 / 5000 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2, h]
  have hmul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs2)]

/-! ## Transplanted box proofs for the three middle boxes

The three theorems below are the bodies of `S16ZetaStripTwelveThirteen.lean`,
`S16ZetaStripThirteen27Half.lean` and `S16ZetaStrip27Half.lean` on main (each sorry-free there),
restated as private theorems here so that this file needs no import of them (each of those files
imports this one, so an import would be a cycle). -/

/-- The polar form `x^{-s} = x^{-Re s}(cos(Im s · log x) - i sin(Im s · log x))` for real
`x > 0`, copied from `S16ZetaStripSevenHalfTen.cpow_neg_polar` on main. -/
private lemma cpow_neg_polar {x : ℝ} (hx : 0 < x) (s : ℂ) :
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

/- ===== transplanted from S16ZetaStripTwelveThirteen.lean (main, sorry-free) ===== -/
set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `12 < Im s ≤ 13`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
private theorem zeta_box_EM4_three_gt_twelve_thirteen {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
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
private theorem zeta_box_EM4_three_main_gt_twelve_thirteen {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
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
private theorem riemannZeta_ne_zero_right_half_twelve_thirteen {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_twelve_thirteen h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_twelve_thirteen`, exactly its statement.
No open step. -/
private theorem zeta_right_strip_ne_zero_twelve_thirteen_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_twelve_thirteen h0.le h1 ht0 ht



/- ===== transplanted from S16ZetaStripThirteen27Half.lean (main, sorry-free) ===== -/
set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 3` on the box `1/2 ≤ Re s < 1`, `13 < Im s ≤ 27/2`: the
main term `1 + 2^{-s} + 3^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 3^{-Re s - 3} / (720 (Re s + 3))`. -/
private theorem zeta_box_EM4_three_gt_thirteen_27_2 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 13 < s.im) (ht : s.im ≤ 27 / 2) :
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
  have ht2 : s.im ^ 2 ≤ 729 / 4 := by nlinarith
  have ht2' : (169 : ℝ) ≤ s.im ^ 2 := by nlinarith
  have ht3 : s.im ^ 3 ≤ 19683 / 8 := by nlinarith
  have hr2 : s.re ^ 2 ≤ 1 := by nlinarith
  have hr3 : s.re ^ 3 ≤ 1 := by nlinarith
  -- the norms of the linear factors
  have b0 : ‖s‖ ≤ 1354 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have b1 : ‖s + 1‖ ≤ 1365 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have b2 : ‖s + 2‖ ≤ 1383 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have b3 : ‖s + 3‖ ≤ 1409 / 100 := hup _ _ (by norm_num) (by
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
  have hr2 : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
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
  have hθ2lo : 13 * (0.6931 : ℝ) ≤ s.im * Real.log 2 :=
    mul_le_mul ht0.le hl1.le (by norm_num) (by linarith)
  have hθ2hi : s.im * Real.log 2 ≤ 27 / 2 * (0.6932 : ℝ) :=
    mul_le_mul ht hl2.le (by linarith) (by norm_num)
  have hθ3lo : 13 * (1.0952 : ℝ) ≤ s.im * Real.log 3 :=
    mul_le_mul ht0.le hl3a (by norm_num) (by linarith)
  have hθ3hi : s.im * Real.log 3 ≤ 27 / 2 * (1.1023 : ℝ) :=
    mul_le_mul ht hl3b (by linarith) (by norm_num)
  -- the first two terms: cos + sin = √2 sin(θ + π/4), and sin(θ + π/4) ≥ -0.72
  have hid : Real.sqrt 2 * Real.sin (s.im * Real.log 2 + Real.pi / 4) =
      Real.cos (s.im * Real.log 2) + Real.sin (s.im * Real.log 2) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination ((Real.sin (s.im * Real.log 2) + Real.cos (s.im * Real.log 2)) / 2) * h22
  have hsin2 : -(720 / 1000 : ℝ) ≤ Real.sin (s.im * Real.log 2 + Real.pi / 4) := by
    have e : Real.sin (s.im * Real.log 2 + Real.pi / 4) =
        -Real.sin (s.im * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) := by
      rw [Real.sin_sub_pi, Real.sin_sub_two_pi, neg_neg]
    rw [e]
    rcases le_or_gt 0 (s.im * Real.log 2 + Real.pi / 4 - 2 * Real.pi - Real.pi) with hy | hy
    · have := Real.sin_le hy
      linarith
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hy (by linarith)
      linarith
  have hfirst : -(720 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-s.re) *
      (Real.cos (s.im * Real.log 2) + Real.sin (s.im * Real.log 2)) := by
    rw [← hid]
    have := mul_nonneg hk0 (show 0 ≤ Real.sin (s.im * Real.log 2 + Real.pi / 4) + 720 / 1000 by
      linarith)
    nlinarith
  -- the angle s.im log 3
  have hsin3 : Real.sqrt 2 / 2 ≤ Real.sin (s.im * Real.log 3) := by
    have e : Real.sin (s.im * Real.log 3) =
        Real.cos (|s.im * Real.log 3 - 2 * Real.pi - 2 * Real.pi - Real.pi / 2|) := by
      rw [Real.cos_abs, Real.cos_sub_pi_div_two, Real.sin_sub_two_pi, Real.sin_sub_two_pi]
    rw [e, ← Real.cos_pi_div_four]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]
    constructor <;> linarith
  have hcos3 : -(Real.sqrt 2 / 2) ≤ Real.cos (s.im * Real.log 3) := by
    have hval : Real.cos (Real.pi - Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_four]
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
  have hD1 : (169 : ℝ) ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hD2 : 13 * s.im ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith [sq_nonneg (s.re - 1)]
  have hD3 : (s.re - 1) ^ 2 + s.im ^ 2 ≤ 365 / 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s.re - 1 / 2 by linarith)
      (show (0 : ℝ) ≤ 3 / 2 - s.re by linarith)]
  have hwre_lo : -(1 / 72 : ℝ) ≤ w.re := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(1 / 72) - w.re by linarith)
      (show (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 by linarith)]
  have hwim_hi : w.im ≤ -(1 / 5) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < w.im + 1 / 5 by linarith)
      (show (0 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 by linarith)]
  have hwim_lo : -(3 / 13 : ℝ) ≤ w.im := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -(3 / 13) - w.im by linarith)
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
  have hqim0 : q.im ≤ -2054 := by
    rw [hqim]
    have hA : s.im * (3 * s.re ^ 2 + 6 * s.re + 2) ≤ s.im * 11 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have hB : s.im * 169 ≤ s.im * s.im ^ 2 := mul_le_mul_of_nonneg_left ht2' (by linarith)
    nlinarith
  have hqim1 : -(19683 / 8 : ℝ) ≤ q.im := by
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
  have hci2 : (235 / 1000 : ℝ) ≤ c.im := by rw [hcim]; linarith
  -- the remainder side
  have n0 := norm_nonneg s
  have n1 := norm_nonneg (s + 1)
  have n2 := norm_nonneg (s + 2)
  have n3 := norm_nonneg (s + 3)
  have q2 : ‖s‖ * ‖s + 1‖ ≤ 1354 / 100 * (1365 / 100) := mul_le_mul b0 b1 n1 (by norm_num)
  have q3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1354 / 100 * (1365 / 100) * (1383 / 100) :=
    mul_le_mul q2 b2 n2 (by norm_num)
  have q4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1354 / 100 * (1365 / 100) * (1383 / 100) * (1409 / 100) :=
    mul_le_mul q3 b3 n3 (by norm_num)
  have hL : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 53 / 100 * (3 : ℝ) ^ (-s.re) := by
    rw [hpw, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right q4 (show 0 ≤ (3 : ℝ) ^ (-s.re) / 27 by positivity)
    nlinarith [mul_nonneg ha3pos.le (show (0 : ℝ) ≤ s.re - 1 / 2 by linarith)]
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
    (show 0 ≤ Real.cos (s.im * Real.log 3) + Real.sqrt 2 / 2 by linarith)
  have P2 := mul_nonneg (show 0 ≤ c.re + c.im by linarith)
    (show 0 ≤ Real.sin (s.im * Real.log 3) - Real.sqrt 2 / 2 by linarith)
  have hbr : Real.sqrt 2 * c.im ≤ (c.re - c.im) * Real.cos (s.im * Real.log 3) +
      (c.re + c.im) * Real.sin (s.im * Real.log 3) := by
    linarith
  have hpr : (1414 / 1000 : ℝ) * (235 / 1000) ≤ Real.sqrt 2 * c.im :=
    mul_le_mul hr2 hci2 (by norm_num) (Real.sqrt_nonneg 2)
  have hpr2 : (3 : ℝ) ^ (-s.re) * (1414 / 1000 * (235 / 1000)) ≤
      (3 : ℝ) ^ (-s.re) * ((c.re - c.im) * Real.cos (s.im * Real.log 3) +
      (c.re + c.im) * Real.sin (s.im * Real.log 3)) :=
    mul_le_mul_of_nonneg_left (le_trans hpr hbr) ha3pos.le
  have hD : 4 / 5 * (3 : ℝ) ^ (-s.re) ≤ Mn.re - Mn.im := by
    rw [hMre, hMim]
    linarith [hfirst, hpr2, ha3]
  by_contra hcon
  rw [not_lt] at hcon
  have hMle : ‖Mn‖ ≤ 53 / 100 * (3 : ℝ) ^ (-s.re) := le_trans hcon hL
  have q1 : ‖Mn‖ ^ 2 ≤ (53 / 100 * (3 : ℝ) ^ (-s.re)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg Mn) hMle 2
  have q2' : (4 / 5 * (3 : ℝ) ^ (-s.re)) ^ 2 ≤ (Mn.re - Mn.im) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD 2
  have q3' : (Mn.re - Mn.im) ^ 2 + (Mn.re + Mn.im) ^ 2 = 2 * (Mn.re ^ 2 + Mn.im ^ 2) := by ring
  have q4' := sq_nonneg (Mn.re + Mn.im)
  have q5 := hsq Mn
  have q6 : 0 < ((3 : ℝ) ^ (-s.re)) ^ 2 := by positivity
  rw [mul_pow] at q1 q2'
  norm_num at q1 q2'
  linarith

/-- The inequality of `zeta_box_EM4_three_gt_thirteen_27_2` in the form the criterion
`ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt` takes at `N = 3`. The powers `3^{1-s}`,
`3^{-s-1}`, `3^{-s-3}` are `3 · 3^{-s}`, `3^{-s}/3`, `3^{-s}/27`. -/
private theorem zeta_box_EM4_three_main_gt_thirteen_27_2 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
    (ht0 : 13 < s.im) (ht : s.im ≤ 27 / 2) :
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
  have key := zeta_box_EM4_three_gt_thirteen_27_2 h0 h1 ht0 ht
  rw [hsum, e0, e1, e2, e3]
  convert key using 2
  ring

/-- The box `1/2 ≤ Re < 1`, `13 < Im ≤ 27/2` has no zero of zeta. Book Part I section 3.7.3.3
page 86 with [Edw74, section 6.1]. No open step. -/
private theorem riemannZeta_ne_zero_right_half_thirteen_27_2 {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 13 < ρ.im) (ht : ρ.im ≤ 27 / 2) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_three_main_gt_thirteen_27_2 h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_thirteen_27_2`, exactly its statement.
No open step. -/
private theorem zeta_right_strip_ne_zero_thirteen_27_2_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 13 < ρ.im) (ht : ρ.im ≤ 27 / 2) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_thirteen_27_2 h0.le h1 ht0 ht



/- ===== transplanted from S16ZetaStrip27Half.lean (main, sorry-free) ===== -/
set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 4` on the box `1/2 ≤ Re s < 1`, `27/2 < Im s ≤ 55/4`: the
main term `1 + 2^{-s} + 3^{-s} + 2^{-s} 2^{-s} c(s)` beats the remainder bound
`|s||s+1||s+2||s+3| 4^{-Re s - 3} / (720 (Re s + 3))`. -/
private theorem zeta_box_EM4_four_gt_27_2_55_4 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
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
private theorem zeta_box_EM4_four_main_gt_27_2_55_4 {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1)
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
private theorem riemannZeta_ne_zero_right_half_27_2_55_4 {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; norm_num at h1
  exact ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 4) (by norm_num) ρ (by linarith) hρ1
    (zeta_box_EM4_four_main_gt_27_2_55_4 h0 h1 ht0 ht)

/-- `S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_27_2_55_4`, exactly its statement.
No open step. -/
private theorem zeta_right_strip_ne_zero_27_2_55_4_proved {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_right_half_27_2_55_4 h0.le h1 ht0 ht



set_option maxHeartbeats 1000000 in
/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `10 < Im ≤ 12`. Class MEDIUM. Method of the line range
`ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_ten_twelve`, `N = 3`, certificate the real part.
Screen: `Re M ≥ 0.96`, `B ≤ 0.19`. -/
theorem zeta_right_strip_ne_zero_ten_twelve {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 10 < ρ.im) (ht : ρ.im ≤ 12) : riemannZeta ρ ≠ 0 := by
  obtain ⟨σ, t, hσt⟩ : ∃ σ t : ℝ, ρ = (σ : ℂ) + (t : ℂ) * I :=
    ⟨ρ.re, ρ.im, by apply Complex.ext <;> simp⟩
  subst hσt
  have hσ0 : 1 / 2 < σ := by simpa using h0
  have hσ1 : σ < 1 := by simpa using h1
  have ht0' : 10 < t := by simpa using ht0
  have ht12 : t ≤ 12 := by simpa using ht
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hs
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hs0 : s ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    rw [hre] at this
    simp at this
    linarith
  have hsp1 : s ≠ 1 := by
    intro hh
    have := congrArg Complex.re hh
    rw [hre] at this
    simp at this
    linarith
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hsp1
  have hsre : 0 < s.re := by rw [hre]; linarith
  refine ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 3) (by norm_num) s hsre
    hsp1 ?_
  set M : ℂ := (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) +
        ((3 : ℕ) : ℂ) ^ (1 - s) / (s - 1) - ((3 : ℕ) : ℂ) ^ (-s) / 2 +
        s * ((3 : ℕ) : ℂ) ^ (-s - 1) / 12 -
        s * (s + 1) * (s + 2) / 720 * ((3 : ℕ) : ℂ) ^ (-s - 3) with hMdef
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have hσ2 : σ ^ 2 < 1 := by nlinarith [hσ0, hσ1]
  have ht2 : t ^ 2 ≤ 144 := by nlinarith [ht0', ht12]
  have hn0 : ‖s‖ ≤ 1205 / 100 := by
    refine hup s _ (by norm_num) ?_
    rw [hre, him]
    nlinarith
  have hn1 : ‖s + 1‖ ≤ 1217 / 100 := by
    refine hup (s + 1) _ (by norm_num) ?_
    simp only [add_re, add_im, one_re, one_im, hre, him]
    nlinarith
  have hn2 : ‖s + 2‖ ≤ 1237 / 100 := by
    refine hup (s + 2) _ (by norm_num) ?_
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]
    nlinarith
  have hn3 : ‖s + 3‖ ≤ 1265 / 100 := by
    refine hup (s + 3) _ (by norm_num) ?_
    simp only [add_re, add_im, re_ofNat, im_ofNat, hre, him]
    nlinarith
  have hsm1 : (10 : ℝ) ≤ ‖s - 1‖ := by
    by_contra hc
    rw [not_le] at hc
    have := hsq (s - 1)
    simp only [sub_re, sub_im, one_re, one_im, hre, him] at this
    nlinarith [norm_nonneg (s - 1)]
  have hp3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 1205 / 100 * (1217 / 100) * (1237 / 100) := by
    have h := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
    exact mul_le_mul h hn2 (norm_nonneg _) (by norm_num)
  have hp4 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤
      1205 / 100 * (1217 / 100) * (1237 / 100) * (1265 / 100) := by
    have h := mul_le_mul hn0 hn1 (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul h hn2 (norm_nonneg _) (by norm_num)
    exact mul_le_mul h2 hn3 (norm_nonneg _) (by norm_num)
  have h3pow : (3 : ℝ) ^ (-s.re - 3) ≤ 250 / 11691 := by
    have h27 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
      rw [show (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h1 : (3 : ℝ) ^ (-s.re - 3) = (3 : ℝ) ^ (-s.re) / 27 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), h27]
    rw [h1]
    have h2 : (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hre]
      linarith
    linarith [three_rpow_neg_half_le]
  have hB : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ((3 : ℕ) : ℝ) ^ (-s.re - 3) /
      (720 * (s.re + 3)) ≤ 1 / 5 := by
    have h3r : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3r]
    have hden : (0 : ℝ) < 720 * (s.re + 3) := by rw [hre]; linarith
    rw [div_le_iff₀ hden]
    have hstep : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * (3 : ℝ) ^ (-s.re - 3) ≤
        1205 / 100 * (1217 / 100) * (1237 / 100) * (1265 / 100) * (250 / 11691) :=
      mul_le_mul hp4 h3pow (by positivity) (by norm_num)
    have hnum : 1205 / 100 * (1217 / 100) * (1237 / 100) * (1265 / 100) * (250 / 11691) ≤
        1 / 5 * (720 * (s.re + 3)) := by
      rw [hre]
      nlinarith
    linarith
  -- coefficient bounds on `2 ^ (-σ)` and `3 ^ (-σ)`
  have h3lo : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-σ) := by
    have h : (3 : ℝ) ^ (-(1 : ℝ)) < (3 : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h
    linarith
  have h3hi : (3 : ℝ) ^ (-σ) ≤ 250 / 433 := by
    have h : (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith [three_rpow_neg_half_le]
  have h2hi : (2 : ℝ) ^ (-σ) ≤ 7072 / 10000 := by
    have h : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith [two_rpow_neg_half_le]
  -- the polar forms and the real parts of the two single terms
  have hpolar2 : (2 : ℂ) ^ (-s) = (((2 : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((Real.cos (t * Real.log 2) : ℝ) - (Real.sin (t * Real.log 2) : ℝ) * I) := by
    have h := cpow_neg_strip (x := 2) (by norm_num) σ t
    rw [Complex.ofReal_ofNat] at h
    exact h
  have hpolar3 : (3 : ℂ) ^ (-s) = (((3 : ℝ) ^ (-σ) : ℝ) : ℂ) *
      ((Real.cos (t * Real.log 3) : ℝ) - (Real.sin (t * Real.log 3) : ℝ) * I) := by
    have h := cpow_neg_strip (x := 3) (by norm_num) σ t
    rw [Complex.ofReal_ofNat] at h
    exact h
  have h2re : ((2 : ℂ) ^ (-s)).re = (2 : ℝ) ^ (-σ) * Real.cos (t * Real.log 2) := by
    rw [hpolar2, Complex.re_ofReal_mul]
    have hEre : (((Real.cos (t * Real.log 2) : ℝ) : ℂ) -
        ((Real.sin (t * Real.log 2) : ℝ) : ℂ) * I).re = Real.cos (t * Real.log 2) := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        sub_zero]
    rw [hEre]
  have h3re : ((3 : ℂ) ^ (-s) / 2).re = (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) / 2 := by
    have h3 : ((3 : ℂ) ^ (-s)).re = (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) := by
      rw [hpolar3, Complex.re_ofReal_mul]
      have hEre : (((Real.cos (t * Real.log 3) : ℝ) : ℂ) -
          ((Real.sin (t * Real.log 3) : ℝ) : ℂ) * I).re = Real.cos (t * Real.log 3) := by
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, sub_zero]
      rw [hEre]
    have hhalf : (3 : ℂ) ^ (-s) / 2 = (3 : ℂ) ^ (-s) * ((1 / 2 : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, show ((2 : ℂ))⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num]
    rw [hhalf, Complex.mul_re, h3]
    simp
    ring
  -- the bracket `R` and its norm
  have hR : ‖(3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440‖ ≤ 73 / 100 := by
    have a1 : ‖(3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440‖ ≤
        ‖(3 : ℂ) / (s - 1) + s / 36‖ + ‖s * (s + 1) * (s + 2) / 19440‖ := norm_sub_le _ _
    have a2 : ‖(3 : ℂ) / (s - 1) + s / 36‖ ≤ ‖(3 : ℂ) / (s - 1)‖ + ‖s / 36‖ := norm_add_le _ _
    have b1 : ‖(3 : ℂ) / (s - 1)‖ = 3 / ‖s - 1‖ := by rw [norm_div, Complex.norm_ofNat]
    have b2 : ‖s / 36‖ = ‖s‖ / 36 := by rw [norm_div, Complex.norm_ofNat]
    have b3 : ‖s * (s + 1) * (s + 2) / 19440‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 19440 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have d1 : ‖(3 : ℂ) / (s - 1)‖ ≤ 3 / 10 := by
      rw [b1, div_le_iff₀ (by linarith)]
      linarith
    have d2 : ‖s / 36‖ ≤ 1205 / 3600 := by
      rw [b2, div_le_iff₀ (by norm_num)]
      linarith
    have d3 : ‖s * (s + 1) * (s + 2) / 19440‖ ≤ 94 / 1000 := by
      rw [b3, div_le_iff₀ (by norm_num : (0 : ℝ) < 19440)]
      linarith
    rw [b1, b2] at a2
    rw [b3] at a1
    linarith [norm_nonneg (s * (s + 1) * (s + 2) / 19440)]
  -- the main term in the split form
  have hMform : M = 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) / 2 +
      (3 : ℂ) ^ (-s) * ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440) := by
    have h3n : ((3 : ℕ) : ℂ) = 3 := by norm_num
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    have e1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
      rw [show (1 - s) = 1 + -s by ring, Complex.cpow_add _ _ h3, Complex.cpow_one]
    have e2 : (3 : ℂ) ^ (-s - 1) = (3 : ℂ) ^ (-s) / 3 := by
      rw [Complex.cpow_sub _ _ h3, Complex.cpow_one]
    have e3 : (3 : ℂ) ^ (-s - 3) = (3 : ℂ) ^ (-s) / 27 := by
      rw [Complex.cpow_sub _ _ h3, Complex.cpow_ofNat]
      norm_num
    have hsum : (∑ n ∈ Finset.range (3 + 1), 1 / (n : ℂ) ^ s) =
        1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) := by
      have hz0 : (0 : ℂ) ^ s = 0 := Complex.zero_cpow hs0
      rw [Complex.cpow_neg, Complex.cpow_neg]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, hz0, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
    rw [hMdef, hsum, h3n, e1, e2, e3]
    field_simp
    ring
  have hsplit : (1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) / 2 +
      (3 : ℂ) ^ (-s) * ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)).re =
      1 + ((2 : ℂ) ^ (-s)).re + ((3 : ℂ) ^ (-s) / 2).re +
        ((3 : ℂ) ^ (-s) * ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)).re := by
    simp [Complex.add_re]
  have hRpart : ((3 : ℂ) ^ (-s) * ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)).re ≥
      -(250 / 433 * (73 / 100)) := by
    have h1 : ‖(3 : ℂ) ^ (-s) * ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)‖ ≤
        250 / 433 * (73 / 100) := by
      rw [norm_mul]
      have h3n : ‖(3 : ℂ) ^ (-s)‖ ≤ 250 / 433 := by
        rw [← Complex.ofReal_ofNat]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hs1 : (-s).re = -σ := by simp [Complex.neg_re, hre]
        rw [hs1]
        exact h3hi
      exact mul_le_mul h3n hR (norm_nonneg _) (by norm_num)
    have h2 := Complex.abs_re_le_norm ((3 : ℂ) ^ (-s) *
      ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440))
    have h3' := neg_abs_le ((3 : ℂ) ^ (-s) *
      ((3 : ℂ) / (s - 1) + s / 36 - s * (s + 1) * (s + 2) / 19440)).re
    linarith
  -- the two ranges of the ordinate
  by_cases htA : t ≤ 1133 / 100
  · -- `10 < t ≤ 11.33`: `cos (t log 2) ≥ 0`, `cos (t log 3) ≥ -1/2`
    have hlog3lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    have hlog3hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
    have hcos2 : 0 ≤ Real.cos (t * Real.log 2) := by
      have h1 : 10 * (0.6931471803 : ℝ) ≤ t * Real.log 2 := by
        nlinarith [ht0', Real.log_two_gt_d9]
      have h2 : t * Real.log 2 ≤ (1133 / 100) * (0.6931471808 : ℝ) := by
        nlinarith [htA, Real.log_two_lt_d9]
      have h3 : 3 * Real.pi / 2 ≤ t * Real.log 2 := by nlinarith [Real.pi_lt_d6]
      have h4 : t * Real.log 2 ≤ 5 * Real.pi / 2 := by nlinarith [Real.pi_gt_d6]
      rw [← Real.cos_sub_two_pi]
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith
    have hcos3 : -(1 / 2 : ℝ) ≤ Real.cos (t * Real.log 3) := by
      have h1 : 10 * (1.0986122885 : ℝ) ≤ t * Real.log 3 := by
        nlinarith [ht0', hlog3lo]
      have h2 : t * Real.log 3 ≤ (1133 / 100) * (1.0986122888 : ℝ) := by
        nlinarith [htA, hlog3hi]
      have hy0 : 0 ≤ 4 * Real.pi - t * Real.log 3 := by nlinarith [Real.pi_gt_d6]
      have hy1 : 4 * Real.pi - t * Real.log 3 ≤ 2 * Real.pi / 3 := by nlinarith [Real.pi_lt_d6]
      rw [← cos_four_pi_sub]
      exact cos_ge_neg_half hy0 hy1
    have hMr : (43 / 100 : ℝ) ≤ M.re := by
      rw [hMform, hsplit, h2re, h3re]
      have hc2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-σ) * Real.cos (t * Real.log 2) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) hcos2
      have hstep : ((3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) / 2) ≥ -(125 / 866) := by
        have h1 : (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) ≥ (3 : ℝ) ^ (-σ) * (-(1 / 2)) :=
          mul_le_mul_of_nonneg_left hcos3
            (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _))
        have h2 : (3 : ℝ) ^ (-σ) * (-(1 / 2)) ≥ (250 / 433) * (-(1 / 2)) := by
          nlinarith [h3hi]
        linarith
      linarith [hRpart, hc2, hstep]
    have hMnorm : (43 / 100 : ℝ) ≤ ‖M‖ := le_trans hMr (Complex.re_le_norm M)
    linarith [hB, hMnorm]
  · -- `11.33 < t ≤ 12`: `cos (t log 2) ≥ -1/2`, `cos (t log 3) ≥ 1/2`
    rw [not_le] at htA
    have hlog3lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    have hlog3hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
    have hcos2 : -(1 / 2 : ℝ) ≤ Real.cos (t * Real.log 2) := by
      have h1 : (1133 / 100) * (0.6931471803 : ℝ) ≤ t * Real.log 2 := by
        nlinarith [htA.le, Real.log_two_gt_d9]
      have h2 : t * Real.log 2 ≤ 12 * (0.6931471808 : ℝ) := by
        nlinarith [ht12, Real.log_two_lt_d9]
      have hy0 : 0 ≤ t * Real.log 2 - 2 * Real.pi := by nlinarith [Real.pi_lt_d6]
      have hy1 : t * Real.log 2 - 2 * Real.pi ≤ 2 * Real.pi / 3 := by nlinarith [Real.pi_gt_d6]
      rw [← Real.cos_sub_two_pi]
      exact cos_ge_neg_half hy0 hy1
    have hcos3 : (1 / 2 : ℝ) ≤ Real.cos (t * Real.log 3) := by
      have h1 : (1133 / 100) * (1.0986122885 : ℝ) ≤ t * Real.log 3 := by
        nlinarith [htA.le, hlog3lo]
      have h2 : t * Real.log 3 ≤ 12 * (1.0986122888 : ℝ) := by
        nlinarith [ht12, hlog3hi]
      have hy0 : -(Real.pi / 3) ≤ t * Real.log 3 - 4 * Real.pi := by nlinarith [Real.pi_lt_d6]
      have hy1 : t * Real.log 3 - 4 * Real.pi ≤ Real.pi / 3 := by nlinarith [Real.pi_gt_d6]
      have e : Real.cos (t * Real.log 3) = Real.cos (t * Real.log 3 - 4 * Real.pi) := by
        rw [show (4 : ℝ) * Real.pi = (2 : ℤ) * (2 * Real.pi) by push_cast; ring]
        exact (Real.cos_sub_int_mul_two_pi (t * Real.log 3) 2).symm
      rw [e]
      exact cos_ge_half (by rw [abs_le]; constructor <;> linarith)
    have hMr : (30 / 100 : ℝ) ≤ M.re := by
      rw [hMform, hsplit, h2re, h3re]
      have hstep2 : (2 : ℝ) ^ (-σ) * Real.cos (t * Real.log 2) ≥ -(3536 / 10000) := by
        have h1 : (2 : ℝ) ^ (-σ) * Real.cos (t * Real.log 2) ≥ (2 : ℝ) ^ (-σ) * (-(1 / 2)) :=
          mul_le_mul_of_nonneg_left hcos2
            (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
        have h2 : (2 : ℝ) ^ (-σ) * (-(1 / 2)) ≥ (7072 / 10000) * (-(1 / 2)) := by
          nlinarith [h2hi]
        linarith
      have hstep3 : (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) / 2 ≥ 1 / 12 := by
        have h1 : (3 : ℝ) ^ (-σ) * Real.cos (t * Real.log 3) ≥ (1 / 3) * (1 / 2) := by
          have := mul_le_mul h3lo hcos3 (by norm_num) (by positivity)
          linarith
        linarith
      linarith [hRpart]
    have hMnorm : (30 / 100 : ℝ) ≤ ‖M‖ := le_trans hMr (Complex.re_le_norm M)
    linarith [hB, hMnorm]

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `12 < Im ≤ 13`. Class MEDIUM. Method of the line range
`ZetaLineTwelveThirteen1129.zeta_line_EM4_three_trig_gt_twelve_thirteen`, `N = 3`, certificate
real part minus imaginary part. Screen: `(Re M - Im M)/√2 ≥ 0.70`, `B ≤ 0.26`. -/
theorem zeta_right_strip_ne_zero_twelve_thirteen {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 := by
  exact riemannZeta_ne_zero_right_half_twelve_thirteen h0.le h1 ht0 ht
/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `13 < Im ≤ 27/2`. Class MEDIUM. Method of the line range
`ZetaLineThirteen1129.zeta_line_EM4_three_trig_gt_thirteen_27_2`. Screen at `N = 3`:
`(Re M - Im M)/√2 ≥ 0.43`, `B ≤ 0.30`; at `N = 4`: `-Im M ≥ 0.26`, `B ≤ 0.11`. -/
theorem zeta_right_strip_ne_zero_thirteen_27_2 {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 13 < ρ.im) (ht : ρ.im ≤ 27 / 2) : riemannZeta ρ ≠ 0 := by
  exact riemannZeta_ne_zero_right_half_thirteen_27_2 h0.le h1 ht0 ht
/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `27/2 < Im ≤ 55/4`. Class MEDIUM. Method of the line range
`ZetaLine27Half1129.zeta_line_EM4_four_trig_gt_27_2_55_4`, `N = 4`, certificate minus the
imaginary part. Screen at `N = 4`: `|M| ≥ 0.288`, `-Im M ≥ 0.15`, `B ≤ 0.117`; at `N = 5`:
`(Re M - Im M)/√2 ≥ 0.26`, `B ≤ 0.054`. -/
theorem zeta_right_strip_ne_zero_27_2_55_4 {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 := by
  exact riemannZeta_ne_zero_right_half_27_2_55_4 h0.le h1 ht0 ht
/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `55/4 < Im ≤ 14`. Class HARD, the same difficulty as the line LEAF
`ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen`: `|ζ| ≥ 0.1056`,
minimum at `1/2 + 14 i`. Screen at `N = 6`: `(Re M - Im M)/√2 ≥ 0.088`, `B ≤ 0.030`; at
`N = 8`: `0.089` against `0.011`. Needs enclosures of `log 2`, `log 3`, `log 5` to five
decimals and pieces in the ordinate. -/
theorem zeta_right_strip_ne_zero_55_4_fourteen {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) : riemannZeta ρ ≠ 0 := by
  sorry

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`3/5 ≤ Re < 1`, `14 < Im ≤ 14.13`, away from the first zero. Class HARD: `|ζ| ≥ 0.076` on the
box, but the main term turns by a quarter turn across it. Screen at `N = 5`: `Re M ≥ 0.078`,
`B ≤ 0.050`; at `N = 6`: `Re M ≥ 0.074`, `B ≤ 0.026`. Plain interval arithmetic with 8 pieces
in the abscissa and 4 in the ordinate still fails on one piece at `N = 5` with three Bernoulli
terms, so pieces finer than that or a monotonicity argument are needed. -/
theorem zeta_right_strip_ne_zero_fourteen_height_far {ρ : ℂ} (h0 : 3 / 5 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  sorry

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 3/5`, `14 < Im ≤ 14.13`, next to the first zero `1/2 + 14.134725 i`. Class HARD:
`|ζ|` falls to `0.0037` at the corner `1/2 + 14.13 i`. The certificate is the sign of the
line LEAF `zeta_line_ne_zero_fourteen_height`: the real part of `e^{i 80°} ζ(s)` is at least
`0.0037` on the closed box, since `ζ(s)` is close to `ζ'(ρ₁)(s - ρ₁)` and `Im s < Im ρ₁`.
Needs the Euler Maclaurin formula with three Bernoulli terms started at `N = 10`, remainder
bound `1.8e-4`. -/
theorem zeta_right_strip_ne_zero_fourteen_height_near {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 3 / 5) (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  sorry

/-- The open right half of the strip on `(15/2, 14.13]`, from the eight box LEAFs. -/
theorem zeta_right_strip_ne_zero_seven_half_height {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  by_cases h2 : ρ.im ≤ 10
  · exact zeta_right_strip_ne_zero_seven_half_ten h0 h1 ht0 h2
  by_cases h3 : ρ.im ≤ 12
  · exact zeta_right_strip_ne_zero_ten_twelve h0 h1 (not_le.mp h2) h3
  by_cases h4 : ρ.im ≤ 13
  · exact zeta_right_strip_ne_zero_twelve_thirteen h0 h1 (not_le.mp h3) h4
  by_cases h5 : ρ.im ≤ 27 / 2
  · exact zeta_right_strip_ne_zero_thirteen_27_2 h0 h1 (not_le.mp h4) h5
  by_cases h6 : ρ.im ≤ 55 / 4
  · exact zeta_right_strip_ne_zero_27_2_55_4 h0 h1 (not_le.mp h5) h6
  by_cases h7 : ρ.im ≤ 14
  · exact zeta_right_strip_ne_zero_55_4_fourteen h0 h1 (not_le.mp h6) h7
  by_cases h8 : 3 / 5 ≤ ρ.re
  · exact zeta_right_strip_ne_zero_fourteen_height_far h8 h1 (not_le.mp h7) ht
  · exact zeta_right_strip_ne_zero_fourteen_height_near h0 (not_le.mp h8) (not_le.mp h7) ht

/-! ## Assembly -/

/-- No zero with `1/2 ≤ Re < 1` and `0 < Im ≤ 14.13`: the proved strip range up to `15/2`,
then the line and the open right half. -/
theorem zeta_ne_zero_right_half_height {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 0 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  by_cases h : ρ.im ≤ 15 / 2
  · exact SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half ρ (by linarith) h1 ht0 h
  rcases h0.lt_or_eq with hlt | heq
  · exact zeta_right_strip_ne_zero_seven_half_height hlt h1 (not_le.mp h) ht
  · have hρ : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
      apply Complex.ext <;> simp [← heq]
    rw [hρ]
    exact zeta_line_ne_zero_seven_half_height (not_le.mp h) ht

/-- `ZetaRealSegment1123.zeta_first_zero_open_quadrant`, exactly its statement. -/
theorem zeta_first_zero_open_quadrant_wired {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1) (him : 0 < ρ.im) : (14.13 : ℝ) < ρ.im := by
  by_contra h
  exact zeta_ne_zero_right_half_height h0 h1 him (not_lt.mp h) hz

example : type_of% @zeta_first_zero_open_quadrant_wired =
    type_of% @ZetaRealSegment1123.zeta_first_zero_open_quadrant := rfl

/-- `ZetaFirstZero1123.zeta_first_zero_quadrant`, exactly its statement, with the proved real
segment `ZetaRealSegment1123.zeta_ne_zero_of_real`. -/
theorem zeta_first_zero_quadrant_wired {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (him : 0 ≤ ρ.im) : (14.13 : ℝ) < ρ.im := by
  rcases him.lt_or_eq with hlt | heq
  · exact zeta_first_zero_open_quadrant_wired hz h0 h1 hlt
  · exfalso
    have hρ : ρ = (ρ.re : ℂ) := by
      apply Complex.ext <;> simp [← heq]
    exact ZetaRealSegment1123.zeta_ne_zero_of_real (by linarith) h1 (hρ ▸ hz)

example : type_of% @zeta_first_zero_quadrant_wired =
    type_of% @ZetaFirstZero1123.zeta_first_zero_quadrant := rfl

/-- `BookZeroSplit1122.zeta_first_zero`, exactly its statement, book Part I section 3.7.3.3
page 86: every zero of zeta with `0 < Re < 1` has `14.13 < |Im|`. From the quadrant by the
proved symmetries `ZetaFirstZero1123.zeta_zero_conj` and `ZetaFirstZero1123.zeta_zero_one_sub`.
CONDITIONAL ON the ten LEAFs named in the file header, nine of this file and the sealed line
LEAF for `(55/4, 14]`. -/
theorem zeta_first_zero_wired {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : (14.13 : ℝ) < |ρ.im| := by
  have right : ∀ {σ : ℂ}, riemannZeta σ = 0 → 1 / 2 ≤ σ.re → σ.re < 1 →
      (14.13 : ℝ) < |σ.im| := by
    intro σ hz h0 h1
    rcases le_or_gt 0 σ.im with h | h
    · rw [abs_of_nonneg h]
      exact zeta_first_zero_quadrant_wired hz h0 h1 h
    · have hc := zeta_first_zero_quadrant_wired (ZetaFirstZero1123.zeta_zero_conj hz)
        (by rwa [conj_re]) (by rwa [conj_re]) (by rw [conj_im]; linarith)
      rw [conj_im] at hc
      rw [abs_of_neg h]
      exact hc
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · exact right hz h h1
  · have hz' := ZetaFirstZero1123.zeta_zero_one_sub hz h0 h1
    have hr := right hz' (by rw [sub_re, one_re]; linarith) (by rw [sub_re, one_re]; linarith)
    rw [sub_im, one_im, zero_sub, abs_neg] at hr
    exact hr

example : type_of% @zeta_first_zero_wired =
    type_of% @BookZeroSplit1122.zeta_first_zero := rfl

end LeanLab.HelfgottMajor.S16ZetaFirstZeroWire

#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_line_ne_zero_seven_half_height
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_seven_half_height
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_ne_zero_right_half_height
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_first_zero_wired
