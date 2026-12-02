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
  sorry

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `13 < Im ≤ 27/2`. Class MEDIUM. Method of the line range
`ZetaLineThirteen1129.zeta_line_EM4_three_trig_gt_thirteen_27_2`. Screen at `N = 3`:
`(Re M - Im M)/√2 ≥ 0.43`, `B ≤ 0.30`; at `N = 4`: `-Im M ≥ 0.26`, `B ≤ 0.11`. -/
theorem zeta_right_strip_ne_zero_thirteen_27_2 {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 13 < ρ.im) (ht : ρ.im ≤ 27 / 2) : riemannZeta ρ ≠ 0 := by
  sorry

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `27/2 < Im ≤ 55/4`. Class MEDIUM. Method of the line range
`ZetaLine27Half1129.zeta_line_EM4_four_trig_gt_27_2_55_4`, `N = 4`, certificate minus the
imaginary part. Screen at `N = 4`: `|M| ≥ 0.288`, `-Im M ≥ 0.15`, `B ≤ 0.117`; at `N = 5`:
`(Re M - Im M)/√2 ≥ 0.26`, `B ≤ 0.054`. -/
theorem zeta_right_strip_ne_zero_27_2_55_4 {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 27 / 2 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 := by
  sorry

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
