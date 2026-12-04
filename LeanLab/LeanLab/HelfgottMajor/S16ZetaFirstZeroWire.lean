import LeanLab.HelfgottMajor.ZetaRealSegment1123
import LeanLab.HelfgottMajor.ZetaLine27Half1129
import LeanLab.HelfgottMajor.ZetaLineTwelveThirteen1129
import LeanLab.HelfgottMajor.ZetaFirstStrip748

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
    riemannZeta (1 / 2 + t * I) ≠ 0 :=
  LeanLab.HelfgottMajor.zeta_no_critical_zero_below_14134 (by linarith) (by linarith)

/-- The critical line on `(55/4, 14]`, without the sealed leaf
`ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen`: the range
`(0, 14.134]` of `ZetaFirstInterval748.zeta_no_critical_zero_below_14134` contains it. -/
private theorem zeta_line_ne_zero_55_4_fourteen_wire {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 :=
  LeanLab.HelfgottMajor.zeta_no_critical_zero_below_14134 (by linarith) (by linarith)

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
  · exact zeta_line_ne_zero_55_4_fourteen_wire (not_le.mp h6) h7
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

/-! ### Euler-Maclaurin with three Bernoulli terms at `N = 5`, the box `3/5 ≤ Re < 1`, `14 < Im ≤ 14.13`

The machinery of `S16ZetaEM6N.lean` and `SPLIT_zeta_em6_six_seven_half.lean` on main, copied here as
private lemmas (no import is added: both lie outside this file's import closure). -/

open Set MeasureTheory
open LeanLab.HelfgottMajor.Feed1122ZetaEM4
open LeanLab.HelfgottMajor.ZetaLineEMN1129

open Complex Set MeasureTheory

/-! ### copied EM6 machinery -/

lemma abs_B5_le (x : ℝ) : |((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
    5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60| ≤ 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  have a3 : (Int.fract x) ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  have a4 : (Int.fract x) ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have a5 : (Int.fract x) ^ 5 ≤ 1 := pow_le_one₀ h0 h1
  have b3 : 0 ≤ (Int.fract x) ^ 3 := pow_nonneg h0 3
  have b4 : 0 ≤ (Int.fract x) ^ 4 := pow_nonneg h0 4
  have b5 : 0 ≤ (Int.fract x) ^ 5 := pow_nonneg h0 5
  rw [abs_le]; constructor <;> linarith

/-- `|B₆({x})/360| ≤ 1/15120`, since `B₆(y) = 1/42 - w²(w + 1/2)`, `w = y(1-y) ∈ [0, 1/4]`. -/

lemma abs_B6_le (x : ℝ) : |((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
    5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360| ≤ 1 / 15120 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  set y := Int.fract x
  have e : y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42 =
      1 / 42 - (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by ring
  have hw : 0 ≤ y * (1 - y) := mul_nonneg h0 (by linarith)
  have hw' : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hw2 : (y * (1 - y)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hp : 0 ≤ (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) := by positivity
  have hq : (y * (1 - y)) ^ 2 * (y * (1 - y) + 1 / 2) ≤ 3 / 64 := by
    have := mul_le_mul hw2 (by linarith : y * (1 - y) + 1 / 2 ≤ 3 / 4) (by linarith)
      (by norm_num)
    linarith
  rw [e, abs_le]; constructor <;> linarith

/-- step five: `∫ (B₄/12) x^(-s-4) = (s+4) ∫ (B₅/60) x^(-s-5)`. -/

lemma ibp5N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
      5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 -
      5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
      (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
      ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B5_le abs_B4_le
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Step six on `(N, ∞)`, Edwards 1974 Section 6.2: `∫ (B₅/60) x^(-s-5) = -N^(-s-5)/15120 +
(s+5) ∫ (B₆/360) x^(-s-6)`; `SplitZetaEM6.ibp6` with lower limit `N`. -/

lemma ibp6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 * (N : ℂ) ^ (-s - 5) + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 -
        3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
        1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
      5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 -
      3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
      1 / 42) / 360)
      (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 -
        1 / 6 * Int.fract x) / 60) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
      ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
      (1 / 42 : ℝ))).div_const 360
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B6_le abs_B5_le
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with three Bernoulli terms, Edwards
1974 Section 6.4 display (1) with `ν = 3`: for `Re s > 0`, `s ≠ 1`,
`ζ(s) = Σ_{n ≤ N} n^{-s} + N^{1-s}/(s-1) - N^{-s}/2 + s N^{-s-1}/12 - s(s+1)(s+2) N^{-s-3}/720
+ s(s+1)(s+2)(s+3)(s+4) N^{-s-5}/30240 - s⋯(s+5)/2 · ∫_N^∞ (B₆({x})/360) x^{-s-6} dx`.
The term `n = 0` of the sum over `range (N + 1)` is `1 / 0^s = 0`. -/

theorem riemannZeta_eq_EM6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (N : ℂ) ^ (-s - 5) -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
          1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  rw [riemannZeta_eq_EM4N hN hs h1, ibp5N hN hs, ibp6N hN hs]
  ring

/-- The nonvanishing criterion of the formula started at `N` with three Bernoulli terms,
Edwards 1974 Section 6.4: if at `s`, `Re s > 0`, `s ≠ 1`, the main term of
`riemannZeta_eq_EM6N` is larger in norm than the remainder bound
`|s||s+1||s+2||s+3||s+4||s+5| N^{-Re s - 5} / (30240 (Re s + 5))`, then `ζ(s) ≠ 0`. -/

theorem riemannZeta_ne_zero_of_EM6N_main_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1)
    (hlt : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ * (N : ℝ) ^ (-ρ.re - 5) /
        (30240 * (ρ.re + 5)) <
      ‖(∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5)‖) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  have hEM := riemannZeta_eq_EM6N hN h0 hρ1
  set J := ∫ x in Ioi (N : ℝ),
    ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
      1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-ρ - 6) with hJ
  have hmain : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5) =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) * (ρ + 5) / 2 * J := by
    rw [hz] at hEM; linear_combination -hEM
  have hJle : ‖J‖ ≤ 1 / 15120 * (N : ℝ) ^ ((-ρ - 6).re + 1) / (-(-ρ - 6).re - 1) :=
    norm_weight_int_le_N hN (by fun_prop) abs_B6_le (by simp; linarith)
  have hre1 : (-ρ - 6).re + 1 = -ρ.re - 5 := by simp; ring
  have hre2 : (-(-ρ - 6).re - 1) = ρ.re + 5 := by simp; ring
  rw [hre1, hre2] at hJle
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hJle hpos
  have hσ : 0 < ρ.re + 5 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 *
      (1 / 15120 * (N : ℝ) ^ (-ρ.re - 5) / (ρ.re + 5)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ * (N : ℝ) ^ (-ρ.re - 5) /
        (30240 * (ρ.re + 5)) := by
    field_simp
    ring
  linarith

/-- The sign form of the criterion, the certificate that fits a point next to a zero, as in
Gram 1903 and Edwards 1974 Section 6.5 where the sign of the rotated value `Z(t)` is read off:
if for some `w` the real part of `w` times the main term of `riemannZeta_eq_EM6N` exceeds
`|w|` times the remainder bound, then `ζ(s) ≠ 0`. -/

theorem riemannZeta_ne_zero_of_EM6N_rot_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1) (w : ℂ)
    (hlt : ‖w‖ * (‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        (N : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5))) <
      (w * ((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5))).re) :
    riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_EM6N_main_gt hN ρ h0 hρ1 ?_
  set M := (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5) with hM
  set B := ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        (N : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5)) with hB
  have h1 : (w * M).re ≤ ‖w‖ * ‖M‖ := by
    rw [← norm_mul]
    exact le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hw : 0 < ‖w‖ := by
    by_contra hc
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg w)
    rw [hw0] at hlt h1
    linarith
  have h2 : ‖w‖ * B < ‖w‖ * ‖M‖ := lt_of_lt_of_le hlt h1
  exact lt_of_mul_lt_mul_left h2 hw.le

/-! ### rpow helpers -/

private lemma rpow_neg_le_of_pow {x a c : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) (hc : 0 < c)
    (h : x ^ (-(a * (m : ℝ))) ≤ c ^ m) : x ^ (-a) ≤ c := by
  have hX : (0 : ℝ) ≤ x ^ (-a) := Real.rpow_nonneg hx _
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hem : (x ^ (-a)) ^ m = x ^ (-(a * (m : ℝ))) := by
    rw [← Real.rpow_natCast (x := x ^ (-a)) m, ← Real.rpow_mul hx]
    congr 1
    ring
  have h1 : (x ^ (-a)) ^ m ≤ c ^ m := by rw [hem]; exact h
  have h2 : (x ^ (-a)) ^ (m : ℝ) ≤ c ^ (m : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact h1
  exact (Real.rpow_le_rpow_iff (x := x ^ (-a)) (y := c) (z := (m : ℝ)) hX hc.le hmr).mp h2

private lemma le_rpow_neg_of_pow {x a c : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) (hc : 0 < c)
    (h : c ^ m ≤ x ^ (-(a * (m : ℝ)))) : c ≤ x ^ (-a) := by
  have hX : (0 : ℝ) ≤ x ^ (-a) := Real.rpow_nonneg hx _
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hem : (x ^ (-a)) ^ m = x ^ (-(a * (m : ℝ))) := by
    rw [← Real.rpow_natCast (x := x ^ (-a)) m, ← Real.rpow_mul hx]
    congr 1
    ring
  have h1 : c ^ m ≤ (x ^ (-a)) ^ m := by rw [hem]; exact h
  have h2 : c ^ (m : ℝ) ≤ (x ^ (-a)) ^ (m : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact h1
  exact (Real.rpow_le_rpow_iff (x := c) (y := x ^ (-a)) (z := (m : ℝ)) hc.le hX hmr).mp h2

/-! ### the rational bounds for `n ^ (-σ)` at the eight abscissa endpoints -/

private lemma rz2_3_5 : (2 : ℝ) ^ (-(3/5 : ℝ)) ≤ 661/1000 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(3/5 * ((5 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_5_8 : (2 : ℝ) ^ (-(5/8 : ℝ)) ≤ 649/1000 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(5/8 * ((8 : ℕ) : ℝ)) = -((5 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_13_20 : (2 : ℝ) ^ (-(13/20 : ℝ)) ≤ 319/500 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 20) (by norm_num) (by norm_num) ?_
  have e : -(13/20 * ((20 : ℕ) : ℝ)) = -((13 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_7_10 : (2 : ℝ) ^ (-(7/10 : ℝ)) ≤ 77/125 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 10) (by norm_num) (by norm_num) ?_
  have e : -(7/10 * ((10 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_3_4 : (2 : ℝ) ^ (-(3/4 : ℝ)) ≤ 149/250 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 4) (by norm_num) (by norm_num) ?_
  have e : -(3/4 * ((4 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_4_5 : (2 : ℝ) ^ (-(4/5 : ℝ)) ≤ 23/40 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(4/5 * ((5 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_7_8 : (2 : ℝ) ^ (-(7/8 : ℝ)) ≤ 273/500 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(7/8 * ((8 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz2_15_16 : (2 : ℝ) ^ (-(15/16 : ℝ)) ≤ 523/1000 := by
  refine rpow_neg_le_of_pow (x := 2) (by norm_num) (m := 16) (by norm_num) (by norm_num) ?_
  have e : -(15/16 * ((16 : ℕ) : ℝ)) = -((15 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_3_5 : (3 : ℝ) ^ (-(3/5 : ℝ)) ≤ 259/500 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(3/5 * ((5 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_5_8 : (3 : ℝ) ^ (-(5/8 : ℝ)) ≤ 63/125 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(5/8 * ((8 : ℕ) : ℝ)) = -((5 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_13_20 : (3 : ℝ) ^ (-(13/20 : ℝ)) ≤ 49/100 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 20) (by norm_num) (by norm_num) ?_
  have e : -(13/20 * ((20 : ℕ) : ℝ)) = -((13 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_7_10 : (3 : ℝ) ^ (-(7/10 : ℝ)) ≤ 58/125 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 10) (by norm_num) (by norm_num) ?_
  have e : -(7/10 * ((10 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_3_4 : (3 : ℝ) ^ (-(3/4 : ℝ)) ≤ 11/25 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 4) (by norm_num) (by norm_num) ?_
  have e : -(3/4 * ((4 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_4_5 : (3 : ℝ) ^ (-(4/5 : ℝ)) ≤ 52/125 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(4/5 * ((5 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_7_8 : (3 : ℝ) ^ (-(7/8 : ℝ)) ≤ 383/1000 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(7/8 * ((8 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz3_15_16 : (3 : ℝ) ^ (-(15/16 : ℝ)) ≤ 179/500 := by
  refine rpow_neg_le_of_pow (x := 3) (by norm_num) (m := 16) (by norm_num) (by norm_num) ?_
  have e : -(15/16 * ((16 : ℕ) : ℝ)) = -((15 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_3_5 : (5 : ℝ) ^ (-(3/5 : ℝ)) ≤ 381/1000 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(3/5 * ((5 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_5_8 : (5 : ℝ) ^ (-(5/8 : ℝ)) ≤ 183/500 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(5/8 * ((8 : ℕ) : ℝ)) = -((5 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_13_20 : (5 : ℝ) ^ (-(13/20 : ℝ)) ≤ 44/125 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 20) (by norm_num) (by norm_num) ?_
  have e : -(13/20 * ((20 : ℕ) : ℝ)) = -((13 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_7_10 : (5 : ℝ) ^ (-(7/10 : ℝ)) ≤ 13/40 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 10) (by norm_num) (by norm_num) ?_
  have e : -(7/10 * ((10 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_3_4 : (5 : ℝ) ^ (-(3/4 : ℝ)) ≤ 3/10 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 4) (by norm_num) (by norm_num) ?_
  have e : -(3/4 * ((4 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_4_5 : (5 : ℝ) ^ (-(4/5 : ℝ)) ≤ 277/1000 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(4/5 * ((5 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_7_8 : (5 : ℝ) ^ (-(7/8 : ℝ)) ≤ 49/200 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(7/8 * ((8 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_15_16 : (5 : ℝ) ^ (-(15/16 : ℝ)) ≤ 111/500 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 16) (by norm_num) (by norm_num) ?_
  have e : -(15/16 * ((16 : ℕ) : ℝ)) = -((15 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_5_8 : (21/50 : ℝ) ≤ (4 : ℝ) ^ (-(5/8 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(5/8 * ((8 : ℕ) : ℝ)) = -((5 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_13_20 : (203/500 : ℝ) ≤ (4 : ℝ) ^ (-(13/20 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 20) (by norm_num) (by norm_num) ?_
  have e : -(13/20 * ((20 : ℕ) : ℝ)) = -((13 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_7_10 : (189/500 : ℝ) ≤ (4 : ℝ) ^ (-(7/10 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 10) (by norm_num) (by norm_num) ?_
  have e : -(7/10 * ((10 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_3_4 : (353/1000 : ℝ) ≤ (4 : ℝ) ^ (-(3/4 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 4) (by norm_num) (by norm_num) ?_
  have e : -(3/4 * ((4 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_4_5 : (329/1000 : ℝ) ≤ (4 : ℝ) ^ (-(4/5 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(4/5 * ((5 : ℕ) : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_7_8 : (297/1000 : ℝ) ≤ (4 : ℝ) ^ (-(7/8 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 8) (by norm_num) (by norm_num) ?_
  have e : -(7/8 * ((8 : ℕ) : ℝ)) = -((7 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_15_16 : (34/125 : ℝ) ≤ (4 : ℝ) ^ (-(15/16 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 16) (by norm_num) (by norm_num) ?_
  have e : -(15/16 * ((16 : ℕ) : ℝ)) = -((15 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma lz4_1 : (249/1000 : ℝ) ≤ (4 : ℝ) ^ (-(1 : ℝ)) := by
  refine le_rpow_neg_of_pow (x := 4) (by norm_num) (m := 1) (by norm_num) (by norm_num) ?_
  have e : -(1 * ((1 : ℕ) : ℝ)) = -((1 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma rz5_28_5 : (5 : ℝ) ^ (-(28/5 : ℝ)) ≤ 1/8190 := by
  refine rpow_neg_le_of_pow (x := 5) (by norm_num) (m := 5) (by norm_num) (by norm_num) ?_
  have e : -(28/5 * ((5 : ℕ) : ℝ)) = -((28 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

private lemma log_five_bounds : (1.6093 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.6096 := by
  have hl5 : Real.log 5 = (Real.log (125 / 128) + 7 * Real.log 2) / 3 := by
    have e1 : Real.log 125 = 3 * Real.log 5 := by
      rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have e3 : Real.log 125 = Real.log 128 + Real.log (125 / 128) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl3a : Real.log (125 / 128) ≤ -(3 / 128) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
    linarith
  have hl3b : -(3 / 125) ≤ Real.log (125 / 128) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
    norm_num at this
    linarith
  have hl1 : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  constructor
  · rw [hl5]; linarith
  · rw [hl5]; linarith

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-! ### the four rotated cosine bounds on `(14, 14.13]` -/

private lemma comb2 {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    -(99 / 100 : ℝ) ≤ Real.sqrt 3 / 2 * Real.cos (t * Real.log 2) +
      1 / 2 * Real.sin (t * Real.log 2) := by
  rw [show Real.sqrt 3 / 2 * Real.cos (t * Real.log 2) + 1 / 2 * Real.sin (t * Real.log 2) =
      Real.cos (t * Real.log 2 - Real.pi / 6) by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hy0 : (0 : ℝ) ≤ t * Real.log 2 - Real.pi / 6 - 2 * Real.pi := by nlinarith
  have hyb : t * Real.log 2 - Real.pi / 6 - 2 * Real.pi ≤ 61 * Real.pi / 64 := by nlinarith
  have hbπ : 61 * Real.pi / 64 ≤ Real.pi := by nlinarith
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := t * Real.log 2 - Real.pi / 6 - 2 * Real.pi) (y := 61 * Real.pi / 64) hy0 hbπ hyb
  have hb : -(99 / 100 : ℝ) ≤ Real.cos (61 * Real.pi / 64) := by
    rw [show 61 * Real.pi / 64 = Real.pi - 3 * Real.pi / 64 by ring, Real.cos_pi_sub]
    have hx0 : (0 : ℝ) ≤ 3 * Real.pi / 64 := by nlinarith
    have hx : |3 * Real.pi / 64| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hcb := Real.cos_bound hx
    have hsq2 : (3 * Real.pi / 64) ^ 2 ≤ (0.0219 : ℝ) := by nlinarith
    have hsq4 : |3 * Real.pi / 64| ^ 4 ≤ (0.00049 : ℝ) := by
      rw [abs_of_nonneg hx0]
      nlinarith [sq_nonneg ((3 * Real.pi / 64) ^ 2)]
    have h3 : Real.cos (3 * Real.pi / 64) ≤ 99 / 100 := by
      have hup := (abs_le.mp hcb).2
      have h4 : |3 * Real.pi / 64| ^ 4 * (5 / 96) ≤ (3 / 100000 : ℝ) := by nlinarith
      have h5 : (0.0216 : ℝ) ≤ (3 * Real.pi / 64) ^ 2 := by nlinarith
      nlinarith [hup, h4, h5, hsq2, hsq4]
    linarith
  have hfin := le_trans hb hmono
  have e : t * Real.log 2 - Real.pi / 6 - 2 * Real.pi
      = (t * Real.log 2 - Real.pi / 6) - (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rwa [e, Real.cos_sub_int_mul_two_pi] at hfin

private lemma comb3 {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    -(762 / 1000 : ℝ) ≤ Real.sqrt 3 / 2 * Real.cos (t * Real.log 3) +
      1 / 2 * Real.sin (t * Real.log 3) := by
  rw [show Real.sqrt 3 / 2 * Real.cos (t * Real.log 3) + 1 / 2 * Real.sin (t * Real.log 3) =
      Real.cos (t * Real.log 3 - Real.pi / 6) by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl3a : (1.098612 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3b : Real.log 3 < (1.098613 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hy0 : (0 : ℝ) ≤ t * Real.log 3 - Real.pi / 6 - 4 * Real.pi := by nlinarith
  have hyb : t * Real.log 3 - Real.pi / 6 - 4 * Real.pi ≤ 31 * Real.pi / 40 := by nlinarith
  have hbπ : 31 * Real.pi / 40 ≤ Real.pi := by nlinarith
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := t * Real.log 3 - Real.pi / 6 - 4 * Real.pi) (y := 31 * Real.pi / 40) hy0 hbπ hyb
  have hb : -(762 / 1000 : ℝ) ≤ Real.cos (31 * Real.pi / 40) := by
    rw [show 31 * Real.pi / 40 = Real.pi - 9 * Real.pi / 40 by ring, Real.cos_pi_sub,
      show (9 : ℝ) * Real.pi / 40 = 2 * (9 * Real.pi / 80) by ring, Real.cos_two_mul]
    have hx0 : (0 : ℝ) ≤ 9 * Real.pi / 80 := by nlinarith
    have hx : |9 * Real.pi / 80| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have hcb := Real.cos_bound hx
    have hsq2 : (9 * Real.pi / 80) ^ 2 ≤ (0.12492 : ℝ) := by nlinarith
    have hsq4 : |9 * Real.pi / 80| ^ 4 ≤ (0.01561 : ℝ) := by
      rw [abs_of_nonneg hx0]
      nlinarith [sq_nonneg ((9 * Real.pi / 80) ^ 2)]
    have hcu : Real.cos (9 * Real.pi / 80) ≤ 9384 / 10000 := by
      have hup := (abs_le.mp hcb).2
      have h4 : |9 * Real.pi / 80| ^ 4 * (5 / 96) ≤ (9 / 10000 : ℝ) := by nlinarith
      have h5 : (0.1249 : ℝ) ≤ (9 * Real.pi / 80) ^ 2 := by nlinarith
      nlinarith [hup, h4, h5, hsq2, hsq4]
    have hcpos : (0 : ℝ) ≤ Real.cos (9 * Real.pi / 80) :=
      le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)
    nlinarith
  have hfin := le_trans hb hmono
  have e : t * Real.log 3 - Real.pi / 6 - 4 * Real.pi
      = (t * Real.log 3 - Real.pi / 6) - (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rwa [e, Real.cos_sub_int_mul_two_pi] at hfin

private lemma comb4 {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    (974 / 1000 : ℝ) ≤ Real.sqrt 3 / 2 * Real.cos (t * Real.log 4) +
      1 / 2 * Real.sin (t * Real.log 4) := by
  rw [show Real.sqrt 3 / 2 * Real.cos (t * Real.log 4) + 1 / 2 * Real.sin (t * Real.log 4) =
      Real.cos (t * Real.log 4 - Real.pi / 6) by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (1.386294 : ℝ) < Real.log 4 := by rw [log_four_eq]; linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 4 < (1.386296 : ℝ) := by rw [log_four_eq]; linarith [Real.log_two_lt_d9]
  have hy0 : (0 : ℝ) ≤ t * Real.log 4 - Real.pi / 6 - 6 * Real.pi := by nlinarith
  have hyb : t * Real.log 4 - Real.pi / 6 - 6 * Real.pi ≤ Real.pi / 14 := by nlinarith
  have hbπ : Real.pi / 14 ≤ Real.pi := by nlinarith
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := t * Real.log 4 - Real.pi / 6 - 6 * Real.pi) (y := Real.pi / 14) hy0 hbπ hyb
  have hb2 : Real.cos (Real.pi / 14) ≥ Real.cos (0.2244 : ℝ) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 14) (y := (0.2244 : ℝ))
      (by nlinarith) (by nlinarith) (by nlinarith)
    exact this
  have hx : |(0.2244 : ℝ)| ≤ 1 := by rw [abs_le]; norm_num
  have hcb := Real.cos_bound hx
  have hsq4 : |(0.2244 : ℝ)| ^ 4 ≤ (0.00254 : ℝ) := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.2244)]
    norm_num
  have h3 : (974 / 1000 : ℝ) ≤ Real.cos (0.2244 : ℝ) := by
    have hup := (abs_le.mp hcb).1
    have : |(0.2244 : ℝ)| ^ 4 * (5 / 96) ≤ (1 / 1000 : ℝ) := by nlinarith
    nlinarith
  have := le_trans h3 hb2
  have hfin := le_trans this hmono
  have e : t * Real.log 4 - Real.pi / 6 - 6 * Real.pi
      = (t * Real.log 4 - Real.pi / 6) - (3 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rwa [e, Real.cos_sub_int_mul_two_pi] at hfin

private lemma comb5 {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    -(1 : ℝ) ≤ Real.sqrt 3 / 2 * Real.cos (t * Real.log 5) + 1 / 2 * Real.sin (t * Real.log 5) := by
  rw [show Real.sqrt 3 / 2 * Real.cos (t * Real.log 5) + 1 / 2 * Real.sin (t * Real.log 5) =
      Real.cos (t * Real.log 5 - Real.pi / 6) by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
  exact Real.neg_one_le_cos _

private lemma comb5s {t : ℝ} (ht0 : 14 < t) (ht : t ≤ 14.13) :
    Real.sqrt 3 / 2 * Real.sin (t * Real.log 5) - 1 / 2 * Real.cos (t * Real.log 5) ≤ 0 := by
  rw [show Real.sqrt 3 / 2 * Real.sin (t * Real.log 5) - 1 / 2 * Real.cos (t * Real.log 5) =
      Real.sin (t * Real.log 5 - Real.pi / 6) by
    rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring]
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hl1, hl2⟩ := log_five_bounds
  have hy1 : t * Real.log 5 - Real.pi / 6 - 8 * Real.pi ≤ 0 := by nlinarith
  have hy2 : -Real.pi ≤ t * Real.log 5 - Real.pi / 6 - 8 * Real.pi := by nlinarith
  have h := Real.sin_nonpos_of_nonpos_of_neg_pi_le hy1 hy2
  have e : t * Real.log 5 - Real.pi / 6 - 8 * Real.pi
      = (t * Real.log 5 - Real.pi / 6) - (4 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rwa [e, Real.sin_sub_int_mul_two_pi] at h

private lemma sqrt3_two_ge : (0.866 : ℝ) ≤ Real.sqrt 3 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

set_option maxHeartbeats 8000000 in
/-- Edwards 1974 Section 6.4 at `N = 5` with three Bernoulli terms on the box `3/5 ≤ Re < 1`,
`14 < Im ≤ 14.13`: the main term rotated by `e^{iπ/6}` beats the remainder bound. -/
private theorem far_main_gt {ρ : ℂ} (h0 : 3 / 5 ≤ ρ.re) (h1 : ρ.re < 1) (ht0 : 14 < ρ.im)
    (ht : ρ.im ≤ 14.13) :
    (‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        ((5 : ℕ) : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5))) <
      ((((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) *
        ((∑ n ∈ Finset.range (5 + 1), 1 / (n : ℂ) ^ ρ) +
          (5 : ℂ) ^ (1 - ρ) / (ρ - 1) - (5 : ℂ) ^ (-ρ) / 2 + ρ * (5 : ℂ) ^ (-ρ - 1) / 12 -
          ρ * (ρ + 1) * (ρ + 2) / 720 * (5 : ℂ) ^ (-ρ - 3) +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (5 : ℂ) ^ (-ρ - 5))).re := by
  have hsre : 0 < ρ.re := by linarith
  have hre1 : ρ.re - 1 < 0 := by linarith
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hD : (0 : ℝ) < (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by nlinarith
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : ρ.im ^ 2 ≤ 199.66 := by nlinarith
  have hr2 : ρ.re ^ 2 ≤ 1 := by nlinarith
  have hb0 : ‖ρ‖ ≤ 1417 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have hb1 : ‖ρ + 1‖ ≤ 1428 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have hb2 : ‖ρ + 2‖ ≤ 1445 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb3 : ‖ρ + 3‖ ≤ 1469 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb4 : ‖ρ + 4‖ ≤ 14995 / 1000 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb5 : ‖ρ + 5‖ ≤ 15355 / 1000 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hp5 : ((5 : ℕ) : ℝ) ^ (-ρ.re - 5) ≤ 1 / 8190 := by
    have h55 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
    rw [h55]
    have h29 : -ρ.re - 5 ≤ -(28 / 5 : ℝ) := by linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h29) rz5_28_5
  have hB : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
      ((5 : ℕ) : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5)) ≤ 8 / 1000 := by
    have hden : (0 : ℝ) < 30240 * (ρ.re + 5) := by linarith
    rw [div_le_iff₀ hden]
    have c1 : ‖ρ‖ * ‖ρ + 1‖ ≤ 1417 / 100 * (1428 / 100) :=
      mul_le_mul hb0 hb1 (norm_nonneg _) (by norm_num)
    have c2 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ ≤ 1417 / 100 * (1428 / 100) * (1445 / 100) :=
      mul_le_mul c1 hb2 (norm_nonneg _) (by norm_num)
    have c3 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ ≤
        1417 / 100 * (1428 / 100) * (1445 / 100) * (1469 / 100) :=
      mul_le_mul c2 hb3 (norm_nonneg _) (by norm_num)
    have c4 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ ≤
        1417 / 100 * (1428 / 100) * (1445 / 100) * (1469 / 100) * (14995 / 1000) :=
      mul_le_mul c3 hb4 (norm_nonneg _) (by norm_num)
    have c5 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ ≤
        1417 / 100 * (1428 / 100) * (1445 / 100) * (1469 / 100) * (14995 / 1000) *
          (15355 / 1000) :=
      mul_le_mul c4 hb5 (norm_nonneg _) (by norm_num)
    have c6 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        ((5 : ℕ) : ℝ) ^ (-ρ.re - 5) ≤ 1417 / 100 * (1428 / 100) * (1445 / 100) *
          (1469 / 100) * (14995 / 1000) * (15355 / 1000) * (1 / 8190) :=
      mul_le_mul c5 hp5 (by positivity) (by norm_num)
    have hnum : 1417 / 100 * (1428 / 100) * (1445 / 100) * (1469 / 100) * (14995 / 1000) *
        (15355 / 1000) * (1 / 8190) ≤ 8 / 1000 * (30240 * (ρ.re + 5)) := by
      nlinarith
    linarith
  -- polar forms
  set a2 : ℝ := (2 : ℝ) ^ (-ρ.re) with ha2
  set a3 : ℝ := (3 : ℝ) ^ (-ρ.re) with ha3
  set a4 : ℝ := (4 : ℝ) ^ (-ρ.re) with ha4
  set a5 : ℝ := (5 : ℝ) ^ (-ρ.re) with ha5
  have ha2n : (0 : ℝ) ≤ a2 := by rw [ha2]; positivity
  have ha3n : (0 : ℝ) ≤ a3 := by rw [ha3]; positivity
  have ha4n : (0 : ℝ) ≤ a4 := by rw [ha4]; positivity
  have ha5n : (0 : ℝ) ≤ a5 := by rw [ha5]; positivity
  set th2 : ℝ := ρ.im * Real.log 2 with hth2
  set th3 : ℝ := ρ.im * Real.log 3 with hth3
  set th4 : ℝ := ρ.im * Real.log 4 with hth4
  set th5 : ℝ := ρ.im * Real.log 5 with hth5
  set E2 : ℂ := (Real.cos th2 : ℝ) - (Real.sin th2 : ℝ) * I with hE2
  set E3 : ℂ := (Real.cos th3 : ℝ) - (Real.sin th3 : ℝ) * I with hE3
  set E4 : ℂ := (Real.cos th4 : ℝ) - (Real.sin th4 : ℝ) * I with hE4
  set E5 : ℂ := (Real.cos th5 : ℝ) - (Real.sin th5 : ℝ) * I with hE5
  have e2r : E2.re = Real.cos th2 := by
    simp only [hE2, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e2i : E2.im = -Real.sin th2 := by
    simp only [hE2, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e3r : E3.re = Real.cos th3 := by
    simp only [hE3, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e3i : E3.im = -Real.sin th3 := by
    simp only [hE3, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e4r : E4.re = Real.cos th4 := by
    simp only [hE4, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e4i : E4.im = -Real.sin th4 := by
    simp only [hE4, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have e5r : E5.re = Real.cos th5 := by
    simp only [hE5, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, sub_zero]
  have e5i : E5.im = -Real.sin th5 := by
    simp only [hE5, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_sub]
  have p2 : (2 : ℂ) ^ (-ρ) = (a2 : ℂ) * E2 := by
    simpa only [← ha2, ← hth2, ← hE2, Complex.ofReal_ofNat] using
      cpow_neg_polar (x := 2) (by norm_num) ρ
  have p3 : (3 : ℂ) ^ (-ρ) = (a3 : ℂ) * E3 := by
    simpa only [← ha3, ← hth3, ← hE3, Complex.ofReal_ofNat] using
      cpow_neg_polar (x := 3) (by norm_num) ρ
  have p4 : (4 : ℂ) ^ (-ρ) = (a4 : ℂ) * E4 := by
    simpa only [← ha4, ← hth4, ← hE4, Complex.ofReal_ofNat] using
      cpow_neg_polar (x := 4) (by norm_num) ρ
  have p5 : (5 : ℂ) ^ (-ρ) = (a5 : ℂ) * E5 := by
    simpa only [← ha5, ← hth5, ← hE5, Complex.ofReal_ofNat] using
      cpow_neg_polar (x := 5) (by norm_num) ρ
  -- the bracket `c(ρ)`
  have hne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  set w : ℂ := 5 / (ρ - 1) with hw
  set q : ℂ := ρ * (ρ + 1) * (ρ + 2) with hq
  set C : ℂ := (1 / 2 : ℂ) + 5 / (ρ - 1) + ρ / 60 - ρ * (ρ + 1) * (ρ + 2) / 90000 +
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 94500000 with hC
  have hCw : C = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 60 : ℝ) : ℂ) * ρ - ((1 / 90000 : ℝ) : ℂ) * q +
      ((1 / 94500000 : ℝ) : ℂ) * (q * (ρ + 3) * (ρ + 4)) := by
    rw [hC, ← hw, ← hq]
    push_cast
    field_simp
    try ring
  have hwmul : w * (ρ - 1) = 5 := by rw [hw]; field_simp
  have Ew1 : w.re * (ρ.re - 1) - w.im * ρ.im = 5 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re] at this
    linear_combination this
  have Ew2 : w.re * ρ.im + w.im * (ρ.re - 1) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im] at this
    linear_combination this
  have hwre : w.re * ((ρ.re - 1) ^ 2 + ρ.im ^ 2) = 5 * (ρ.re - 1) := by
    linear_combination (ρ.re - 1) * Ew1 + ρ.im * Ew2
  have hwim : w.im * ((ρ.re - 1) ^ 2 + ρ.im ^ 2) = -(5 * ρ.im) := by
    linear_combination (-ρ.im) * Ew1 + (ρ.re - 1) * Ew2
  have hD1 : (196 : ℝ) ≤ (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by nlinarith
  have hD2 : (ρ.re - 1) ^ 2 + ρ.im ^ 2 ≤ 200 := by nlinarith
  have hwre0 : w.re ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hcon hD, hwre, hre1]
  have hwre_lo : -(2 / 100) ≤ w.re := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0:ℝ) < -(w.re) + -(2/100) by linarith) hD, hwre, h0, hD1]
  have hwim_le : w.im ≤ -(35 / 100) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0:ℝ) < w.im + 35/100 by linarith) hD, hwim, ht0, hD2]
  have hqre : q.re = ρ.re ^ 3 + 3 * ρ.re ^ 2 + 2 * ρ.re - 3 * (ρ.re + 1) * ρ.im ^ 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqim : q.im = ρ.im * (3 * ρ.re ^ 2 + 6 * ρ.re + 2) - ρ.im ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqre_hi : q.re ≤ -900 := by
    rw [hqre]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ ρ.re - 1/2 by linarith) (show (0:ℝ) ≤ ρ.im ^ 2 - 196 by nlinarith)]
  have hqre_lo : -(1200 : ℝ) ≤ q.re := by
    rw [hqre]
    nlinarith [sq_nonneg ρ.re]
  have hqim_hi : q.im ≤ 155 := by
    rw [hqim]
    nlinarith
  have hqim_lo : -(2822 : ℝ) ≤ q.im := by
    rw [hqim]
    nlinarith
  have hq1 : q.re ^ 2 ≤ 1200 ^ 2 := by nlinarith [hqre_lo, hqre_hi]
  have hq2 : q.im ^ 2 ≤ 2822 ^ 2 := by nlinarith [hqim_lo, hqim_hi]
  have hqnorm : ‖q‖ ≤ 3067 := hup q _ (by norm_num) (by nlinarith [hq1, hq2])
  have hrnorm : ‖q * (ρ + 3) * (ρ + 4)‖ ≤ 756000 := by
    rw [norm_mul, norm_mul]
    have h1 : ‖q‖ * ‖ρ + 3‖ ≤ 3067 * (1469 / 100) := mul_le_mul hqnorm hb3 (norm_nonneg _) (by norm_num)
    have h2 : ‖q‖ * ‖ρ + 3‖ * ‖ρ + 4‖ ≤ 3067 * (1469 / 100) * (14995 / 1000) :=
      mul_le_mul h1 hb4 (norm_nonneg _) (by norm_num)
    linarith [norm_nonneg (q * (ρ + 3) * (ρ + 4))]
  have hrer : (q * (ρ + 3) * (ρ + 4)).re / 94500000 ≤ 8 / 1000 := by
    have h1 : |(q * (ρ + 3) * (ρ + 4)).re| ≤ 756000 :=
      le_trans (Complex.abs_re_le_norm _) hrnorm
    have h2 : (q * (ρ + 3) * (ρ + 4)).re ≤ 756000 := (abs_le.mp h1).2
    linarith
  have hrer_lo : -(8 / 1000 : ℝ) ≤ (q * (ρ + 3) * (ρ + 4)).re / 94500000 := by
    have h1 : |(q * (ρ + 3) * (ρ + 4)).re| ≤ 756000 :=
      le_trans (Complex.abs_re_le_norm _) hrnorm
    have h2 : -(756000 : ℝ) ≤ (q * (ρ + 3) * (ρ + 4)).re := (abs_le.mp h1).1
    linarith
  have himr : (q * (ρ + 3) * (ρ + 4)).im / 94500000 ≤ 8 / 1000 := by
    have h1 : |(q * (ρ + 3) * (ρ + 4)).im| ≤ 756000 :=
      le_trans (Complex.abs_im_le_norm _) hrnorm
    have h2 : (q * (ρ + 3) * (ρ + 4)).im ≤ 756000 := (abs_le.mp h1).2
    linarith
  have hCre : C.re = 1 / 2 + w.re + (1 / 60 : ℝ) * ρ.re - (1 / 90000 : ℝ) * q.re +
      (1 / 94500000 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re := by
    rw [hCw]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    try ring
  have hCim : C.im = w.im + (1 / 60 : ℝ) * ρ.im - (1 / 90000 : ℝ) * q.im +
      (1 / 94500000 : ℝ) * (q * (ρ + 3) * (ρ + 4)).im := by
    rw [hCw]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
    try ring
  have hcr_hi : C.re ≤ 54 / 100 := by
    rw [hCre]
    have h1 : (1 / 94500000 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re ≤ 8 / 1000 := by
      have h0' := hrer; rw [div_eq_mul_inv] at h0'; linarith
    nlinarith [hwre0, h1, hqre_lo, h1]
  have hcr_lo : 0 ≤ C.re := by
    rw [hCre]
    have h1 : -(8 / 1000 : ℝ) ≤ (1 / 94500000 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re := by
      have h0' := hrer_lo; rw [div_eq_mul_inv] at h0'; linarith
    nlinarith [hwre_lo, h0, h1, hqre_hi]
  have hci_hi : C.im ≤ 0 := by
    rw [hCim]
    have h1 : (1 / 94500000 : ℝ) * (q * (ρ + 3) * (ρ + 4)).im ≤ 8 / 1000 := by
      have h0' := himr; rw [div_eq_mul_inv] at h0'; linarith
    nlinarith [hwim_le, ht, h1, hqim_lo]
  -- the rotated certificate
  set X2 : ℝ := Real.sqrt 3 / 2 * Real.cos th2 + 1 / 2 * Real.sin th2 with hXdef2
  set X3 : ℝ := Real.sqrt 3 / 2 * Real.cos th3 + 1 / 2 * Real.sin th3 with hXdef3
  set X4 : ℝ := Real.sqrt 3 / 2 * Real.cos th4 + 1 / 2 * Real.sin th4 with hXdef4
  set X5 : ℝ := Real.sqrt 3 / 2 * Real.cos th5 + 1 / 2 * Real.sin th5 with hXdef5
  set Y5 : ℝ := Real.sqrt 3 / 2 * Real.sin th5 - 1 / 2 * Real.cos th5 with hYdef5
  set Z5 : ℝ := C.re * X5 + C.im * Y5 with hZdef5
  have hX2b : -(99 / 100 : ℝ) ≤ X2 := by rw [hXdef2]; exact comb2 ht0 ht
  have hX3b : -(762 / 1000 : ℝ) ≤ X3 := by rw [hXdef3]; exact comb3 ht0 ht
  have hX4b : (974 / 1000 : ℝ) ≤ X4 := by rw [hXdef4]; exact comb4 ht0 ht
  have hX5b : -(1 : ℝ) ≤ X5 := by rw [hXdef5]; exact comb5 ht0 ht
  have hY5b : Y5 ≤ 0 := by rw [hYdef5]; exact comb5s ht0 ht
  have hZ5b : -(54 / 100 : ℝ) ≤ Z5 := by
    rw [hZdef5]
    have h1 : C.re * (-1 : ℝ) ≤ C.re * X5 := mul_le_mul_of_nonneg_left hX5b hcr_lo
    have h2 : 0 ≤ C.im * Y5 := mul_nonneg_of_nonpos_of_nonpos hci_hi hY5b
    linarith
  have hs3 : (0.866 : ℝ) ≤ Real.sqrt 3 / 2 := sqrt3_two_ge
  -- the main term in polar form
  have hsum : (∑ n ∈ Finset.range (5 + 1), 1 / (n : ℂ) ^ ρ) =
      1 + (2 : ℂ) ^ (-ρ) + (3 : ℂ) ^ (-ρ) + (4 : ℂ) ^ (-ρ) + (5 : ℂ) ^ (-ρ) := by
    have hz : (0 : ℂ) ^ ρ = 0 := Complex.zero_cpow (by intro h; rw [h] at hsre; norm_num at hsre)
    rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have h5nz : (5 : ℂ) ≠ 0 := by norm_num
  have e1 : (5 : ℂ) ^ (1 - ρ) = 5 * (5 : ℂ) ^ (-ρ) := by
    rw [show 1 - ρ = 1 + -ρ by ring, Complex.cpow_add _ _ h5nz, Complex.cpow_one]
  have e2 : (5 : ℂ) ^ (-ρ - 1) = (5 : ℂ) ^ (-ρ) / 5 := by
    rw [Complex.cpow_sub _ _ h5nz, Complex.cpow_one]
  have e3 : (5 : ℂ) ^ (-ρ - 3) = (5 : ℂ) ^ (-ρ) / 125 := by
    rw [Complex.cpow_sub _ _ h5nz, Complex.cpow_ofNat]; norm_num
  have e4 : (5 : ℂ) ^ (-ρ - 5) = (5 : ℂ) ^ (-ρ) / 3125 := by
    rw [Complex.cpow_sub _ _ h5nz, Complex.cpow_ofNat]; norm_num
  have hMform : ((∑ n ∈ Finset.range (5 + 1), 1 / (n : ℂ) ^ ρ) +
        (5 : ℂ) ^ (1 - ρ) / (ρ - 1) - (5 : ℂ) ^ (-ρ) / 2 + ρ * (5 : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (5 : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (5 : ℂ) ^ (-ρ - 5)) =
      1 + (2 : ℂ) ^ (-ρ) + (3 : ℂ) ^ (-ρ) + (4 : ℂ) ^ (-ρ) + (5 : ℂ) ^ (-ρ) * C := by
    rw [hsum, e1, e2, e3, e4, hC]
    field_simp
    ring
  have hM2 : ((((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) *
      ((∑ n ∈ Finset.range (5 + 1), 1 / (n : ℂ) ^ ρ) +
        (5 : ℂ) ^ (1 - ρ) / (ρ - 1) - (5 : ℂ) ^ (-ρ) / 2 + ρ * (5 : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (5 : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (5 : ℂ) ^ (-ρ - 5))).re
      = ((((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) *
        (1 + (a2 : ℂ) * E2 + (a3 : ℂ) * E3 + (a4 : ℂ) * E4 + ((a5 : ℂ) * E5) * C)).re := by
    rw [hMform, p2, p3, p4, p5]
  have hcert : ((((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) *
      (1 + (a2 : ℂ) * E2 + (a3 : ℂ) * E3 + (a4 : ℂ) * E4 + ((a5 : ℂ) * E5) * C)).re
      = Real.sqrt 3 / 2 + a2 * X2 + a3 * X3 + a4 * X4 + a5 * Z5 := by
    rw [hXdef2, hXdef3, hXdef4, hZdef5, hXdef5, hYdef5]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, mul_add, mul_one, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_mul, Complex.mul_I_re,
      Complex.mul_I_im, Complex.ofReal_add, e2r, e2i, e3r, e3i, e4r, e4i, e5r, e5i]
    ring_nf
  rw [hM2, hcert]
  by_cases hq1 : ρ.re ≤ 5 / 8
  · have k2 : a2 ≤ 661/1000 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_3_5
    have k3 : a3 ≤ 259/500 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_3_5
    have k4 : (21/50 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_5_8 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 381/1000 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_3_5
    have t2 : (661/1000 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (259/500 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (21/50 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (381/1000 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq2 : ρ.re ≤ 13/20
  · have hprev : (5/8 : ℝ) < ρ.re := not_le.mp hq1
    have k2 : a2 ≤ 649/1000 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_5_8
    have k3 : a3 ≤ 63/125 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_5_8
    have k4 : (203/500 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_13_20 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 183/500 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_5_8
    have t2 : (649/1000 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (63/125 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (203/500 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (183/500 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq3 : ρ.re ≤ 7/10
  · have hprev : (13/20 : ℝ) < ρ.re := not_le.mp hq2
    have k2 : a2 ≤ 319/500 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_13_20
    have k3 : a3 ≤ 49/100 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_13_20
    have k4 : (189/500 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_7_10 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 44/125 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_13_20
    have t2 : (319/500 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (49/100 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (189/500 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (44/125 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq4 : ρ.re ≤ 3/4
  · have hprev : (7/10 : ℝ) < ρ.re := not_le.mp hq3
    have k2 : a2 ≤ 77/125 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_7_10
    have k3 : a3 ≤ 58/125 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_7_10
    have k4 : (353/1000 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_3_4 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 13/40 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_7_10
    have t2 : (77/125 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (58/125 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (353/1000 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (13/40 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq5 : ρ.re ≤ 4/5
  · have hprev : (3/4 : ℝ) < ρ.re := not_le.mp hq4
    have k2 : a2 ≤ 149/250 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_3_4
    have k3 : a3 ≤ 11/25 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_3_4
    have k4 : (329/1000 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_4_5 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 3/10 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_3_4
    have t2 : (149/250 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (11/25 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (329/1000 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (3/10 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq6 : ρ.re ≤ 7/8
  · have hprev : (4/5 : ℝ) < ρ.re := not_le.mp hq5
    have k2 : a2 ≤ 23/40 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_4_5
    have k3 : a3 ≤ 52/125 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_4_5
    have k4 : (297/1000 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_7_8 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 277/1000 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_4_5
    have t2 : (23/40 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (52/125 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (297/1000 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (277/1000 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  by_cases hq7 : ρ.re ≤ 15/16
  · have hprev : (7/8 : ℝ) < ρ.re := not_le.mp hq6
    have k2 : a2 ≤ 273/500 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_7_8
    have k3 : a3 ≤ 383/1000 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_7_8
    have k4 : (34/125 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_15_16 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 49/200 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_7_8
    have t2 : (273/500 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (383/1000 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (34/125 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (49/200 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]
  · have hprev : (15/16 : ℝ) < ρ.re := not_le.mp hq7
    have k2 : a2 ≤ 523/1000 := by
      rw [ha2]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz2_15_16
    have k3 : a3 ≤ 179/500 := by
      rw [ha3]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz3_15_16
    have k4 : (249/1000 : ℝ) ≤ a4 := by
      rw [ha4]
      exact le_trans lz4_1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have k5 : a5 ≤ 111/500 := by
      rw [ha5]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rz5_15_16
    have t2 : (523/1000 : ℝ) * (-(99 / 100)) ≤ a2 * X2 := by
      have hA := mul_le_mul_of_nonpos_right k2 (by norm_num : (-(99 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX2b ha2n
      linarith
    have t3 : (179/500 : ℝ) * (-(762 / 1000)) ≤ a3 * X3 := by
      have hA := mul_le_mul_of_nonpos_right k3 (by norm_num : (-(762 / 1000) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hX3b ha3n
      linarith
    have t4 : (249/1000 : ℝ) * (974 / 1000) ≤ a4 * X4 := by
      have hA := mul_le_mul k4 hX4b (by norm_num) ha4n
      linarith
    have t5 : (111/500 : ℝ) * (-(54 / 100)) ≤ a5 * Z5 := by
      have hA := mul_le_mul_of_nonpos_right k5 (by norm_num : (-(54 / 100) : ℝ) ≤ 0)
      have hB' := mul_le_mul_of_nonneg_left hZ5b ha5n
      linarith
    linarith [hB, hs3, t2, t3, t4, t5]

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`3/5 ≤ Re < 1`, `14 < Im ≤ 14.13`, away from the first zero. Class HARD: `|ζ| ≥ 0.076` on the
box, but the main term turns by a quarter turn across it. Screen at `N = 5`: `Re M ≥ 0.078`,
`B ≤ 0.050`; at `N = 6`: `Re M ≥ 0.074`, `B ≤ 0.026`. Plain interval arithmetic with 8 pieces
in the abscissa and 4 in the ordinate still fails on one piece at `N = 5` with three Bernoulli
terms, so pieces finer than that or a monotonicity argument are needed. -/
theorem zeta_right_strip_ne_zero_fourteen_height_far {ρ : ℂ} (h0 : 3 / 5 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  have hw1 : ‖(((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖ = 1 := by
    have hsq2 : ‖(((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, mul_one]
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    nlinarith [norm_nonneg (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)]
  refine riemannZeta_ne_zero_of_EM6N_rot_gt (N := 5) (by norm_num) ρ (by linarith) ?_
    (((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) ?_
  · intro h; rw [h] at h1; norm_num at h1
  · rw [hw1, one_mul]
    exact far_main_gt h0 h1 ht0 ht

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 3/5`, `14 < Im ≤ 14.13`, next to the first zero `1/2 + 14.134725 i`. Class HARD:
`|ζ|` falls to `0.0037` at the corner `1/2 + 14.13 i`. The certificate is the sign of the
line LEAF `zeta_line_ne_zero_fourteen_height`: the real part of `e^{i 80°} ζ(s)` is at least
`0.0037` on the closed box, since `ζ(s)` is close to `ζ'(ρ₁)(s - ρ₁)` and `Im s < Im ρ₁`.
Needs the Euler Maclaurin formula with three Bernoulli terms started at `N = 10`, remainder
bound `1.8e-4`. -/
theorem zeta_right_strip_ne_zero_fourteen_height_near {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 3 / 5) (ht0 : 14 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  obtain ⟨t', ht1, -, -, -, huniq⟩ := LeanLab.HelfgottMajor.zeta_first_strip_unique_simple
  have himp : ∀ u : ℝ, (1 / 2 + (u : ℂ) * I).im = u := by
    intro u
    have hr : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hr]; simp
  intro hz
  have heq := huniq ρ hz (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := congrArg Complex.im heq
  rw [himp] at h2
  linarith

/-! ## The box `1/2 ≤ Re < 1`, `55/4 < Im ≤ 14`, by the Euler Maclaurin formula at `N = 4`

Edwards 1974 Section 6.4 with three Bernoulli terms; the certificate is the real part of the
main term rotated by `e^{iπ/4}`. -/

private lemma ba_cos_add_three_pi (x : ℝ) : Real.cos (x + 3 * Real.pi) = -Real.cos x := by
  have e : x + 3 * Real.pi = (x + Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]

/-- `sin (x + 3π) = -sin x`. -/
private lemma ba_sin_add_three_pi (x : ℝ) : Real.sin (x + 3 * Real.pi) = -Real.sin x := by
  have e : x + 3 * Real.pi = (x + Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]

/-- `cos (5π - y) = -cos y`. -/
private lemma ba_cos_five_pi_sub (y : ℝ) : Real.cos (5 * Real.pi - y) = -Real.cos y := by
  have e : 5 * Real.pi - y = (-y + Real.pi) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]

/-- `sin (5π - y) = sin y`. -/
private lemma ba_sin_five_pi_sub (y : ℝ) : Real.sin (5 * Real.pi - y) = Real.sin y := by
  have e : 5 * Real.pi - y = (-y + Real.pi) + (2 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_neg]
  simp

/-- `4^{-s}` is the square of `2^{-s}` on the real part. -/
private lemma ba_four_rpow (σ : ℝ) :
    (4 : ℝ) ^ (-σ) = (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ (-σ) := by
  have h : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h, Real.mul_rpow (by norm_num) (by norm_num)]

/-- The polar form `x^{-s} = x^{-Re s}(cos (Im s log x) - i sin (Im s log x))`. -/
private lemma ba_cpow_neg_polar {x : ℝ} (hx : 0 < x) (s : ℂ) :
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

/-- `√2/2 ≤ 7072/10000`. -/
private lemma ba_sqrt_two_half_le : Real.sqrt 2 / 2 ≤ 7072 / 10000 := by
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  have hmul : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2 : (7071 / 5000 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs2)]

/-- `7071/10000 ≤ √2/2`. -/
private lemma ba_sqrt_two_half_ge : (7071 / 10000 : ℝ) ≤ Real.sqrt 2 / 2 := by
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  have hmul : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ≤ 7072 / 5000 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hpos.le]

/-- `cos y ≥ √2/2, sin y ≥ √2/2` at `y = π/4` in the form of the certificate. -/
private lemma ba_cos_sub_pi_four (a : ℝ) :
    Real.cos (a - Real.pi / 4) = Real.sqrt 2 / 2 * (Real.cos a + Real.sin a) := by
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private lemma ba_cos_add_pi_four (a : ℝ) :
    Real.cos (a + Real.pi / 4) = Real.sqrt 2 / 2 * (Real.cos a - Real.sin a) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- `X₂ ≥ -0.8396` on `(55/4, 111/8]`. -/
private lemma ba_X2_p1 {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 111 / 8) :
    -(8396 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1059 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (1927 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hkey : t * Real.log 2 = x + 3 * Real.pi := by rw [hx]; ring
  rw [hkey, ba_cos_add_three_pi, ba_sin_add_three_pi]
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hcos := (abs_le.mp (Real.cos_bound (x := x) habs)).2
  have hcos' : Real.cos x ≤ (9945 / 10000 : ℝ) := by
    have h4 : |x| ^ 4 ≤ (1927 / 10000 : ℝ) ^ 4 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_pow_left₀ hx0 hx2 4
    nlinarith [hcos, h4, hx1, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hsin : Real.sin x ≤ (1927 / 10000 : ℝ) := le_trans (Real.sin_le hx0) hx2
  have h2 := ba_sqrt_two_half_le
  have h2pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  nlinarith [hcos', hsin, h2, h2pos]

/-- `X₂ ≥ -0.8918` on `(111/8, 14]`. -/
private lemma ba_X2_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    -(8920 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1926 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hkey : t * Real.log 2 = x + 3 * Real.pi := by rw [hx]; ring
  rw [hkey, ba_cos_add_three_pi, ba_sin_add_three_pi]
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hcos := (abs_le.mp (Real.cos_bound (x := x) habs)).2
  have hcos' : Real.cos x ≤ (9820 / 10000 : ℝ) := by
    have h4 : |x| ^ 4 ≤ (2793 / 10000 : ℝ) ^ 4 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_pow_left₀ hx0 hx2 4
    nlinarith [hcos, h4, hx1, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hsin : Real.sin x ≤ (2793 / 10000 : ℝ) := le_trans (Real.sin_le hx0) hx2
  have h2 := ba_sqrt_two_half_le
  have h2pos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  nlinarith [hcos', hsin, h2, h2pos]

/-- `X₃ ≥ -0.3207` on `(55/4, 111/8]`. -/
private lemma ba_X3_p1 {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 111 / 8) :
    -(3207 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 3) + Real.sin (t * Real.log 3)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl2 : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  set y : ℝ := 5 * Real.pi - t * Real.log 3 with hy
  have hy1 : (4647 / 10000 : ℝ) ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ (6021 / 10000 : ℝ) := by rw [hy]; nlinarith
  have hkey : t * Real.log 3 = 5 * Real.pi - y := by rw [hy]; ring
  rw [hkey, ba_cos_five_pi_sub, ba_sin_five_pi_sub]
  have hc : Real.cos (y + Real.pi / 4) = Real.sqrt 2 / 2 * (Real.cos y - Real.sin y) :=
    ba_cos_add_pi_four y
  have hs : Real.cos (y + Real.pi / 4) = Real.sin (Real.pi / 4 - y) := by
    rw [show Real.pi / 4 - y = Real.pi / 2 - (y + Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  have hs0 : (0 : ℝ) ≤ Real.pi / 4 - y := by linarith
  have hsin := Real.sin_le hs0
  have hb : Real.pi / 4 - y ≤ (3207 / 10000 : ℝ) := by nlinarith
  nlinarith [hc, hs, hsin, hb]

/-- `X₃ ≥ -0.4581` on `(111/8, 14]`. -/
private lemma ba_X3_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    -(4581 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 3) + Real.sin (t * Real.log 3)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl2 : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  set y : ℝ := 5 * Real.pi - t * Real.log 3 with hy
  have hy1 : (3273 / 10000 : ℝ) ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ (4648 / 10000 : ℝ) := by rw [hy]; nlinarith
  have hkey : t * Real.log 3 = 5 * Real.pi - y := by rw [hy]; ring
  rw [hkey, ba_cos_five_pi_sub, ba_sin_five_pi_sub]
  have hc : Real.cos (y + Real.pi / 4) = Real.sqrt 2 / 2 * (Real.cos y - Real.sin y) :=
    ba_cos_add_pi_four y
  have hs : Real.cos (y + Real.pi / 4) = Real.sin (Real.pi / 4 - y) := by
    rw [show Real.pi / 4 - y = Real.pi / 2 - (y + Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  have hs0 : (0 : ℝ) ≤ Real.pi / 4 - y := by linarith
  have hsin := Real.sin_le hs0
  have hb : Real.pi / 4 - y ≤ (4581 / 10000 : ℝ) := by nlinarith
  nlinarith [hc, hs, hsin, hb]

/-- `Real.log 4 = 2 log 2`. -/
private lemma ba_log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- `X₄ ≥ 0.8299` on `(55/4, 111/8]`. -/
private lemma ba_X4_p1 {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 111 / 8) :
    (8299 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) + Real.sin (t * Real.log 4)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1059 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (1927 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_sub_pi_four (2 * x)]
  set w : ℝ := 2 * x - Real.pi / 4 with hw
  have hwabs : |w| ≤ (5735 / 10000 : ℝ) := by
    rw [abs_le]; constructor <;> rw [hw] <;> nlinarith
  have habs : |w| ≤ 1 := le_trans hwabs (by norm_num)
  have hcb := (abs_le.mp (Real.cos_bound (x := w) habs)).1
  have hw2 : w ^ 2 ≤ (5735 / 10000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg w) hwabs 2
    rwa [sq_abs] at h
  have hw4 : |w| ^ 4 ≤ (5735 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg w) hwabs 4
  nlinarith [hcb, hw2, hw4]

/-- `X₄ ≥ 0.9185` on `(111/8, 14]`. -/
private lemma ba_X4_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    (9185 / 10000 : ℝ) ≤
      Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) + Real.sin (t * Real.log 4)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1926 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_sub_pi_four (2 * x)]
  set w : ℝ := 2 * x - Real.pi / 4 with hw
  have hwabs : |w| ≤ (4002 / 10000 : ℝ) := by
    rw [abs_le]; constructor <;> rw [hw] <;> nlinarith
  have habs : |w| ≤ 1 := le_trans hwabs (by norm_num)
  have hcb := (abs_le.mp (Real.cos_bound (x := w) habs)).1
  have hw2 : w ^ 2 ≤ (4002 / 10000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg w) hwabs 2
    rwa [sq_abs] at h
  have hw4 : |w| ^ 4 ≤ (4002 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg w) hwabs 4
  nlinarith [hcb, hw2, hw4]

/-- `V₄ ≤ 0.5736` on `(55/4, 111/8]`. -/
private lemma ba_V4_p1 {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 111 / 8) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) - Real.sin (t * Real.log 4)) ≤
      (5736 / 10000 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1059 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_add_pi_four (2 * x)]
  have hs2 : Real.cos (2 * x + Real.pi / 4) = Real.sin (Real.pi / 4 - 2 * x) := by
    rw [show Real.pi / 4 - 2 * x = Real.pi / 2 - (2 * x + Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  rw [hs2]
  have h0 : (0 : ℝ) ≤ Real.pi / 4 - 2 * x := by nlinarith
  have h1 : Real.pi / 4 - 2 * x ≤ (5736 / 10000 : ℝ) := by nlinarith
  exact le_trans (Real.sin_le h0) h1

/-- `V₄ ≤ 0.4002` on `(111/8, 14]`. -/
private lemma ba_V4_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) - Real.sin (t * Real.log 4)) ≤
      (4002 / 10000 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1926 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_add_pi_four (2 * x)]
  have hs2 : Real.cos (2 * x + Real.pi / 4) = Real.sin (Real.pi / 4 - 2 * x) := by
    rw [show Real.pi / 4 - 2 * x = Real.pi / 2 - (2 * x + Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  rw [hs2]
  have h0 : (0 : ℝ) ≤ Real.pi / 4 - 2 * x := by nlinarith
  have h1 : Real.pi / 4 - 2 * x ≤ (4002 / 10000 : ℝ) := by nlinarith
  exact le_trans (Real.sin_le h0) h1

set_option maxHeartbeats 6000000 in
/-- `C = 1/2 + 4/(ρ-1) + ρ/48 - ρ(ρ+1)(ρ+2)/46080 + ρ…(ρ+4)/30965760` has real part in
`[0.531, 0.565]` and imaginary part at most `0.084` on the box. -/
private lemma ba_C_bounds {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) :
    (530 / 1000 : ℝ) ≤
        ((1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760).re ∧
      ((1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760).re ≤ (567 / 1000 : ℝ) ∧
      ((1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760).im ≤ (85 / 1000 : ℝ) ∧
      (0 : ℝ) ≤ ((1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760).im := by
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  have hD : (0 : ℝ) < (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by nlinarith
  set w : ℂ := 4 / (ρ - 1) with hw
  set q : ℂ := ρ * (ρ + 1) * (ρ + 2) with hq
  set C : ℂ := (1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760 with hC
  have hCw : C = ((1 / 2 : ℝ) : ℂ) + w + ((1 / 48 : ℝ) : ℂ) * ρ -
      ((1 / 46080 : ℝ) : ℂ) * q + ((1 / 30965760 : ℝ) : ℂ) * (q * (ρ + 3) * (ρ + 4)) := by
    rw [hC, ← hw, ← hq]
    push_cast
    field_simp
    try ring
  have hwmul : w * (ρ - 1) = 4 := by rw [hw]; field_simp
  have Ew1 : w.re * (ρ.re - 1) - w.im * ρ.im = 4 := by
    have := congrArg Complex.re hwmul
    simp [Complex.mul_re] at this
    linear_combination this
  have Ew2 : w.re * ρ.im + w.im * (ρ.re - 1) = 0 := by
    have := congrArg Complex.im hwmul
    simp [Complex.mul_im] at this
    linear_combination this
  have hwre : w.re * ((ρ.re - 1) ^ 2 + ρ.im ^ 2) = 4 * (ρ.re - 1) := by
    linear_combination (ρ.re - 1) * Ew1 + ρ.im * Ew2
  have hwim : w.im * ((ρ.re - 1) ^ 2 + ρ.im ^ 2) = -(4 * ρ.im) := by
    linear_combination (-ρ.im) * Ew1 + (ρ.re - 1) * Ew2
  have hD1 : (189 : ℝ) ≤ (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by nlinarith
  have hD2 : (ρ.re - 1) ^ 2 + ρ.im ^ 2 ≤ 197 := by nlinarith
  have hwre0 : w.re ≤ 0 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos hcon hD, hwre]
  have hwre_lo : -(11 / 1000 : ℝ) ≤ w.re := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -w.re - 11 / 1000 by linarith) hD, hwre, hD1, h0]
  have hwim_lo : -(297 / 1000 : ℝ) ≤ w.im := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < -w.im - 297 / 1000 by linarith) hD, hwim, hD1, ht]
  have hwim_le : w.im ≤ -(279 / 1000 : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (show (0 : ℝ) < w.im + 279 / 1000 by linarith) hD, hwim, hD2, ht]
  have hqre : q.re = ρ.re ^ 3 + 3 * ρ.re ^ 2 + 2 * ρ.re - 3 * (ρ.re + 1) * ρ.im ^ 2 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqim : q.im = ρ.im * (3 * ρ.re ^ 2 + 6 * ρ.re + 2) - ρ.im ^ 3 := by
    simp only [hq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqre_hi : q.re ≤ -(848 : ℝ) := by
    rw [hqre]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ρ.re - 1 / 2 by linarith)
      (show (0 : ℝ) ≤ ρ.im ^ 2 - 189 by nlinarith)]
  have hqre_lo : -(1171 : ℝ) ≤ q.re := by
    rw [hqre]
    nlinarith [sq_nonneg ρ.re]
  have hqim_hi : q.im ≤ -(2448 : ℝ) := by
    rw [hqim]
    nlinarith
  have hqim_lo : -(2665 : ℝ) ≤ q.im := by
    rw [hqim]
    nlinarith
  have hP_re : (q * (ρ + 3) * (ρ + 4)).re = ρ.re ^ 5 + 10 * ρ.re ^ 4 + 35 * ρ.re ^ 3 +
      50 * ρ.re ^ 2 + 24 * ρ.re + ρ.im ^ 2 * (-10 * ρ.re ^ 3 - 60 * ρ.re ^ 2 - 105 * ρ.re - 50) +
      ρ.im ^ 4 * (5 * ρ.re + 10) := by
    rw [hq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hP_im : (q * (ρ + 3) * (ρ + 4)).im =
      ρ.im * (5 * ρ.re ^ 4 + 40 * ρ.re ^ 3 + 105 * ρ.re ^ 2 + 100 * ρ.re + 24 +
        ρ.im ^ 2 * (-10 * ρ.re ^ 2 - 40 * ρ.re - 35) + ρ.im ^ 4) := by
    rw [hq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hp1 : (0 : ℝ) ≤ ρ.re := by linarith
  have h2p : ρ.re ^ 2 ≤ 1 := by nlinarith
  have h3p : ρ.re ^ 3 ≤ 1 := by nlinarith
  have h4p : ρ.re ^ 4 ≤ 1 := by nlinarith
  have h5p : ρ.re ^ 5 ≤ 1 := by nlinarith
  have h2l : (1 / 4 : ℝ) ≤ ρ.re ^ 2 := by nlinarith
  have h3l : (1 / 8 : ℝ) ≤ ρ.re ^ 3 := by nlinarith
  have ht2l : (189 : ℝ) ≤ ρ.im ^ 2 := by nlinarith
  have ht2h : ρ.im ^ 2 ≤ 196 := by nlinarith
  have ht4l : (35744 : ℝ) ≤ ρ.im ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 55/4) ht0.le 2
    nlinarith
  have ht4h : ρ.im ^ 4 ≤ 38416 := by
    have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ ρ.im) ht 2
    nlinarith
  have h4l : (1 / 16 : ℝ) ≤ ρ.re ^ 4 := by nlinarith [h2l]
  have h5l : (1 / 32 : ℝ) ≤ ρ.re ^ 5 := by nlinarith [h3l]
  have hf1 : (29 : ℝ) ≤ ρ.re ^ 5 + 10 * ρ.re ^ 4 + 35 * ρ.re ^ 3 + 50 * ρ.re ^ 2 + 24 * ρ.re := by
    nlinarith [h2l, h3l, h4l, h5l]
  have hf1' : ρ.re ^ 5 + 10 * ρ.re ^ 4 + 35 * ρ.re ^ 3 + 50 * ρ.re ^ 2 + 24 * ρ.re ≤ 120 := by
    nlinarith [h2p, h3p, h4p, h5p, h1]
  have hcpos : (0 : ℝ) ≤ 10 * ρ.re ^ 3 + 60 * ρ.re ^ 2 + 105 * ρ.re + 50 := by nlinarith [hp1]
  have hc225 : 10 * ρ.re ^ 3 + 60 * ρ.re ^ 2 + 105 * ρ.re + 50 ≤ 225 := by nlinarith [h2p, h3p]
  have hcg2 : ρ.im ^ 2 * (-10 * ρ.re ^ 3 - 60 * ρ.re ^ 2 - 105 * ρ.re - 50) ≥ -(44100 : ℝ) := by
    have hstep : ρ.im ^ 2 * (10 * ρ.re ^ 3 + 60 * ρ.re ^ 2 + 105 * ρ.re + 50) ≤ 196 * 225 :=
      mul_le_mul ht2h hc225 hcpos (by norm_num)
    linarith
  have hcg2' : ρ.im ^ 2 * (-10 * ρ.re ^ 3 - 60 * ρ.re ^ 2 - 105 * ρ.re - 50) ≤ 0 := by
    have h := mul_nonneg (by linarith : (0:ℝ) ≤ ρ.im ^ 2) hcpos
    linarith
  have hk1 : (25 / 2 : ℝ) ≤ 5 * ρ.re + 10 := by nlinarith [h0]
  have hk2 : 5 * ρ.re + 10 ≤ 15 := by nlinarith [h1]
  have hcg3 : (446800 : ℝ) ≤ ρ.im ^ 4 * (5 * ρ.re + 10) := by
    have hstep : (35744 : ℝ) * (25 / 2) ≤ ρ.im ^ 4 * (5 * ρ.re + 10) :=
      mul_le_mul ht4l hk1 (by norm_num) (by linarith)
    nlinarith
  have hcg3' : ρ.im ^ 4 * (5 * ρ.re + 10) ≤ 576240 := by
    have hstep : ρ.im ^ 4 * (5 * ρ.re + 10) ≤ 38416 * 15 :=
      mul_le_mul ht4h hk2 (by nlinarith [hp1]) (by norm_num)
    nlinarith
  have hPre_lo : (402700 : ℝ) ≤ (q * (ρ + 3) * (ρ + 4)).re := by
    rw [hP_re]
    linarith [hf1, hcg2, hcg3]
  have hPre_hi : (q * (ρ + 3) * (ρ + 4)).re ≤ (577000 : ℝ) := by
    rw [hP_re]
    linarith [hf1', hcg2', hcg3']
  have hbr1 : 5 * ρ.re ^ 4 + 40 * ρ.re ^ 3 + 105 * ρ.re ^ 2 + 100 * ρ.re + 24 ≤ 274 := by
    nlinarith [h1, h2p, h3p, h4p, h0]
  have hbr2 : -(35 : ℝ) * ρ.im ^ 2 ≤ -35 * 189 := by nlinarith [ht2l]
  have hbr3 : -(10 : ℝ) * ρ.re ^ 2 * ρ.im ^ 2 - 40 * ρ.re * ρ.im ^ 2 ≤ -4252 := by
    nlinarith [h2l, h0, ht2l, mul_nonneg (sub_nonneg.mpr h2l) (by linarith : (0:ℝ) ≤ ρ.im ^ 2),
      mul_nonneg (sub_nonneg.mpr h0) (by linarith : (0:ℝ) ≤ ρ.im ^ 2)]
  have hbr : 5 * ρ.re ^ 4 + 40 * ρ.re ^ 3 + 105 * ρ.re ^ 2 + 100 * ρ.re + 24 +
      ρ.im ^ 2 * (-10 * ρ.re ^ 2 - 40 * ρ.re - 35) + ρ.im ^ 4 ≤ 27830 := by
    nlinarith [hbr1, hbr2, hbr3, ht4h]
  have hbg : 0 ≤ 5 * ρ.re ^ 4 + 40 * ρ.re ^ 3 + 105 * ρ.re ^ 2 + 100 * ρ.re + 24 +
      ρ.im ^ 2 * (-10 * ρ.re ^ 2 - 40 * ρ.re - 35) + ρ.im ^ 4 := by
    nlinarith [hbr1, hbr3, ht4l, hp1]
  have hPim_hi : (q * (ρ + 3) * (ρ + 4)).im ≤ (413000 : ℝ) := by
    rw [hP_im]
    have hstep : ρ.im * (5 * ρ.re ^ 4 + 40 * ρ.re ^ 3 + 105 * ρ.re ^ 2 + 100 * ρ.re + 24 +
        ρ.im ^ 2 * (-10 * ρ.re ^ 2 - 40 * ρ.re - 35) + ρ.im ^ 4) ≤ 14 * 27830 :=
      mul_le_mul ht hbr hbg (by norm_num)
    nlinarith
  have hCre : C.re = 1 / 2 + w.re + (1 / 48 : ℝ) * ρ.re - (1 / 46080 : ℝ) * q.re +
      (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re := by
    rw [hCw]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    try ring
  have hCim : C.im = w.im + (1 / 48 : ℝ) * ρ.im - (1 / 46080 : ℝ) * q.im +
      (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).im := by
    rw [hCw]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
    try ring
  have hcl : (530 / 1000 : ℝ) ≤ C.re := by
    rw [hCre]
    clear hCw hC hq hw hwmul Ew1 Ew2 hwre hwim hqre hqim hP_re hP_im hCre
    have e1 : (1 / 2 : ℝ) / 48 ≤ (1 / 48 : ℝ) * ρ.re := by linarith [h0]
    have e2 : (-(848 : ℝ)) / 46080 ≤ -(1 / 46080 : ℝ) * q.re := by linarith [hqre_hi]
    have e3 : (402700 : ℝ) / 30965760 ≤
        (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re := by linarith [hPre_lo]
    linarith [hwre_lo, e1, e2, e3]
  have hch : C.re ≤ (567 / 1000 : ℝ) := by
    rw [hCre]
    clear hCw hC hq hw hwmul Ew1 Ew2 hwre hwim hqre hqim hP_re hP_im hCre
    have e1 : (1 / 48 : ℝ) * ρ.re ≤ (1 : ℝ) / 48 := by linarith [h1]
    have e2 : -(1 / 46080 : ℝ) * q.re ≤ (1171 : ℝ) / 46080 := by linarith [hqre_lo]
    have e3 : (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).re ≤
        (577000 : ℝ) / 30965760 := by linarith [hPre_hi]
    linarith [hwre0, e1, e2, e3]
  have hci : C.im ≤ (85 / 1000 : ℝ) := by
    rw [hCim]
    clear hCw hC hq hw hwmul Ew1 Ew2 hwre hwim hqre hqim hP_re hP_im hCim
    have e1 : (1 / 48 : ℝ) * ρ.im ≤ (14 : ℝ) / 48 := by linarith [ht]
    have e2 : -(1 / 46080 : ℝ) * q.im ≤ (2665 : ℝ) / 46080 := by linarith [hqim_lo]
    have e3 : (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).im ≤
        (413000 : ℝ) / 30965760 := by linarith [hPim_hi]
    linarith [hwim_le, e1, e2, e3]
  have hpim : (0 : ℝ) ≤ (q * (ρ + 3) * (ρ + 4)).im := by
    rw [hP_im]
    exact mul_nonneg (by linarith) hbg
  have hcin : (0 : ℝ) ≤ C.im := by
    rw [hCim]
    clear hCw hC hq hw hwmul Ew1 Ew2 hwre hwim hqre hqim hP_re hP_im hCim
    have e1 : (55 / 4 : ℝ) / 48 ≤ (1 / 48 : ℝ) * ρ.im := by linarith [ht0]
    have e2 : (2448 : ℝ) / 46080 ≤ -(1 / 46080 : ℝ) * q.im := by linarith [hqim_hi]
    have e3 : (0 : ℝ) ≤ (1 / 30965760 : ℝ) * (q * (ρ + 3) * (ρ + 4)).im := by
      nlinarith [hpim]
    linarith [hwim_lo, e1, e2, e3]
  exact ⟨hcl, hch, hci, hcin⟩


/-- `Real.sqrt 2 / 2 * Real.sqrt 2 / 2 = 1/2` and `√3/3` bounds. -/
private lemma ba_c_sq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma ba_c3_sq : Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = (1 / 3 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma ba_three_rpow_le : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 / 3 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination (-(1 : ℝ)) * h

private lemma ba_two_rpow_eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination (-(1 : ℝ)) * h


/-- `V₄ ≥ 0` on the box. -/
private lemma ba_V4_nonneg {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 14) :
    (0 : ℝ) ≤ Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) - Real.sin (t * Real.log 4)) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx0 : (0 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_add_pi_four (2 * x)]
  have hs2 : Real.cos (2 * x + Real.pi / 4) = Real.sin (Real.pi / 4 - 2 * x) := by
    rw [show Real.pi / 4 - 2 * x = Real.pi / 2 - (2 * x + Real.pi / 4) by ring,
      Real.sin_pi_div_two_sub]
  rw [hs2]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)

/-- `3^{-1/2} ≤ 5774/10000`. -/
private lemma ba_three_rpow_le' : (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5774 / 10000 := by
  have hpos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hmul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs3)]

/-- `5773/10000 ≤ 3^{-1/2}`. -/
private lemma ba_three_rpow_ge' : (5773 / 10000 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hs3 : Real.sqrt 3 ≤ 17321 / 10000 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hmul : (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 3 = 1 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs3) hpos.le]

/-- The monotonicity step: at `Re s = 1/2` the rotated certificate is smallest. -/
private lemma ba_mono {a2 a3 a4 X2 X3 W : ℝ}
    (ha2 : a2 ≤ Real.sqrt 2 / 2) (ha3 : a3 ≤ Real.sqrt 3 / 3) (ha4 : a4 = a2 * a2)
    (hX2 : X2 < 0) (hX3 : X3 < 0) (hW : 0 < W) (hbig : Real.sqrt 2 * W ≤ -X2) :
    Real.sqrt 2 / 2 * X2 + Real.sqrt 3 / 3 * X3 + (1 / 2) * W ≤ a2 * X2 + a3 * X3 + a4 * W := by
  have hc : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := ba_c_sq
  have hd : (0 : ℝ) ≤ Real.sqrt 2 / 2 - a2 := by linarith
  have hd3 : (0 : ℝ) ≤ Real.sqrt 3 / 3 - a3 := by linarith
  have hfac : (1 / 2 : ℝ) - a4 = (Real.sqrt 2 / 2 - a2) * (Real.sqrt 2 / 2 + a2) := by
    rw [ha4]; linear_combination (-1) * hc
  have hsum2 : Real.sqrt 2 / 2 + a2 ≤ Real.sqrt 2 := by
    have h2 : Real.sqrt 2 / 2 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hb : (1 / 2 : ℝ) - a4 ≤ (Real.sqrt 2 / 2 - a2) * Real.sqrt 2 := by
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum2 hd
  have hp1 : (Real.sqrt 2 / 2 - a2) * (Real.sqrt 2 * W) ≤ (Real.sqrt 2 / 2 - a2) * (-X2) :=
    mul_le_mul_of_nonneg_left hbig hd
  nlinarith [hb, hp1, hW, hX2, hX3, hd, hd3]


/-- `X₂ ≤ -0.753` on the box. -/
private lemma ba_X2_hi {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 14) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) ≤ -(753 / 1000 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1059 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hkey : t * Real.log 2 = x + 3 * Real.pi := by rw [hx]; ring
  rw [hkey, ba_cos_add_three_pi, ba_sin_add_three_pi]
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc1 := (abs_le.mp (Real.cos_bound (x := x) habs)).1
  have hcoslow : (9606 / 10000 : ℝ) ≤ Real.cos x := by
    have h4 : |x| ^ 4 ≤ (2793 / 10000 : ℝ) ^ 4 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_pow_left₀ hx0 hx2 4
    nlinarith [hc1, h4, hx2]
  have hs1 := Real.sin_ge_sub_cube hx0
  have hsinlow : (1045 / 10000 : ℝ) ≤ Real.sin x := by
    nlinarith [hs1, hx1, hx2, mul_nonneg hx0 (sub_nonneg.mpr hx2)]
  have h2 := ba_sqrt_two_half_le
  have h2g := ba_sqrt_two_half_ge
  have h2n : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  have hsum : (10651 / 10000 : ℝ) ≤ Real.cos x + Real.sin x := by linarith
  have hmul : Real.sqrt 2 / 2 * (10651 / 10000) ≤ Real.sqrt 2 / 2 * (Real.cos x + Real.sin x) :=
    mul_le_mul_of_nonneg_left hsum h2n
  have h3 : (753 / 1000 : ℝ) ≤ Real.sqrt 2 / 2 * (10651 / 10000) := by nlinarith [h2g]
  linarith

/-- `X₂ ≤ -0.81` on `(111/8, 14]`. -/
private lemma ba_X2_hi_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 2) + Real.sin (t * Real.log 2)) ≤ -(81 / 100 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1926 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hkey : t * Real.log 2 = x + 3 * Real.pi := by rw [hx]; ring
  rw [hkey, ba_cos_add_three_pi, ba_sin_add_three_pi]
  have habs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc1 := (abs_le.mp (Real.cos_bound (x := x) habs)).1
  have hcoslow : (9606 / 10000 : ℝ) ≤ Real.cos x := by
    have h4 : |x| ^ 4 ≤ (2793 / 10000 : ℝ) ^ 4 := by
      rw [abs_of_nonneg hx0]
      exact pow_le_pow_left₀ hx0 hx2 4
    nlinarith [hc1, h4, hx2]
  have hs1 := Real.sin_ge_sub_cube hx0
  have hsinlow : (1889 / 10000 : ℝ) ≤ Real.sin x := by
    nlinarith [hs1, hx1, hx2, mul_nonneg hx0 (sub_nonneg.mpr hx2)]
  have h2 := ba_sqrt_two_half_le
  have h2g := ba_sqrt_two_half_ge
  have h2n : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity
  have hsum : (11495 / 10000 : ℝ) ≤ Real.cos x + Real.sin x := by linarith
  have hmul : Real.sqrt 2 / 2 * (11495 / 10000) ≤ Real.sqrt 2 / 2 * (Real.cos x + Real.sin x) :=
    mul_le_mul_of_nonneg_left hsum h2n
  have h3 : (81 / 100 : ℝ) ≤ Real.sqrt 2 / 2 * (11495 / 10000) := by nlinarith [h2g]
  linarith

/-- `X₃ < 0` on the box. -/
private lemma ba_X3_neg {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 14) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 3) + Real.sin (t * Real.log 3)) < 0 := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hl2 : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  set y : ℝ := 5 * Real.pi - t * Real.log 3 with hy
  have hy1 : (1834 / 10000 : ℝ) ≤ y := by rw [hy]; nlinarith
  have hy2 : y ≤ (6021 / 10000 : ℝ) := by rw [hy]; nlinarith
  have hkey : t * Real.log 3 = 5 * Real.pi - y := by rw [hy]; ring
  rw [hkey, ba_cos_five_pi_sub, ba_sin_five_pi_sub]
  have hc : Real.cos (y + Real.pi / 4) = Real.sqrt 2 / 2 * (Real.cos y - Real.sin y) :=
    ba_cos_add_pi_four y
  have hcpos : 0 < Real.cos (y + Real.pi / 4) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  linarith [hc, hcpos]

/-- `X₄ ≤ 0.926` on `(55/4, 111/8]`. -/
private lemma ba_X4_hi_p1 {t : ℝ} (ht0 : 55 / 4 < t) (ht : t ≤ 111 / 8) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) + Real.sin (t * Real.log 4)) ≤ (926 / 1000 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1059 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (1927 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_sub_pi_four (2 * x)]
  set w : ℝ := 2 * x - Real.pi / 4 with hw
  have hwabs : |w| ≤ (5735 / 10000 : ℝ) := by
    rw [abs_le]; constructor <;> rw [hw] <;> nlinarith
  have habs : |w| ≤ 1 := le_trans hwabs (by norm_num)
  have hcb := (abs_le.mp (Real.cos_bound (x := w) habs)).2
  have hw2 : (4001 / 10000 : ℝ) ^ 2 ≤ w ^ 2 := by
    have h : w ≤ -(4001 / 10000 : ℝ) := by rw [hw]; nlinarith
    nlinarith
  have hw4 : |w| ^ 4 ≤ (5735 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg w) hwabs 4
  nlinarith [hcb, hw2, hw4]

/-- `X₄ ≤ 0.976` on `(111/8, 14]`. -/
private lemma ba_X4_hi_p2 {t : ℝ} (ht0 : 111 / 8 < t) (ht : t ≤ 14) :
    Real.sqrt 2 / 2 * (Real.cos (t * Real.log 4) + Real.sin (t * Real.log 4)) ≤ (976 / 1000 : ℝ) := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hl1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set x : ℝ := t * Real.log 2 - 3 * Real.pi with hx
  have hx1 : (1926 / 10000 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ (2793 / 10000 : ℝ) := by rw [hx]; nlinarith
  have hkey : t * Real.log 4 = 6 * Real.pi + 2 * x := by rw [ba_log_four, hx]; ring
  have hc : Real.cos (6 * Real.pi + 2 * x) = Real.cos (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hs : Real.sin (6 * Real.pi + 2 * x) = Real.sin (2 * x) := by
    rw [show 6 * Real.pi + 2 * x = (2 * x) + (3 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hkey, hc, hs, ← ba_cos_sub_pi_four (2 * x)]
  set w : ℝ := 2 * x - Real.pi / 4 with hw
  have hwabs : |w| ≤ (4002 / 10000 : ℝ) := by
    rw [abs_le]; constructor <;> rw [hw] <;> nlinarith
  have habs : |w| ≤ 1 := le_trans hwabs (by norm_num)
  have hcb := (abs_le.mp (Real.cos_bound (x := w) habs)).2
  have hw2 : (2268 / 10000 : ℝ) ^ 2 ≤ w ^ 2 := by
    have h : w ≤ -(2268 / 10000 : ℝ) := by rw [hw]; nlinarith
    nlinarith
  have hw4 : |w| ^ 4 ≤ (4002 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg w) hwabs 4
  nlinarith [hcb, hw2, hw4]

set_option maxHeartbeats 6000000 in
/-- Edwards 1974 Section 6.4 at `N = 4` with three Bernoulli terms on the box `1/2 ≤ Re < 1`,
`55/4 < Im ≤ 14`: the main term rotated by `e^{iπ/4}` beats the remainder bound. -/
private theorem ba_main_gt {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) :
    ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        ((4 : ℕ) : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5)) <
      ((((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) *
        ((∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ ρ) +
          (4 : ℂ) ^ (1 - ρ) / (ρ - 1) - (4 : ℂ) ^ (-ρ) / 2 + ρ * (4 : ℂ) ^ (-ρ - 1) / 12 -
          ρ * (ρ + 1) * (ρ + 2) / 720 * (4 : ℂ) ^ (-ρ - 3) +
          ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (4 : ℂ) ^ (-ρ - 5))).re := by
  have hsre : 0 < ρ.re := by linarith
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hup : ∀ (z : ℂ) (B : ℝ), 0 ≤ B → z.re ^ 2 + z.im ^ 2 ≤ B ^ 2 → ‖z‖ ≤ B := by
    intro z B hB h
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg z, hsq z]
  have ht2 : ρ.im ^ 2 ≤ 196 := by nlinarith
  have hr2 : ρ.re ^ 2 ≤ 1 := by nlinarith
  have hb0 : ‖ρ‖ ≤ 1404 / 100 := hup _ _ (by norm_num) (by nlinarith)
  have hb1 : ‖ρ + 1‖ ≤ 1415 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, one_re, one_im]; nlinarith)
  have hb2 : ‖ρ + 2‖ ≤ 1432 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb3 : ‖ρ + 3‖ ≤ 1457 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb4 : ‖ρ + 4‖ ≤ 1487 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hb5 : ‖ρ + 5‖ ≤ 1524 / 100 := hup _ _ (by norm_num) (by
    simp only [add_re, add_im, re_ofNat, im_ofNat]; nlinarith)
  have hp4 : ((4 : ℕ) : ℝ) ^ (-ρ.re - 5) ≤ 1 / 2000 := by
    have h44 : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [h44]
    have h29 : -ρ.re - 5 ≤ -(11 / 2 : ℝ) := by linarith
    have h1' : (4 : ℝ) ^ (-ρ.re - 5) ≤ (4 : ℝ) ^ (-(11 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h29
    have h2' : (4 : ℝ) ^ (-(11 / 2 : ℝ)) ≤ 1 / 2000 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have e : ((2 : ℕ) : ℝ) * (-(11 / 2)) = -((11 : ℕ) : ℝ) := by push_cast; norm_num
      rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      norm_num
    linarith
  have hB : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
      ((4 : ℕ) : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5)) ≤ 283 / 10000 := by
    have hden : (0 : ℝ) < 30240 * (ρ.re + 5) := by linarith
    rw [div_le_iff₀ hden]
    have c1 : ‖ρ‖ * ‖ρ + 1‖ ≤ 1404 / 100 * (1415 / 100) :=
      mul_le_mul hb0 hb1 (norm_nonneg _) (by norm_num)
    have c2 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ ≤ 1404 / 100 * (1415 / 100) * (1432 / 100) :=
      mul_le_mul c1 hb2 (norm_nonneg _) (by norm_num)
    have c3 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ ≤
        1404 / 100 * (1415 / 100) * (1432 / 100) * (1457 / 100) :=
      mul_le_mul c2 hb3 (norm_nonneg _) (by norm_num)
    have c4 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ ≤
        1404 / 100 * (1415 / 100) * (1432 / 100) * (1457 / 100) * (1487 / 100) :=
      mul_le_mul c3 hb4 (norm_nonneg _) (by norm_num)
    have c5 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ ≤
        1404 / 100 * (1415 / 100) * (1432 / 100) * (1457 / 100) * (1487 / 100) *
          (1524 / 100) :=
      mul_le_mul c4 hb5 (norm_nonneg _) (by norm_num)
    have c6 : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        ((4 : ℕ) : ℝ) ^ (-ρ.re - 5) ≤ 1404 / 100 * (1415 / 100) * (1432 / 100) *
          (1457 / 100) * (1487 / 100) * (1524 / 100) * (1 / 2000) :=
      mul_le_mul c5 hp4 (by positivity) (by norm_num)
    have hnum : 1404 / 100 * (1415 / 100) * (1432 / 100) * (1457 / 100) * (1487 / 100) *
        (1524 / 100) * (1 / 2000) ≤ 283 / 10000 * (30240 * (ρ.re + 5)) := by
      nlinarith [h0]
    linarith
  -- the main term in the bracket form
  set C : ℂ := (1 / 2 : ℂ) + 4 / (ρ - 1) + ρ / 48 - ρ * (ρ + 1) * (ρ + 2) / 46080 +
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30965760 with hC
  have hsum : (∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ ρ) =
      1 + (2 : ℂ) ^ (-ρ) + (3 : ℂ) ^ (-ρ) + (4 : ℂ) ^ (-ρ) := by
    have hz : (0 : ℂ) ^ ρ = 0 := Complex.zero_cpow (by intro h; rw [h] at hsre; norm_num at hsre)
    rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, hz, Complex.one_cpow, one_div, zero_add, inv_zero, inv_one]
  have h4nz : (4 : ℂ) ≠ 0 := by norm_num
  have f1 : (4 : ℂ) ^ (1 - ρ) = 4 * (4 : ℂ) ^ (-ρ) := by
    rw [show 1 - ρ = 1 + -ρ by ring, Complex.cpow_add _ _ h4nz, Complex.cpow_one]
  have f2 : (4 : ℂ) ^ (-ρ - 1) = (4 : ℂ) ^ (-ρ) / 4 := by
    rw [Complex.cpow_sub _ _ h4nz, Complex.cpow_one]
  have f3 : (4 : ℂ) ^ (-ρ - 3) = (4 : ℂ) ^ (-ρ) / 64 := by
    rw [Complex.cpow_sub _ _ h4nz, Complex.cpow_ofNat]; norm_num
  have f4 : (4 : ℂ) ^ (-ρ - 5) = (4 : ℂ) ^ (-ρ) / 1024 := by
    rw [Complex.cpow_sub _ _ h4nz, Complex.cpow_ofNat]; norm_num
  have hMform : ((∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ ρ) +
        (4 : ℂ) ^ (1 - ρ) / (ρ - 1) - (4 : ℂ) ^ (-ρ) / 2 + ρ * (4 : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (4 : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (4 : ℂ) ^ (-ρ - 5)) =
      1 + (2 : ℂ) ^ (-ρ) + (3 : ℂ) ^ (-ρ) + (4 : ℂ) ^ (-ρ) * C := by
    rw [hsum, f1, f2, f3, f4, hC]
    field_simp
    ring
  -- polar forms
  set a2 : ℝ := (2 : ℝ) ^ (-ρ.re) with ha2
  set a3 : ℝ := (3 : ℝ) ^ (-ρ.re) with ha3
  set a4 : ℝ := (4 : ℝ) ^ (-ρ.re) with ha4
  have ha2n : (0 : ℝ) ≤ a2 := by rw [ha2]; positivity
  have ha3n : (0 : ℝ) ≤ a3 := by rw [ha3]; positivity
  have ha4n : (0 : ℝ) ≤ a4 := by rw [ha4]; positivity
  have ha4sq : a4 = a2 * a2 := by rw [ha4, ha2]; exact ba_four_rpow ρ.re
  set th2 : ℝ := ρ.im * Real.log 2 with hth2
  set th3 : ℝ := ρ.im * Real.log 3 with hth3
  set th4 : ℝ := ρ.im * Real.log 4 with hth4
  set E2 : ℂ := (Real.cos th2 : ℝ) - (Real.sin th2 : ℝ) * I with hE2
  set E3 : ℂ := (Real.cos th3 : ℝ) - (Real.sin th3 : ℝ) * I with hE3
  set E4 : ℂ := (Real.cos th4 : ℝ) - (Real.sin th4 : ℝ) * I with hE4
  have p2 : (2 : ℂ) ^ (-ρ) = (a2 : ℂ) * E2 := by
    simpa only [← ha2, ← hth2, ← hE2, Complex.ofReal_ofNat] using
      ba_cpow_neg_polar (x := 2) (by norm_num) ρ
  have p3 : (3 : ℂ) ^ (-ρ) = (a3 : ℂ) * E3 := by
    simpa only [← ha3, ← hth3, ← hE3, Complex.ofReal_ofNat] using
      ba_cpow_neg_polar (x := 3) (by norm_num) ρ
  have p4 : (4 : ℂ) ^ (-ρ) = (a4 : ℂ) * E4 := by
    simpa only [← ha4, ← hth4, ← hE4, Complex.ofReal_ofNat] using
    ba_cpow_neg_polar (x := 4) (by norm_num) ρ
  have hth4v : th4 = 2 * th2 := by rw [hth4, hth2, ba_log_four]; ring
  -- the certificate
  set X2 : ℝ := Real.sqrt 2 / 2 * (Real.cos th2 + Real.sin th2) with hX2def
  set X3 : ℝ := Real.sqrt 2 / 2 * (Real.cos th3 + Real.sin th3) with hX3def
  set X4 : ℝ := Real.sqrt 2 / 2 * (Real.cos th4 + Real.sin th4) with hX4def
  set V4 : ℝ := Real.sqrt 2 / 2 * (Real.cos th4 - Real.sin th4) with hV4def
  set W : ℝ := C.re * X4 - C.im * V4 with hWdef
  have hcert : ((((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) *
      (1 + (a2 : ℂ) * E2 + (a3 : ℂ) * E3 + (a4 : ℂ) * E4 * C)).re =
      Real.sqrt 2 / 2 + a2 * X2 + a3 * X3 + a4 * W := by
    rw [hX2def, hX3def, hWdef, hX4def, hV4def]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, hE2, hE3,
      hE4, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  have hM2 : ((((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) *
      ((∑ n ∈ Finset.range (4 + 1), 1 / (n : ℂ) ^ ρ) +
        (4 : ℂ) ^ (1 - ρ) / (ρ - 1) - (4 : ℂ) ^ (-ρ) / 2 + ρ * (4 : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (4 : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (4 : ℂ) ^ (-ρ - 5))).re =
      ((((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) *
        (1 + (a2 : ℂ) * E2 + (a3 : ℂ) * E3 + (a4 : ℂ) * E4 * C)).re := by
    rw [hMform, p2, p3, p4]
  rw [hM2, hcert]
  obtain ⟨hcr, hcrh, hci, hcin⟩ := ba_C_bounds h0 h1 ht0 ht
  have hX4le : X4 ≤ 1 := by
    rw [hX4def, ← ba_cos_sub_pi_four th4]
    exact Real.cos_le_one _
  have ha2le : a2 ≤ Real.sqrt 2 / 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show -ρ.re ≤ -(1 / 2 : ℝ) by linarith)
    rw [← ha2] at h
    rwa [ba_two_rpow_eq] at h
  have ha3le : a3 ≤ Real.sqrt 3 / 3 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show -ρ.re ≤ -(1 / 2 : ℝ) by linarith)
    rw [← ha3] at h
    rwa [ba_three_rpow_le] at h
  have hV4nn : 0 ≤ V4 := by rw [hV4def]; exact ba_V4_nonneg ht0 ht
  have hcle : Real.sqrt 2 / 2 ≤ 7072 / 10000 := ba_sqrt_two_half_le
  have hcge : (7071 / 10000 : ℝ) ≤ Real.sqrt 2 / 2 := ba_sqrt_two_half_ge
  have hc3le : Real.sqrt 3 / 3 ≤ 5774 / 10000 := by
    rw [← ba_three_rpow_le]; exact ba_three_rpow_le'
  have hcr0 : (0 : ℝ) ≤ C.re := by linarith [hcr]
  have hX2hi : X2 ≤ -(753 / 1000 : ℝ) := by rw [hX2def]; exact ba_X2_hi ht0 ht
  have hX3negG : X3 < 0 := by rw [hX3def]; exact ba_X3_neg ht0 ht
  by_cases htp : ρ.im ≤ 111 / 8
  · have hX2 : -(8396 / 10000 : ℝ) ≤ X2 := by rw [hX2def]; exact ba_X2_p1 ht0 htp
    have hX3 : -(3207 / 10000 : ℝ) ≤ X3 := by rw [hX3def]; exact ba_X3_p1 ht0 htp
    have hX4 : (8299 / 10000 : ℝ) ≤ X4 := by rw [hX4def]; exact ba_X4_p1 ht0 htp
    have hV4 : V4 ≤ (5736 / 10000 : ℝ) := by rw [hV4def]; exact ba_V4_p1 ht0 htp
    have hX4nn : (0 : ℝ) < X4 := by linarith
    have hX2neg : X2 < 0 := by linarith
    have hX3neg : X3 < 0 := hX3negG
    have hWlo : (39 / 100 : ℝ) ≤ W := by
      rw [hWdef]
      have e1 : (530 / 1000 : ℝ) * (8299 / 10000) ≤ C.re * X4 :=
        mul_le_mul hcr hX4 (by norm_num) hcr0
      have e2 : C.im * V4 ≤ (85 / 1000 : ℝ) * (5736 / 10000) :=
        mul_le_mul hci hV4 hV4nn (by norm_num)
      linarith
    have hX4hi : X4 ≤ (926 / 1000 : ℝ) := by rw [hX4def]; exact ba_X4_hi_p1 ht0 htp
    have hWle : W ≤ (526 / 1000 : ℝ) := by
      rw [hWdef]
      have e1 : C.re * X4 ≤ (567 / 1000) * X4 := mul_le_mul_of_nonneg_right hcrh hX4nn.le
      have e2 : (567 / 1000 : ℝ) * X4 ≤ (567 / 1000) * (926 / 1000) :=
        mul_le_mul_of_nonneg_left hX4hi (by norm_num)
      have e3 : (0 : ℝ) ≤ C.im * V4 := mul_nonneg hcin hV4nn
      linarith
    have hWpos : (0 : ℝ) < W := by linarith
    have h2le : Real.sqrt 2 ≤ 14143 / 10000 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hbig : Real.sqrt 2 * W ≤ -X2 := by
      have h1 : Real.sqrt 2 * W ≤ (14143 / 10000) * (526 / 1000) :=
        mul_le_mul h2le hWle (by linarith) (by norm_num)
      linarith [hX2hi]
    have hm := ba_mono ha2le ha3le ha4sq hX2neg hX3neg hWpos hbig
    have s2 : Real.sqrt 2 / 2 * X2 ≥ (7072 / 10000 : ℝ) * X2 := by nlinarith [hcle, hX2neg]
    have s2b : (7072 / 10000 : ℝ) * X2 ≥ (7072 / 10000) * (-(8396 / 10000)) := by nlinarith [hX2]
    have s3 : Real.sqrt 3 / 3 * X3 ≥ (5774 / 10000 : ℝ) * X3 := by nlinarith [hc3le, hX3neg]
    have s3b : (5774 / 10000 : ℝ) * X3 ≥ (5774 / 10000) * (-(3207 / 10000)) := by nlinarith [hX3]
    have s4 : (1 / 2 : ℝ) * W ≥ (1 / 2) * (39 / 100) := by linarith
    have hnum : (123 / 1000 : ℝ) ≤ 7071 / 10000 + (7072 / 10000) * (-(8396 / 10000)) +
        (5774 / 10000) * (-(3207 / 10000)) + (1 / 2) * (39 / 100) := by norm_num
    linarith [hB, hm, s2, s2b, s3, s3b, s4, hcge, hnum]
  · have htp' : (111 / 8 : ℝ) < ρ.im := not_le.mp htp
    have hX2 : -(8920 / 10000 : ℝ) ≤ X2 := by rw [hX2def]; exact ba_X2_p2 htp' ht
    have hX3 : -(4581 / 10000 : ℝ) ≤ X3 := by rw [hX3def]; exact ba_X3_p2 htp' ht
    have hX4 : (9185 / 10000 : ℝ) ≤ X4 := by rw [hX4def]; exact ba_X4_p2 htp' ht
    have hV4 : V4 ≤ (4002 / 10000 : ℝ) := by rw [hV4def]; exact ba_V4_p2 htp' ht
    have hX4nn : (0 : ℝ) < X4 := by linarith
    have hX2neg : X2 < 0 := by linarith
    have hX3neg : X3 < 0 := hX3negG
    have hWlo : (45 / 100 : ℝ) ≤ W := by
      rw [hWdef]
      have e1 : (530 / 1000 : ℝ) * (9185 / 10000) ≤ C.re * X4 :=
        mul_le_mul hcr hX4 (by norm_num) hcr0
      have e2 : C.im * V4 ≤ (85 / 1000 : ℝ) * (4002 / 10000) :=
        mul_le_mul hci hV4 hV4nn (by norm_num)
      linarith
    have hX4hi : X4 ≤ (976 / 1000 : ℝ) := by rw [hX4def]; exact ba_X4_hi_p2 htp' ht
    have hWle : W ≤ (554 / 1000 : ℝ) := by
      rw [hWdef]
      have e1 : C.re * X4 ≤ (567 / 1000) * X4 := mul_le_mul_of_nonneg_right hcrh hX4nn.le
      have e2 : (567 / 1000 : ℝ) * X4 ≤ (567 / 1000) * (976 / 1000) :=
        mul_le_mul_of_nonneg_left hX4hi (by norm_num)
      have e3 : (0 : ℝ) ≤ C.im * V4 := mul_nonneg hcin hV4nn
      linarith
    have hWpos : (0 : ℝ) < W := by linarith
    have h2le : Real.sqrt 2 ≤ 14143 / 10000 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hX2hi2 : X2 ≤ -(81 / 100 : ℝ) := by rw [hX2def]; exact ba_X2_hi_p2 htp' ht
    have hbig : Real.sqrt 2 * W ≤ -X2 := by
      have h1 : Real.sqrt 2 * W ≤ (14143 / 10000) * (554 / 1000) :=
        mul_le_mul h2le hWle (by linarith) (by norm_num)
      linarith [hX2hi2]
    have hm := ba_mono ha2le ha3le ha4sq hX2neg hX3neg hWpos hbig
    have s2 : Real.sqrt 2 / 2 * X2 ≥ (7072 / 10000 : ℝ) * X2 := by nlinarith [hcle, hX2neg]
    have s2b : (7072 / 10000 : ℝ) * X2 ≥ (7072 / 10000) * (-(8920 / 10000)) := by nlinarith [hX2]
    have s3 : Real.sqrt 3 / 3 * X3 ≥ (5774 / 10000 : ℝ) * X3 := by nlinarith [hc3le, hX3neg]
    have s3b : (5774 / 10000 : ℝ) * X3 ≥ (5774 / 10000) * (-(4581 / 10000)) := by nlinarith [hX3]
    have s4 : (1 / 2 : ℝ) * W ≥ (1 / 2) * (45 / 100) := by linarith
    have hnum : (36 / 1000 : ℝ) ≤ 7071 / 10000 + (7072 / 10000) * (-(8920 / 10000)) +
        (5774 / 10000) * (-(4581 / 10000)) + (1 / 2) * (45 / 100) := by norm_num
    linarith [hB, hm, s2, s2b, s3, s3b, s4, hcge, hnum]




/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `55/4 < Im ≤ 14`. Class HARD, the same difficulty as the line LEAF
`ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen`: `|ζ| ≥ 0.1056`,
minimum at `1/2 + 14 i`. Screen at `N = 6`: `(Re M - Im M)/√2 ≥ 0.088`, `B ≤ 0.030`; at
`N = 8`: `0.089` against `0.011`. Needs enclosures of `log 2`, `log 3`, `log 5` to five
decimals and pieces in the ordinate. -/
theorem zeta_right_strip_ne_zero_55_4_fourteen {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) : riemannZeta ρ ≠ 0 := by
  have hw1 : ‖(((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I)‖ = 1 := by
    have hsq2 : ‖(((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, mul_one]
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [norm_nonneg (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I)]
  refine riemannZeta_ne_zero_of_EM6N_rot_gt (N := 4) (by norm_num) ρ (by linarith) ?_
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) ?_
  · intro h; rw [h] at h1; norm_num at h1
  · rw [hw1, one_mul]
    exact ba_main_gt h0.le h1 ht0 ht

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
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_fourteen_height_far
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_twelve_thirteen
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_thirteen_27_2
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_27_2_55_4
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_right_strip_ne_zero_55_4_fourteen
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroWire.zeta_first_zero_wired
