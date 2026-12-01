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

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `15/2 < Im ≤ 10`. Class EASY. The proof of the line range
`ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_33_4_ten` carries over: at `N = 3` the angle
`t log 2` lies between `3π/2` and `5π/2`, so `Re M ≥ 1 - 3^{-σ} |c(s)|` with `|c(s)| ≤ 5/4`.
Screen: `Re M ≥ 1.11`, `B ≤ 0.094`. -/
theorem zeta_right_strip_ne_zero_seven_half_ten {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 15 / 2 < ρ.im) (ht : ρ.im ≤ 10) : riemannZeta ρ ≠ 0 := by
  sorry

/-- LEAF: book Part I section 3.7.3.3 page 86 with [Edw74, section 6.1], the box
`1/2 < Re < 1`, `10 < Im ≤ 12`. Class MEDIUM. Method of the line range
`ZetaLineEMN1129.zeta_line_EM4_three_trig_gt_ten_twelve`, `N = 3`, certificate the real part.
Screen: `Re M ≥ 0.96`, `B ≤ 0.19`. -/
theorem zeta_right_strip_ne_zero_ten_twelve {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 10 < ρ.im) (ht : ρ.im ≤ 12) : riemannZeta ρ ≠ 0 := by
  sorry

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
