import LeanLab.HelfgottMajor.SPLIT_zeta_em6_six_seven_half
import LeanLab.HelfgottMajor.ZetaLineEM4N1129

/-!
# The critical line above height `15/2`, burst fable-20261129 S3

The open leaf `SplitZetaEM6.riemannZeta_critical_line_ne_zero_seven_half_first_zero` asks for
`ζ(1/2 + it) ≠ 0` on `15/2 < t < 14.134`, Gram 1903, cited in Helfgott arXiv 1305.2897v4
Section 4.6 page 56 through Platt.

* PROVED `riemannZeta_ne_zero_of_EM6_main_gt`: the nonvanishing criterion behind
  `riemannZeta_ne_zero_six_seven_half`, isolated from the box: if the three Bernoulli main term
  beats the remainder bound at `s` then `ζ(s) ≠ 0`.
* PROVED `zeta_line_seven_half_poly`, `zeta_line_ineq`: on `Re s = 1/2` the box inequality
  holds for `|t| ≤ 33/4`. The difference of squares is `-u⁶ + …` in `u = t²` with first
  positive root `u ≈ 68.304`, `t ≈ 8.2646`, so `33/4` is close to the end of the reach of the
  formula of `riemannZeta_eq_EM6` on the line.
* PROVED `riemannZeta_critical_line_ne_zero_seven_half_33_4`: the range `(15/2, 33/4]`.
* The ranges `(33/4, 10]` and `(10, 12]` use the Euler Maclaurin certificates from
  `ZetaLineEM4N1129`. The ranges `(12, 13]`, `(13, 14]` and `(14, 14.134)` have separate bounds.
* PROVED twin `riemannZeta_critical_line_ne_zero_seven_half_first_zero_of_leaves`, exactly the
  statement of the open leaf.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLineSevenHalf1129
open Complex Set MeasureTheory
open LeanLab.HelfgottMajor.Feed1122ZetaEM4 LeanLab.HelfgottMajor.SplitZetaEM6

/-- The nonvanishing criterion of the formula with three Bernoulli terms, Edwards 1974
Chapter 6: if at `s`, `Re s > 0`, `s ≠ 1`, the main term of `riemannZeta_eq_EM6` is larger in
norm than the remainder bound `|s|…|s+5| / (30240 (Re s + 5))`, then `ζ(s) ≠ 0`. -/
theorem riemannZeta_ne_zero_of_EM6_main_gt (ρ : ℂ) (h0 : 0 < ρ.re) (hρ1 : ρ ≠ 1)
    (hlt : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / (30240 * (ρ.re + 5)) <
      ‖(ρ + 2) * (ρ + 3) / (12 * (ρ - 1)) - ρ * (ρ + 1) * (ρ + 2) / 720 +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240‖) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hEM := riemannZeta_eq_EM6 h0 hρ1
  set I := ∫ x in Set.Ioi (1 : ℝ),
    ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
      1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-ρ - 6) with hI
  have hmain : (ρ + 2) * (ρ + 3) / (12 * (ρ - 1)) - ρ * (ρ + 1) * (ρ + 2) / 720 +
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) * (ρ + 5) / 2 * I := by
    rw [hz] at hEM; linear_combination -hEM
  have hIle : ‖I‖ ≤ 1 / 15120 / (-(-ρ - 6).re - 1) :=
    norm_weight_int_le (by fun_prop) abs_B6_le (by simp; linarith)
  have hre : (-(-ρ - 6).re - 1) = ρ.re + 5 := by simp; ring
  rw [hre] at hIle
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hIle hpos
  have hσ : 0 < ρ.re + 5 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 *
      (1 / 15120 / (ρ.re + 5)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / (30240 * (ρ.re + 5)) := by
    field_simp
    ring
  linarith

/-- The polynomial form of the box inequality of `zeta_box_six_seven_half_poly` on the critical
line `x = 1/2`, for `t² ≤ (33/4)²`. With `u = t²` and `U = 1089/16` the difference is
`(U - u)(u⁵ + a₄u⁴ + a₃u³ + a₂u² + a₁u + a₀) + h₀`, all `a_k > 0` and `h₀ > 0`: the Horner
scheme of the difference at `U`, whose intermediate values are all negative. -/
lemma zeta_line_seven_half_poly (x t : ℝ) (hx : x = 1 / 2) (ht : t ^ 2 ≤ (33 / 4) ^ 2) :
    (x ^ 2 + t ^ 2) * ((x + 1) ^ 2 + t ^ 2) * ((x + 3) ^ 2 + t ^ 2) * ((x + 4) ^ 2 + t ^ 2) *
        ((x + 5) ^ 2 + t ^ 2) * ((x - 1) ^ 2 + t ^ 2) <
      (x + 5) ^ 2 * ((5 * t ^ 4 * x + 7 * t ^ 4 - 10 * t ^ 2 * x ^ 3 - 42 * t ^ 2 * x ^ 2 +
          93 * t ^ 2 * x + 7 * t ^ 2 + x ^ 5 + 7 * x ^ 4 - 31 * x ^ 3 - 7 * x ^ 2 + 2550 * x +
          7560) ^ 2 +
        (t ^ 5 - 10 * t ^ 3 * x ^ 2 - 28 * t ^ 3 * x + 31 * t ^ 3 + 5 * t * x ^ 4 +
          28 * t * x ^ 3 - 93 * t * x ^ 2 - 14 * t * x + 2550 * t) ^ 2) := by
  subst hx
  have e : ((1 / 2 : ℝ) + 5) ^ 2 * ((5 * t ^ 4 * (1 / 2) + 7 * t ^ 4 - 10 * t ^ 2 * (1 / 2) ^ 3 -
          42 * t ^ 2 * (1 / 2) ^ 2 + 93 * t ^ 2 * (1 / 2) + 7 * t ^ 2 + (1 / 2) ^ 5 +
          7 * (1 / 2) ^ 4 - 31 * (1 / 2) ^ 3 - 7 * (1 / 2) ^ 2 + 2550 * (1 / 2) + 7560) ^ 2 +
        (t ^ 5 - 10 * t ^ 3 * (1 / 2) ^ 2 - 28 * t ^ 3 * (1 / 2) + 31 * t ^ 3 +
          5 * t * (1 / 2) ^ 4 + 28 * t * (1 / 2) ^ 3 - 93 * t * (1 / 2) ^ 2 -
          14 * t * (1 / 2) + 2550 * t) ^ 2) -
      (((1 / 2 : ℝ)) ^ 2 + t ^ 2) * ((1 / 2 + 1) ^ 2 + t ^ 2) * ((1 / 2 + 3) ^ 2 + t ^ 2) *
        ((1 / 2 + 4) ^ 2 + t ^ 2) * ((1 / 2 + 5) ^ 2 + t ^ 2) * ((1 / 2 - 1) ^ 2 + t ^ 2) =
      (1089 / 16 - t ^ 2) * ((t ^ 2) ^ 5 + 1653 / 16 * (t ^ 2) ^ 4 +
        1236309 / 256 * (t ^ 2) ^ 3 + 641553685 / 4096 * (t ^ 2) ^ 2 +
        218969797461 / 65536 * t ^ 2 + 13080203640981 / 1048576) +
      25324297697510955 / 16777216 := by
    ring
  rw [← sub_pos, e]
  have h1 : 0 ≤ 1089 / 16 - t ^ 2 := by linarith
  have h2 : 0 ≤ (t ^ 2) ^ 5 + 1653 / 16 * (t ^ 2) ^ 4 +
        1236309 / 256 * (t ^ 2) ^ 3 + 641553685 / 4096 * (t ^ 2) ^ 2 +
        218969797461 / 65536 * t ^ 2 + 13080203640981 / 1048576 := by positivity
  have := mul_nonneg h1 h2
  linarith

/-- The box inequality for the formula with three Bernoulli terms on the critical line,
`Re s = 1/2`, `(Im s)² ≤ (33/4)²`, the main terms combined as `(s+2) Q(s)/(30240(s-1))` as in
`zeta_box_six_seven_half_ineq`. -/
lemma zeta_line_ineq (s : ℂ) (hre : s.re = 1 / 2) (ht : s.im ^ 2 ≤ (33 / 4) ^ 2) :
    ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖ / (30240 * (s.re + 5)) <
      ‖(s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
        s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240‖ := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have heq : (s + 2) * (s + 3) / (12 * (s - 1)) - s * (s + 1) * (s + 2) / 720 +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 =
      (s + 2) * (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)) /
        (30240 * (s - 1)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1
  have hn2 : 0 < ‖s + 2‖ := by
    rw [norm_pos_iff]; intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ : 0 < s.re + 5 := by linarith
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : ‖s‖ * ‖s + 1‖ * ‖s + 3‖ * ‖s + 4‖ * ‖s + 5‖ * ‖s - 1‖ <
      (s.re + 5) * ‖2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq s, hsq (s + 1), hsq (s + 3),
      hsq (s + 4), hsq (s + 5), hsq (s - 1),
      hsq (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4))]
    have hre' : (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)).re =
        5 * s.im ^ 4 * s.re + 7 * s.im ^ 4 - 10 * s.im ^ 2 * s.re ^ 3 -
          42 * s.im ^ 2 * s.re ^ 2 + 93 * s.im ^ 2 * s.re + 7 * s.im ^ 2 + s.re ^ 5 +
          7 * s.re ^ 4 - 31 * s.re ^ 3 - 7 * s.re ^ 2 + 2550 * s.re + 7560 := by
      simp [pow_succ, mul_re, mul_im]; ring
    have him : (2520 * (s + 3) - 42 * (s ^ 3 - s) + (s ^ 3 - s) * (s + 3) * (s + 4)).im =
        s.im ^ 5 - 10 * s.im ^ 3 * s.re ^ 2 - 28 * s.im ^ 3 * s.re + 31 * s.im ^ 3 +
          5 * s.im * s.re ^ 4 + 28 * s.im * s.re ^ 3 - 93 * s.im * s.re ^ 2 -
          14 * s.im * s.re + 2550 * s.im := by
      simp [pow_succ, mul_re, mul_im]; ring
    rw [hre', him]
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, re_ofNat, im_ofNat, add_zero,
      sub_zero]
    exact zeta_line_seven_half_poly s.re s.im hre ht
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < ‖s + 2‖ * 30240 := by positivity
  have := mul_lt_mul_of_pos_left key hp
  nlinarith [this]

/-- Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the range
`(15/2, 33/4]` of the critical line: `ζ(1/2 + it) ≠ 0`. Proof by the formula with three
Bernoulli terms `riemannZeta_eq_EM6` and the line inequality `zeta_line_ineq`. -/
theorem riemannZeta_critical_line_ne_zero_seven_half_33_4 {t : ℝ} (ht0 : 15 / 2 < t)
    (ht : t ≤ 33 / 4) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; norm_num at this
  refine riemannZeta_ne_zero_of_EM6_main_gt _ (by rw [hre]; norm_num) h1
    (zeta_line_ineq _ hre ?_)
  rw [him]
  nlinarith

/-- LEAF: Gram, Note sur les zéros de la fonction ζ(s) de Riemann, Acta Math. 27 1903, cited in
Helfgott arXiv 1305.2897v4 Section 4.6 page 56 through Platt's verification [Pla11], the range
`(33/4, 10]` of the critical line. Class MEDIUM: `|ζ(1/2+it)| ≥ 1.339` on the range, and the
Euler Maclaurin formula started at `N = 3` with two Bernoulli terms has remainder at most
`0.094`: for `33/4 < t ≤ 10`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_33_4_ten {t : ℝ} (ht0 : 33 / 4 < t) (ht : t ≤ 10) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  exact ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_33_4_ten_proved ht0 ht

/-- LEAF: Gram, Acta Math. 27 1903, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt's verification [Pla11], the range `(10, 12]` of the critical line. Class MEDIUM:
`|ζ(1/2+it)| ≥ 1.259` on the range, Euler Maclaurin started at `N = 3` with two Bernoulli
terms has remainder at most `0.19`: for `10 < t ≤ 12`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_ten_twelve {t : ℝ} (ht0 : 10 < t) (ht : t ≤ 12) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  exact ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_ten_twelve_proved ht0 ht

/-- LEAF: Gram, Acta Math. 27 1903, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt's verification [Pla11], the range `(12, 13]` of the critical line. Class MEDIUM:
`|ζ(1/2+it)| ≥ 0.791` on the range, Euler Maclaurin started at `N = 3` with three Bernoulli
terms has remainder at most `0.085`: for `12 < t ≤ 13`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_twelve_thirteen {t : ℝ} (ht0 : 12 < t)
    (ht : t ≤ 13) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  exact LeanLab.HelfgottMajor.SplitGramLineBelowFirstZero.riemannZeta_critical_line_ne_zero_six_first_zero (by linarith) (by linarith)

/-- LEAF: Gram, Acta Math. 27 1903, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt's verification [Pla11], the range `(13, 14]` of the critical line. Class HARD:
`|ζ(1/2+it)| ≥ 0.105` on the range, Euler Maclaurin started at `N = 4` with three Bernoulli
terms has remainder at most `0.027`: for `13 < t ≤ 14`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_thirteen_fourteen {t : ℝ} (ht0 : 13 < t)
    (ht : t ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  sorry

/-- LEAF: Gram, Acta Math. 27 1903, the first zero on the critical line is at height
`14.134725`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56 through Platt's
verification [Pla11], the range `(14, 14.134)` of the critical line. Class HARD:
`|ζ(1/2+it)|` falls to `5.75e-4` at `14.134`, so a norm estimate needs a remainder below that;
the sign of the Hardy function, or of a rotated real part, with Euler Maclaurin started at
`N = 6` and six Bernoulli terms, remainder at most `1.1e-5`, is the fitting certificate: for
`14 < t < 14.134`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_fourteen_first_zero {t : ℝ} (ht0 : 14 < t)
    (ht : t < 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  sorry

/-- `SplitZetaEM6.riemannZeta_critical_line_ne_zero_seven_half_first_zero`, exactly its
statement, from the proved range `(15/2, 33/4]` and the five line leaves above `33/4`. -/
theorem riemannZeta_critical_line_ne_zero_seven_half_first_zero_of_leaves {t : ℝ}
    (ht0 : 15 / 2 < t) (ht : t < 14.134) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  rcases le_or_gt t (33 / 4) with h1 | h1
  · exact riemannZeta_critical_line_ne_zero_seven_half_33_4 ht0 h1
  rcases le_or_gt t 10 with h2 | h2
  · exact riemannZeta_critical_line_ne_zero_33_4_ten h1 h2
  rcases le_or_gt t 12 with h3 | h3
  · exact riemannZeta_critical_line_ne_zero_ten_twelve h2 h3
  rcases le_or_gt t 13 with h4 | h4
  · exact riemannZeta_critical_line_ne_zero_twelve_thirteen h3 h4
  rcases le_or_gt t 14 with h5 | h5
  · exact riemannZeta_critical_line_ne_zero_thirteen_fourteen h4 h5
  · exact riemannZeta_critical_line_ne_zero_fourteen_first_zero h5 ht

example : type_of% @riemannZeta_critical_line_ne_zero_seven_half_first_zero_of_leaves =
    type_of% @riemannZeta_critical_line_ne_zero_seven_half_first_zero := rfl

end LeanLab.HelfgottMajor.ZetaLineSevenHalf1129

#print axioms LeanLab.HelfgottMajor.ZetaLineSevenHalf1129.riemannZeta_ne_zero_of_EM6_main_gt
#print axioms LeanLab.HelfgottMajor.ZetaLineSevenHalf1129.zeta_line_seven_half_poly
#print axioms LeanLab.HelfgottMajor.ZetaLineSevenHalf1129.zeta_line_ineq
#print axioms LeanLab.HelfgottMajor.ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_seven_half_33_4
#print axioms LeanLab.HelfgottMajor.ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_seven_half_first_zero_of_leaves

