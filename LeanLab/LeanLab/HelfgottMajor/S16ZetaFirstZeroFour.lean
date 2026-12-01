import LeanLab.HelfgottMajor.S16ZetaStripTenTwelve
import LeanLab.HelfgottMajor.S16ZetaStripTwelveThirteen
import LeanLab.HelfgottMajor.S16ZetaStripThirteen27Half
import LeanLab.HelfgottMajor.S16ZetaStrip27Half
import LeanLab.HelfgottMajor.S16ZetaLine55Fourteen

/-!
# `BookZeroSplit1122.zeta_first_zero` on four leaves, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86: the first non-trivial zero of zeta has imaginary part
14.13472..., cited to [Gra03] and [Edw74, section 6.1]. `S16ZetaFirstZeroWire.lean` proved the
lab leaf from ten leaves. Six of them are now PROVED: the five boxes of the open right half of
the strip with ordinate in `(15/2, 55/4]`, files `S16ZetaStrip*.lean`, and the line range
`(55/4, 14]`, file `S16ZetaLine55Fourteen.lean`. This file wires the proved twins in, so the
exact statement of `zeta_first_zero` rests on four leaves of `S16ZetaFirstZeroWire`, all HARD
and all with ordinate above `55/4`:

* `zeta_line_ne_zero_fourteen_height`, the line on `(14, 14.13]`;
* `zeta_right_strip_ne_zero_55_4_fourteen`, `1/2 < Re < 1`, `55/4 < Im ≤ 14`;
* `zeta_right_strip_ne_zero_fourteen_height_far`, `3/5 ≤ Re < 1`, `14 < Im ≤ 14.13`;
* `zeta_right_strip_ne_zero_fourteen_height_near`, `1/2 < Re < 3/5`, `14 < Im ≤ 14.13`.

No new leaf. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaFirstZeroFour
open Complex
open scoped ComplexConjugate
open LeanLab.HelfgottMajor.S16ZetaFirstZeroWire

/-- The critical line is free of zeros of zeta for `0 < t ≤ 14`. PROVED, no open input: the strip
range up to `15/2`, the six line ranges of the files `ZetaLine*1129.lean`, and the range
`(55/4, 14]` of `S16ZetaLine55Fourteen.lean`. Gram 1903 through book Part I page 86. -/
theorem zeta_line_ne_zero_zero_fourteen {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  by_cases h0 : t ≤ 15 / 2
  · have hre : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
    have him : (1 / 2 + (t : ℂ) * I).im = t := by simp
    exact SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half _ (by rw [hre]; norm_num)
      (by rw [hre]; norm_num) (by rw [him]; exact ht0) (by rw [him]; exact h0)
  by_cases h1 : t ≤ 33 / 4
  · exact ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_seven_half_33_4
      (not_le.mp h0) h1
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
  · exact S16ZetaLine55Fourteen.riemannZeta_critical_line_ne_zero_55_4_fourteen_proved
      (not_le.mp h6) ht

/-- No zero of zeta with `1/2 ≤ Re < 1` and `0 < Im ≤ 55/4`. PROVED, no open input: the strip
range up to `15/2` and the five boxes of the files `S16ZetaStrip*.lean`, which include the
line. Book Part I page 86 with [Edw74, section 6.1]. -/
theorem zeta_ne_zero_right_half_55_4 {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 0 < ρ.im) (ht : ρ.im ≤ 55 / 4) : riemannZeta ρ ≠ 0 := by
  by_cases h : ρ.im ≤ 15 / 2
  · exact SplitZetaEM6.riemannZeta_ne_zero_strip_zero_seven_half ρ (by linarith) h1 ht0 h
  by_cases h2 : ρ.im ≤ 10
  · exact S16ZetaStripSevenHalfTen.riemannZeta_ne_zero_right_half_seven_half_ten h0 h1
      (not_le.mp h) h2
  by_cases h3 : ρ.im ≤ 12
  · exact S16ZetaStripTenTwelve.riemannZeta_ne_zero_right_half_ten_twelve h0 h1 (not_le.mp h2) h3
  by_cases h4 : ρ.im ≤ 13
  · exact S16ZetaStripTwelveThirteen.riemannZeta_ne_zero_right_half_twelve_thirteen h0 h1
      (not_le.mp h3) h4
  by_cases h5 : ρ.im ≤ 27 / 2
  · exact S16ZetaStripThirteen27Half.riemannZeta_ne_zero_right_half_thirteen_27_2 h0 h1
      (not_le.mp h4) h5
  · exact S16ZetaStrip27Half.riemannZeta_ne_zero_right_half_27_2_55_4 h0 h1 (not_le.mp h5) ht

/-- No zero of zeta with `1/2 ≤ Re < 1` and `0 < Im ≤ 14.13`. CONDITIONAL ON the four leaves
named in the file header. -/
theorem zeta_ne_zero_right_half_height {ρ : ℂ} (h0 : 1 / 2 ≤ ρ.re) (h1 : ρ.re < 1)
    (ht0 : 0 < ρ.im) (ht : ρ.im ≤ 14.13) : riemannZeta ρ ≠ 0 := by
  by_cases h : ρ.im ≤ 55 / 4
  · exact zeta_ne_zero_right_half_55_4 h0 h1 ht0 h
  have hlow := not_le.mp h
  rcases h0.lt_or_eq with hlt | heq
  · by_cases h7 : ρ.im ≤ 14
    · exact zeta_right_strip_ne_zero_55_4_fourteen hlt h1 hlow h7
    by_cases h8 : 3 / 5 ≤ ρ.re
    · exact zeta_right_strip_ne_zero_fourteen_height_far h8 h1 (not_le.mp h7) ht
    · exact zeta_right_strip_ne_zero_fourteen_height_near hlt (not_le.mp h8) (not_le.mp h7) ht
  · have hρ : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
      apply Complex.ext <;> simp [← heq]
    rw [hρ]
    by_cases h7 : ρ.im ≤ 14
    · exact zeta_line_ne_zero_zero_fourteen ht0 h7
    · exact zeta_line_ne_zero_fourteen_height (not_le.mp h7) ht

/-- `ZetaFirstZero1123.zeta_first_zero_quadrant`, exactly its statement. CONDITIONAL ON the
four leaves. -/
theorem zeta_first_zero_quadrant_final {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 1 / 2 ≤ ρ.re)
    (h1 : ρ.re < 1) (him : 0 ≤ ρ.im) : (14.13 : ℝ) < ρ.im := by
  rcases him.lt_or_eq with hlt | heq
  · by_contra h
    exact zeta_ne_zero_right_half_height h0 h1 hlt (not_lt.mp h) hz
  · exfalso
    have hρ : ρ = (ρ.re : ℂ) := by
      apply Complex.ext <;> simp [← heq]
    exact ZetaRealSegment1123.zeta_ne_zero_of_real (by linarith) h1 (hρ ▸ hz)

example : type_of% @zeta_first_zero_quadrant_final =
    type_of% @ZetaFirstZero1123.zeta_first_zero_quadrant := rfl

/-- `BookZeroSplit1122.zeta_first_zero`, exactly its statement, book Part I section 3.7.3.3
page 86: every zero of zeta with `0 < Re < 1` has `14.13 < |Im|`. CONDITIONAL ON the four
leaves named in the file header. -/
theorem zeta_first_zero_final {ρ : ℂ} (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : (14.13 : ℝ) < |ρ.im| := by
  have right : ∀ {σ : ℂ}, riemannZeta σ = 0 → 1 / 2 ≤ σ.re → σ.re < 1 →
      (14.13 : ℝ) < |σ.im| := by
    intro σ hz h0 h1
    rcases le_or_gt 0 σ.im with h | h
    · rw [abs_of_nonneg h]
      exact zeta_first_zero_quadrant_final hz h0 h1 h
    · have hc := zeta_first_zero_quadrant_final (ZetaFirstZero1123.zeta_zero_conj hz)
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

example : type_of% @zeta_first_zero_final =
    type_of% @BookZeroSplit1122.zeta_first_zero := rfl

end LeanLab.HelfgottMajor.S16ZetaFirstZeroFour

#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroFour.zeta_line_ne_zero_zero_fourteen
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroFour.zeta_ne_zero_right_half_55_4
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroFour.zeta_ne_zero_right_half_height
#print axioms LeanLab.HelfgottMajor.S16ZetaFirstZeroFour.zeta_first_zero_final
