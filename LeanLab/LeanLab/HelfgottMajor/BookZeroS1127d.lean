import LeanLab.HelfgottMajor.BookZeroS1127c
import LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6
import Mathlib

/-!
# Split of `BookZeroS1127c.digamma_line`, Stirling for digamma on the line re = 1/4, burst-20261127, S1

Source: Helfgott, book draft Part I, page 73, Stirling 3.41, used in its differentiated form; the
Stirling series for digamma, DLMF 5.11.2: psi of z = log z - 1/2z - 1/12z^2 + 1/120z^4 - 1/252z^6
+ O of z to the minus 8.

One former LEAF, `digamma_stirling6`, PROVED burst-20261129 S1 from
`SPLIT_S1_digamma_stirling6.digamma_stirling6_of`, the series with an explicit remainder 0.005/s^8 at z = 1/4 + is,
s at least 7. Class HARD: the DLMF 5.11.ii remainder bounds carry a factor that grows as z nears
the imaginary axis, so the bound must come from the Binet formula `Prep1122BinetSplit.binet_formula`
with care near u = s. mpmath: the remainder times abs z to the 8 is 0.004330 at s = 7, 0.004244 at
s = 10 and 0.004170 at s = 50, against the limit 1/240.

`digamma_line_of`, the twin of `BookZeroS1127c.digamma_line`, is PROVED from it: the real parts of
the powers of 1/z are explicit, the remainder is a rational function of s, bounded in `rat_bound`,
and log of 1 + 1/16s^2 is bounded by its Taylor polynomial.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127d
open Complex Filter Topology

/-- PROVED, formerly a LEAF, burst-20261129 S1, by `SPLIT_S1_digamma_stirling6.digamma_stirling6_of`:
Stirling series for digamma, DLMF 5.11.2 to the term 1/252 z^6, the differentiated
Stirling 3.41 of book Part I page 73, at z = 1/4 + is with s at least 7: the remainder has norm at
most 0.005 over s to the 8. Class HARD, see the module doc; numerically about 0.0043 over abs z
to the 8, and abs z is at least s. -/
theorem digamma_stirling6 {s : ℝ} (hs : 7 ≤ s) :
    ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
      1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
      1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) - logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤
      0.005 / s ^ 8 := by
  exact LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6.digamma_stirling6_of hs

/-- The rational remainder: the Stirling terms in closed form at z = 1/4 + is, minus the target
log s - 1/96 s^2, are -n of s^2 over 322560 s^4 (16 s^2 + 1)^6, at most 0.0006/s^4 for s at least 7. -/
lemma rat_bound {s : ℝ} (hs : 7 ≤ s) :
    |1 / (16 * s ^ 2) / 2 - (1 / (16 * s ^ 2)) ^ 2 / 4 - (1 / (4 * (s ^ 2 + 1 / 16))) / 2 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) / 12 +
      (((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) ^ 2 -
        4 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 2) / 120 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 6 -
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 4 * (-s / (s ^ 2 + 1 / 16)) ^ 2 +
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 4 -
        (-s / (s ^ 2 + 1 / 16)) ^ 6) / 252 + 1 / (96 * s ^ 2)| ≤ 0.0006 / s ^ 4 := by
  have hs0 : 0 < s := by linarith
  set v := s ^ 2 with hv
  have hv49 : 49 ≤ v := by rw [hv]; nlinarith
  have hv0 : 0 < v := by linarith
  set n := 2466250752 * v ^ 6 + 1470103552 * v ^ 5 + 22974627840 * v ^ 4 - 1167802368 * v ^ 3 +
    5549312 * v ^ 2 + 16800 * v + 315 with hn
  have hD : 0 < 322560 * v ^ 2 * (16 * v + 1) ^ 6 := by positivity
  have e : 1 / (16 * s ^ 2) / 2 - (1 / (16 * s ^ 2)) ^ 2 / 4 - (1 / (4 * (s ^ 2 + 1 / 16))) / 2 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) / 12 +
      (((1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 - (-s / (s ^ 2 + 1 / 16)) ^ 2) ^ 2 -
        4 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 2) / 120 -
      ((1 / (4 * (s ^ 2 + 1 / 16))) ^ 6 -
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 4 * (-s / (s ^ 2 + 1 / 16)) ^ 2 +
        15 * (1 / (4 * (s ^ 2 + 1 / 16))) ^ 2 * (-s / (s ^ 2 + 1 / 16)) ^ 4 -
        (-s / (s ^ 2 + 1 / 16)) ^ 6) / 252 + 1 / (96 * s ^ 2) =
      -n / (322560 * v ^ 2 * (16 * v + 1) ^ 6) := by
    have h1 : (-s / (s ^ 2 + 1 / 16)) ^ 2 = v / (v + 1 / 16) ^ 2 := by
      rw [div_pow, neg_sq]
    have h4 : (-s / (s ^ 2 + 1 / 16)) ^ 4 = v ^ 2 / (v + 1 / 16) ^ 4 := by
      rw [div_pow, show (-s) ^ 4 = (s ^ 2) ^ 2 by ring]
    have h6 : (-s / (s ^ 2 + 1 / 16)) ^ 6 = v ^ 3 / (v + 1 / 16) ^ 6 := by
      rw [div_pow, show (-s) ^ 6 = (s ^ 2) ^ 3 by ring]
    rw [h1, h4, h6, ← hv]
    rw [hn]
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos hD]
  have hnpos : 0 ≤ n := by
    rw [hn]; nlinarith [pow_pos hv0 3, pow_pos hv0 4, pow_pos hv0 5, pow_pos hv0 6,
      mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 3).le]
  rw [abs_of_nonneg hnpos, div_le_div_iff₀ hD (by positivity)]
  have hp : (16 * v) ^ 6 ≤ (16 * v + 1) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
  have a5 : 49 * v ^ 5 ≤ v ^ 6 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 5).le; nlinarith
  have a4 : 49 * v ^ 4 ≤ v ^ 5 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 4).le; nlinarith
  have a3 : 49 * v ^ 3 ≤ v ^ 4 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 3).le; nlinarith
  have a2 : 49 * v ^ 2 ≤ v ^ 3 := by
    have := mul_le_mul_of_nonneg_right hv49 (pow_pos hv0 2).le; nlinarith
  have a1 : 49 * v ≤ v ^ 2 := by nlinarith
  have hs4 : s ^ 4 = v ^ 2 := by rw [hv]; ring
  rw [hs4]
  have hq : n * v ^ 2 ≤ 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) := by
    have : n ≤ 0.0006 * 322560 * 16 ^ 6 * v ^ 6 := by
      rw [hn]; nlinarith [pow_pos hv0 3, pow_pos hv0 2]
    have hv2 : 0 ≤ v ^ 2 := by positivity
    calc n * v ^ 2 ≤ (0.0006 * 322560 * 16 ^ 6 * v ^ 6) * v ^ 2 :=
          mul_le_mul_of_nonneg_right this hv2
      _ = 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) := by ring
  have : 0.0006 * (322560 * v ^ 2 * (16 * v) ^ 6) ≤ 0.0006 * (322560 * v ^ 2 * (16 * v + 1) ^ 6) := by
    have : 0 ≤ 322560 * v ^ 2 := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Twin of `BookZeroS1127c.digamma_line`, PROVED from `digamma_stirling6`. -/
theorem digamma_line_of {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  have hL0 := digamma_stirling6 (s := t / 2) (by linarith)
  have hR0 := rat_bound (s := t / 2) (by linarith)
  have ht2 : t = 2 * (t / 2) := by ring
  rw [show 1 / (24 * t ^ 2) = 1 / (96 * (t / 2) ^ 2) by rw [ht2]; ring,
    show 0.01 / t ^ 4 = 0.000625 / (t / 2) ^ 4 by rw [ht2]; ring]
  set s := t / 2 with hsdef
  have hs : 7 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hz
  set N := s ^ 2 + 1 / 16 with hN
  have hN0 : 0 < N := by positivity
  set a := 1 / (4 * N) with ha
  set b := -s / N with hb
  have hz0 : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this
  have hinv : z⁻¹ = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.normSq_apply, hz, ha, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
    · simp only [Complex.inv_im, Complex.normSq_apply, hz, hb, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
  set w : ℂ := (a : ℂ) + (b : ℂ) * I with hw
  have hw1 : w.re = a := by simp [hw]
  have hw2 : (w ^ 2).re = a ^ 2 - b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw4 : (w ^ 4).re = (a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw6 : (w ^ 6).re = a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have e1 : 1 / (2 * z) = w / 2 := by rw [← hinv]; field_simp
  have e2 : 1 / (12 * z ^ 2) = w ^ 2 / 12 := by rw [← hinv]; field_simp
  have e4 : 1 / (120 * z ^ 4) = w ^ 4 / 120 := by rw [← hinv]; field_simp
  have e6 : 1 / (252 * z ^ 6) = w ^ 6 / 252 := by rw [← hinv]; field_simp
  rw [e1, e2, e4, e6] at hL0
  have hre := (Complex.abs_re_le_norm _).trans hL0
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, hw1, hw2, hw4, hw6] at hre
  -- the logarithm
  set x := 1 / (16 * s ^ 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 784 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog : (Complex.log z).re = Real.log s + Real.log (1 + x) / 2 := by
    rw [Complex.log_re]
    have hn : ‖z‖ ^ 2 = N := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz, hN]; simp; ring
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h2 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by rw [Real.log_pow]; push_cast; ring
    have hNs : N = s ^ 2 * (1 + x) := by rw [hN, hx]; field_simp
    rw [hn, hNs, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  rw [hlog] at hre
  have hlb : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ x ^ 3 / (1 - x) := by
    have := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos hx0]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    rw [abs_neg, abs_of_pos hx0, sub_neg_eq_add] at this
    have e : (0 : ℝ) + (-x) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
        Real.log (1 + x) = Real.log (1 + x) - x + x ^ 2 / 2 := by push_cast; ring
    rw [e] at this
    exact this
  have hx3 : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx0 3]
  have hs4 : 0 < s ^ 4 := by positivity
  have hxs : x ^ 3 ≤ 1 / 200000 / s ^ 4 := by
    rw [hx, div_pow, one_pow, div_le_div_iff₀ (by positivity) hs4]
    have : (16 * s ^ 2) ^ 3 = 4096 * s ^ 6 := by ring
    have h49 : 49 ≤ s ^ 2 := by nlinarith
    have h6 : s ^ 6 = s ^ 4 * s ^ 2 := by ring
    rw [this, h6]; nlinarith [mul_le_mul_of_nonneg_left h49 hs4.le]
  have hs8 : 0.005 / s ^ 8 ≤ 1 / 400000 / s ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) hs4]
    have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
    rw [this]
    have h74 : (7 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs 4
    have := mul_le_mul_of_nonneg_left h74 hs4.le
    norm_num at this ⊢
    linarith
  set P := Real.log s + Real.log (1 + x) / 2 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 -
      (logDeriv Complex.Gamma z).re with hP
  set M := Real.log (1 + x) - x + x ^ 2 / 2 with hM
  set RR := x / 2 - x ^ 2 / 4 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 + 1 / (96 * s ^ 2) with hRR
  have key : (logDeriv Complex.Gamma z).re - Real.log s + 1 / (96 * s ^ 2) = M / 2 + RR - P := by
    rw [hP, hM, hRR]; ring
  rw [key]
  set u := 1 / s ^ 4 with hu
  have c1 : 0.0006 / s ^ 4 = 0.0006 * u := by rw [hu]; ring
  have c2 : 1 / 200000 / s ^ 4 = 1 / 200000 * u := by rw [hu]; ring
  have c3 : 1 / 400000 / s ^ 4 = 1 / 400000 * u := by rw [hu]; ring
  have c4 : 0.000625 / s ^ 4 = 0.000625 * u := by rw [hu]; ring
  rw [c1] at hR0
  rw [c2] at hxs
  rw [c3] at hs8
  rw [c4]
  rw [abs_le] at hre hlb hR0 ⊢
  constructor <;> linarith [hre.1, hre.2, hlb.1, hlb.2, hR0.1, hR0.2]

end LeanLab.HelfgottMajor.BookZeroS1127d
