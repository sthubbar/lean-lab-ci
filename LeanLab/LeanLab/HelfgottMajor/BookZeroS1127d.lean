import LeanLab.HelfgottMajor.BinetMoments715
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import Mathlib

/-!
# Split of `BookZeroS1127c.digamma_line`, Stirling for digamma on the line re = 1/4, burst-20261127, S1

Source: Helfgott, book draft Part I, page 73, Stirling 3.41, used in its differentiated form; the
Stirling series for digamma, DLMF 5.11.2: psi of z = log z - 1/2z - 1/12z^2 + 1/120z^4 - 1/252z^6
+ O of z to the minus 8.

One LEAF, `digamma_stirling6`, the series with an explicit remainder 0.005/s^8 at z = 1/4 + is,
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

section
open Real Set MeasureTheory LeanLab.HelfgottMajor.BinetMoments715

/-- LEAF: Stirling series for digamma, DLMF 5.11.2 to the term 1/252 z^6, the differentiated
Stirling 3.41 of book Part I page 73, at z = 1/4 + is with s at least 7: the remainder has norm at
most 0.005 over s to the 8. Class HARD, see the module doc; numerically about 0.0043 over abs z
to the 8, and abs z is at least s. -/
theorem digamma_stirling6 {s : ℝ} (hs : 7 ≤ s) :
    ‖Complex.log (1 / 4 + (s : ℂ) * I) - 1 / (2 * (1 / 4 + (s : ℂ) * I)) -
      1 / (12 * (1 / 4 + (s : ℂ) * I) ^ 2) + 1 / (120 * (1 / 4 + (s : ℂ) * I) ^ 4) -
      1 / (252 * (1 / 4 + (s : ℂ) * I) ^ 6) - logDeriv Complex.Gamma (1 / 4 + (s : ℂ) * I)‖ ≤
      0.005 / s ^ 8 := by
  let z : ℂ := 1 / 4 + (s : ℂ)*I
  let D := fun x : ℝ => (x : ℂ)^2 + z^2
  let P := fun (j : ℕ) (x : ℝ) => x^(2*j+1) / (Real.exp (2 * Real.pi * x)-1)
  let M := fun j : ℕ => ∫ x in Ioi (0:ℝ), P j x
  let J := fun j : ℕ => ∫ x in Ioi (0:ℝ), (P j x : ℂ) / D x
  have hs0 : 0 < s := by linarith
  have hzre : z.re = 1/4 := by simp [z]
  have hzim : z.im = s := by simp [z]
  have hnz : s ≤ ‖z‖ := by simpa [hzim, abs_of_pos hs0] using abs_im_le_norm z
  have hz : z ≠ 0 := norm_pos_iff.mp (hs0.trans_le hnz)
  have hD (x : ℝ) : s/2 ≤ ‖D x‖ := by
    have him : (D x).im = s/2 := by
      simp [D, pow_two, Complex.mul_im, hzre, hzim]
      ring
    rw [← him]
    exact (le_abs_self _).trans (abs_im_le_norm _)
  have hd (x : ℝ) : D x ≠ 0 := norm_pos_iff.mp ((half_pos hs0).trans_le (hD x))
  have hP (j : ℕ) : IntegrableOn (P j) (Ioi 0) := (planck_moment (2*j+1) (by omega)).1
  have hpoint (j : ℕ) (x : ℝ) (hx : 0 < x) :
      ‖(P j x : ℂ) / D x‖ ≤ (2/s) * P j x := by
    have hpos : 0 ≤ P j x := by
      apply div_nonneg (by positivity)
      exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).le
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc P j x / ‖D x‖ ≤ P j x / (s/2) := by gcongr; exact hD x
         _ = _ := by ring
  have hJ (j : ℕ) : IntegrableOn (fun x : ℝ => (P j x : ℂ) / D x) (Ioi 0) := by
    refine ((hP j).const_mul (2/s)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      dsimp [P,D]; fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact hpoint j x hx
  have hR (j : ℕ) : ‖J j‖ ≤ (2/s) * M j := by
    rw [show (2/s) * M j = ∫ x in Ioi (0:ℝ), (2/s) * P j x by rw [integral_const_mul]]
    apply norm_integral_le_of_norm_le ((hP j).const_mul (2/s))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact hpoint j x hx
  have hrec (j : ℕ) : J j * z^2 = (M j : ℂ) - J (j+1) := by
    dsimp only [J, M]
    rw [← integral_mul_const, ← integral_complex_ofReal (f := P j), ← integral_sub (μ := volume.restrict (Ioi (0:ℝ))) (f := fun x : ℝ => (P j x : ℂ)) (hP j).ofReal (hJ (j+1))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (P j x : ℂ) / D x * z^2 = (P j x : ℂ) - (P (j+1) x : ℂ) / D x
    have hpoly : P (j+1) x = P j x * x^2 := by
      dsimp [P]
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add]
      ring
    rw [hpoly]
    push_cast
    field_simp [hd]
    dsimp [D]
    ring
  have hval (j : ℕ) : 2 * M j = (-1:ℝ)^j * (bernoulli (2*j+2) : ℝ) / (2*j+2) :=
    planck_odd_moment j
  have hMv (j : Fin 6) : 2 * M j = ![(1/12:ℝ), 1/120, 1/252, 1/240, 1/132, 691/32760] j := by
    have h2 : bernoulli 2 = (1/6:ℚ) := by decide +kernel
    have h4 : bernoulli 4 = (-1/30:ℚ) := by decide +kernel
    have h6 : bernoulli 6 = (1/42:ℚ) := by decide +kernel
    have h8 : bernoulli 8 = (-1/30:ℚ) := by decide +kernel
    have h10 : bernoulli 10 = (5/66:ℚ) := by decide +kernel
    have h12 : bernoulli 12 = (-691/2730:ℚ) := by decide +kernel
    rw [hval]
    fin_cases j <;> norm_num [h2,h4,h6,h8,h10,h12]
  have hpsi : logDeriv Complex.Gamma z = Complex.log z - 1/(2*z) - 2*J 0 := by
    rw [show logDeriv Complex.Gamma z = Complex.digamma z by rfl,
      LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula z (by linarith)]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp [P,D]
    push_cast
    simp only [div_div, mul_comm, pow_one]
  change ‖Complex.log z - 1/(2*z) - 1/(12*z^2) + 1/(120*z^4) -
    1/(252*z^6) - logDeriv Complex.Gamma z‖ ≤ _
  rw [hpsi]
  have hcomplex (j : Fin 5) : (M j : ℂ) =
      ![(1/24:ℂ), 1/240, 1/504, 1/480, 1/264] j := by
    have h := congrArg Complex.ofReal (hMv j.castSucc)
    fin_cases j <;> norm_num at h ⊢ <;> linear_combination h / 2
  have hid : Complex.log z - 1/(2*z) - 1/(12*z^2) + 1/(120*z^4) - 1/(252*z^6) -
      (Complex.log z - 1/(2*z) - 2*J 0) =
      -(1/(240*z^8)) + 1/(132*z^10) - 2*J 5/z^10 := by
    have hstep (j : ℕ) : J j = ((M j : ℂ) - J (j+1)) / z^2 :=
      (eq_div_iff (pow_ne_zero _ hz)).mpr (hrec j)
    rw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4]
    simp only [show (M 0 : ℂ) = 1/24 from hcomplex 0, show (M 1 : ℂ) = 1/240 from hcomplex 1, show (M 2 : ℂ) = 1/504 from hcomplex 2, show (M 3 : ℂ) = 1/480 from hcomplex 3, show (M 4 : ℂ) = 1/264 from hcomplex 4]
    field_simp
    ring
  rw [hid]
  have hj5 : ‖J 5‖ ≤ (2/s) * (691/65520) := by
    have h := hMv 5
    norm_num at h
    simpa only [show M 5 = 691/65520 by linarith] using hR 5
  have herr : ‖-(1/(240*z^8)) + 1/(132*z^10) - 2*J 5/z^10‖ ≤
      1/(240*s^8) + 1/(132*s^10) + 2*((2/s)*(691/65520))/s^10 := by
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (norm_add_le _ _).trans
      simp only [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
    · simp only [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
      gcongr
  apply herr.trans
  field_simp
  nlinarith [show 0 ≤ s^2*(s-7) by positivity, show 0 ≤ (s-7)*(s+7) by positivity]

end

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
