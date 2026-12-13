import LeanLab.HelfgottMajor.Gaussian123Base

/-!
S11 tail unit, split of `SplitGaussian123.tail_mass_of_corollary` in Gaussian123Base.lean.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35, with Theorem 3.1, pages 9 and 10, display 3.3, and Lemma 4.3, page 38.

The printed proof pairs a zero rho with 1 - rho in display 4.33. For complex chi that is a zero
of L of s and chi bar, so the pairing is not available, see the QUESTION in Gaussian123Base.
This split replaces the pairing by the one sided smallness of display 3.3: if sgn delta equals
sgn tau, or delta = 0, then the norm of F_delta at sigma + i tau with sigma in [0, 1] and
abs tau at least 2 is at most e^(pi/2) abs tau^(sigma/2) / 2 times
1 + 2 pi^(3/2) abs delta / sqrt abs tau, times e^(- pi abs tau / 4).
So the zeros on that SMALL side carry a negligible mass, and only the zeros of the other half
plane, the LARGE side, carry the main term of display 4.35.

Split:
* LEAF `display_3_3`: Theorem 3.1, display 3.3, at sigma in [0, 1], verbatim.
* LEAF `lemma_4_3_small_env`: Lemma 4.3 for the decreasing majorant `smallEnv` of display 3.3,
  over both half planes, against the one sided book count of ZeroCount1623, boundary term kept.
* PROVED `small_side_mass_le` from these two LEAFs.
* LEAF `large_side_mass_le`: the one sided main step of displays 4.33 to 4.35 for the large side,
  with the small side allowance subtracted from the budget.
* PROVED `tail_mass_of_corollary_S11`, the sealed statement verbatim, from the two leaves and the
  proved summability `SplitGaussian123.tail_mass_summable_of_corollary`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailSplit
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- The index type of the sealed sum: zeros in the open strip above height T, both signs,
P0014 page 41, the left side of display 4.33. -/
abbrev TailIdx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}

/-- The majorant of display 3.3, P0014 page 10, Theorem 3.1, at sigma in [0, 1], with
abs tau^(sigma/2) bounded by abs tau^(1/2) for abs tau at least 1:
e^(pi/2) sqrt t / 2 times (1 + 2 pi^(3/2) abs delta / sqrt t) times e^(- pi t / 4). -/
noncomputable def smallEnv (δ t : ℝ) : ℝ :=
  exp (π / 2) * sqrt t / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t) * exp (-(π / 4) * t)

/-- The small side allowance: display 3.3 summed by Lemma 4.3, page 38, with the boundary term
2 f(T) E(T) kept, E the book error ZeroCount1623.bookError of the one sided count, and a
factor 2 for the two half planes, both small when delta = 0. -/
noncomputable def smallBound (q : ℕ) (δ T : ℝ) : ℝ :=
  2 * ((∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) +
    2 * smallEnv δ T * ZeroCount1623.bookError q T)

/-- The large side of the tail, P0014 Theorem 3.1: zeros whose ordinate has sign opposite to
delta, the case sgn(delta) not equal to sgn(tau) of display 3.1. Empty when delta = 0. -/
def largeSide {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Set (TailIdx χ T) :=
  {ρ | δ ≠ 0 ∧ δ * ρ.val.im < 0}

/-- Angle choice of display 3.66 at every height at least two. P0014 page 26 chooses alpha
equal to half the arcsine of two over the height; this is `Decomp511b.rotation_angle_choice`
with the height floor lowered from 100 to 2. -/
private theorem angle_choice_low (t : ℝ) (ht : 2 ≤ t) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < π / 4 ∧ cos (2 * θ) = 2 / t ∧ (π / 4 - θ) * t ≤ π / 2 := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have htpos : 0 < t := by linarith
    have hx : 0 < 2 / t := div_pos (by norm_num) htpos
    have hx1 : 2 / t < 1 := (div_lt_one htpos).mpr (by linarith)
    have ha0 : 0 < arcsin (2 / t) := arcsin_pos.mpr hx
    have ha1 : arcsin (2 / t) < π / 2 := arcsin_lt_pi_div_two.mpr hx1
    refine ⟨π / 4 - arcsin (2 / t) / 2, by linarith, by linarith, ?_, ?_⟩
    · rw [show 2 * (π / 4 - arcsin (2 / t) / 2) = π / 2 - arcsin (2 / t) by ring,
        cos_pi_div_two_sub, sin_arcsin (by linarith : -1 ≤ 2 / t) hx1.le]
    · have hJ := mul_le_sin ha0.le ha1.le
      rw [sin_arcsin (by linarith : -1 ≤ 2 / t) hx1.le] at hJ
      have hA : arcsin (2 / t) * t ≤ π := by
        calc arcsin (2 / t) * t
            = (π / 2) * ((2 / π * arcsin (2 / t)) * t) := by field_simp
          _ ≤ (π / 2) * 2 :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ htpos).mp hJ) (by positivity)
          _ = π := by ring
      nlinarith only [hA]
  · subst ht'
    exact ⟨0, le_refl 0, by positivity, by simp, by linarith⟩

/-- The exact contour identity of display 3.66 at height at least two with nonnegative shift.
`Decomp511b.positive_ray_rotation` with the shift allowed to vanish and the height floor
lowered from 100 to the positivity of the height. -/
private theorem ray_identity_low (δ θ : ℝ) (s : ℂ) (hδ : 0 ≤ δ) (hσ : 0 < s.re)
    (him : 0 < s.im) (hθ0 : 0 ≤ θ) (hθ1 : θ < π / 4) :
    gaussianMellin δ s = Complex.exp ((θ : ℂ) * Complex.I * s) *
      (∫ x : ℝ in Set.Ioi 0, Decomp511b.rotatedKernel δ θ s x) := by
  have hcos : 0 < cos (2 * θ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hphase : 0 ≤ δ * sin θ :=
    mul_nonneg hδ (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]))
  have hp (x : ℝ) : Ray640.logKernel δ s (x + (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I * s) *
        (exp x • Decomp511b.rotatedKernel δ θ s (exp x)) := by
    simpa only [Decomp511b.rotatedKernel, Complex.real_smul, smul_eq_mul, mul_assoc] using
      Ray640.logarithmic_ray_pullback δ θ x s
  have hreal : MeasureTheory.Integrable (fun x : ℝ => Ray640.logKernel δ s x) := by
    simp_rw [Ray640.logarithmic_real_pullback]
    exact (MeasureTheory.integrable_comp_exp _).mpr
      (Decomp511b.twisted_mellin_integrable δ s hσ)
  have hrotated : MeasureTheory.Integrable
      (fun x : ℝ => Ray640.logKernel δ s (x + (θ : ℂ) * Complex.I)) := by
    simp_rw [hp]
    exact ((MeasureTheory.integrable_comp_exp _).mpr
      (Decomp511b.rotated_ray_majorant δ θ s hσ hcos hphase).1).const_mul _
  have h := Ray640.logarithmic_rotation δ θ s hσ hδ him.le hθ0 hθ1 hreal hrotated
  simp_rw [Ray640.logarithmic_real_pullback, hp] at h
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_comp_exp] at h
  rw [MeasureTheory.integral_comp_exp (fun t : ℝ => (t : ℂ) ^ (s - 1) •
    ((exp (-t ^ 2 / 2) : ℂ) * e (δ * t)))] at h
  simpa only [gaussianMellin, mellin] using h

/-- Display 3.66 with the Gamma factor kept, at every height at least two and nonnegative
shift. This is `Decomp511b.positive_raised_of_rotation` with the height floor lowered. -/
private theorem raised_of_nonneg (δ : ℝ) (hδ : 0 ≤ δ) (s : ℂ) (hσ : 0 < s.re)
    (ht : 2 ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤ exp (π / 2) / 2 * s.im ^ (s.re / 2) * Gamma (s.re / 2) *
      exp (-(π / 4) * s.im) := by
  have htpos : 0 < s.im := by linarith
  obtain ⟨θ, hθ0, hθ1, hc, hcost⟩ := angle_choice_low s.im ht
  have hcos : 0 < cos (2 * θ) := by rw [hc]; positivity
  have hphase : 0 ≤ δ * sin θ :=
    mul_nonneg hδ (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]))
  have hr := Decomp511b.rotated_ray_majorant δ θ s hσ hcos hphase
  have hi : 1 / (cos (2 * θ) / 2) = s.im := by rw [hc]; field_simp
  have he : exp (-θ * s.im) ≤ exp (π / 2) * exp (-(π / 4) * s.im) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [hcost]
  rw [ray_identity_low δ θ s hδ hσ htpos hθ0 hθ1]
  rw [norm_mul, Decomp511b.rotated_prefactor_norm]
  calc
    _ ≤ exp (-θ * s.im) *
        ((1 / 2 : ℝ) * (1 / (cos (2 * θ) / 2)) ^ (s.re / 2) * Gamma (s.re / 2)) :=
      mul_le_mul_of_nonneg_left hr.2 (exp_nonneg _)
    _ = exp (-θ * s.im) * ((1 / 2 : ℝ) * s.im ^ (s.re / 2) * Gamma (s.re / 2)) := by rw [hi]
    _ ≤ (exp (π / 2) * exp (-(π / 4) * s.im)) *
        ((1 / 2 : ℝ) * s.im ^ (s.re / 2) * Gamma (s.re / 2)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

/-- Display 3.66 with the Gamma factor kept, at every height of absolute value at least two,
on the side where the twist has the same sign as the height. This is
`Decomp511b.same_raised_contour` with the height floor lowered from 100 to 2 and the zero
shift case added, by conjugation in the lower half plane. -/
private theorem raised_same_sign (δ : ℝ) (s : ℂ) (hσ : 0 < s.re) (ht : 2 ≤ |s.im|)
    (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤ exp (π / 2) / 2 * |s.im| ^ (s.re / 2) * Gamma (s.re / 2) *
      exp (-(π / 4) * |s.im|) := by
  by_cases htpos : 0 < s.im
  · have him : 2 ≤ s.im := by rw [← abs_of_pos htpos]; exact ht
    have hd : 0 ≤ δ := by
      rcases hsgn with h | h
      · exact le_of_eq h.symm
      · by_contra hcon
        have hneg' : δ ≤ 0 := (not_le.mp hcon).le
        have := mul_nonpos_of_nonpos_of_nonneg hneg' htpos.le
        linarith
    simpa only [abs_of_pos htpos] using raised_of_nonneg δ hd s hσ him
  · have hneg : s.im < 0 := by
      rcases lt_or_eq_of_le (le_of_not_gt htpos) with h | h
      · exact h
      · exfalso
        rw [h, abs_zero] at ht
        linarith
    have him : 2 ≤ -s.im := by rw [← abs_of_neg hneg]; exact ht
    have hd : 0 ≤ -δ := by
      rcases hsgn with h | h
      · rw [h]; norm_num
      · by_contra hcon
        have hpos : 0 ≤ δ := by linarith [not_le.mp hcon]
        have := mul_nonpos_of_nonneg_of_nonpos hpos hneg.le
        linarith
    have hconj : ‖gaussianMellin δ s‖ = ‖gaussianMellin (-δ) (starRingEnd ℂ s)‖ := by
      simpa using congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
    have hre : 0 < (starRingEnd ℂ s).re := by simpa using hσ
    have himc : 2 ≤ (starRingEnd ℂ s).im := by simpa using him
    have hb := raised_of_nonneg (-δ) hd (starRingEnd ℂ s) hre himc
    rw [hconj]
    simpa [abs_of_neg hneg] using hb

/-- LEAF: P0014 Theorem 3.1, display 3.3, page 10, for sigma in [0, 1]. HARD.
If sgn(delta) = sgn(tau), or delta = 0, and abs tau >= 2, then
abs F_delta(s) <= C' e^(- pi abs tau / 4) with
C' <= e^(pi/2) abs tau^(sigma/2) / 2 times (1 + 2 pi^(3/2) abs delta / sqrt abs tau).
Here sgn delta = sgn tau with delta nonzero is written 0 < delta tau. At real part 0 the Lean
Mellin integral is not integrable and takes the value 0, which only weakens the claim.
Proof in the paper: section 3, the saddle point analysis, case sgn delta = sgn tau, where
there is no saddle on the positive axis and the contour is rotated. -/
theorem display_3_3 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hτ : 2 ≤ |s.im|)
    (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
  by_cases hσ : 0 < s.re
  · have ht0 : 0 < |s.im| := by linarith
    have him2 : (s + 2).im = s.im := by simp
    have hre2 : (s + 2).re = s.re + 2 := by simp
    have him1 : (s + 1).im = s.im := by simp
    have hre1 : (s + 1).re = s.re + 1 := by simp
    have hσ2 : 0 < (s + 2).re := by rw [hre2]; linarith
    have hσ1' : 0 < (s + 1).re := by rw [hre1]; linarith
    have ht2 : 2 ≤ |(s + 2).im| := by rw [him2]; exact hτ
    have ht1 : 2 ≤ |(s + 1).im| := by rw [him1]; exact hτ
    have hs2 : δ = 0 ∨ 0 < δ * (s + 2).im := by rw [him2]; exact hsgn
    have hs1 : δ = 0 ∨ 0 < δ * (s + 1).im := by rw [him1]; exact hsgn
    have hb2 := raised_same_sign δ (s + 2) hσ2 ht2 hs2
    have hb1 := raised_same_sign δ (s + 1) hσ1' ht1 hs1
    have hb2' : ‖gaussianMellin δ (s + 2)‖ ≤
        exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
          exp (-(π / 4) * |s.im|) := by
      rw [him2, hre2] at hb2
      exact hb2
    have hb1' : ‖gaussianMellin δ (s + 1)‖ ≤
        exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) * Gamma ((s.re + 1) / 2) *
          exp (-(π / 4) * |s.im|) := by
      rw [him1, hre1] at hb1
      exact hb1
    have hnorm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hrec := Decomp511b.twisted_recurrence_norm δ s hσ
    have hG2 : 0 ≤ Gamma ((s.re + 2) / 2) := (Gamma_pos_of_pos (by linarith)).le
    have hG1 : 0 ≤ Gamma ((s.re + 1) / 2) := (Gamma_pos_of_pos (by linarith)).le
    have hnum : 0 ≤ exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
          exp (-(π / 4) * |s.im|) +
        (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
          Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|)) := by positivity
    have hmain := Decomp511a.gamma_recurrence_coefficient s.re |s.im| (2 * π * |δ|)
      hσ0 hσ1 ht0 (by positivity)
    have hpi32 : π ^ ((3 : ℝ) / 2) = π * sqrt π := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one,
        sqrt_eq_rpow]
    calc
      ‖gaussianMellin δ s‖ ≤
          (‖gaussianMellin δ (s + 2)‖ + (2 * π * |δ|) * ‖gaussianMellin δ (s + 1)‖) /
            ‖s‖ := hrec
      _ ≤ (exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
              exp (-(π / 4) * |s.im|) +
            (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
              Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|))) / ‖s‖ :=
        div_le_div_of_nonneg_right
          (add_le_add hb2' (mul_le_mul_of_nonneg_left hb1' (by positivity)))
          (norm_nonneg s)
      _ ≤ (exp (π / 2) / 2 * |s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) *
              exp (-(π / 4) * |s.im|) +
            (2 * π * |δ|) * (exp (π / 2) / 2 * |s.im| ^ ((s.re + 1) / 2) *
              Gamma ((s.re + 1) / 2) * exp (-(π / 4) * |s.im|))) / |s.im| :=
        div_le_div_of_nonneg_left hnum ht0 hnorm
      _ = exp (π / 2) / 2 * exp (-(π / 4) * |s.im|) *
            ((|s.im| ^ ((s.re + 2) / 2) * Gamma ((s.re + 2) / 2) +
              2 * π * |δ| * |s.im| ^ ((s.re + 1) / 2) * Gamma ((s.re + 1) / 2)) /
              |s.im|) := by
        field_simp
      _ ≤ exp (π / 2) / 2 * exp (-(π / 4) * |s.im|) *
            (|s.im| ^ (s.re / 2) * (1 + sqrt π * (2 * π * |δ|) / sqrt |s.im|)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
            (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
        rw [hpi32]
        ring
  · have hs0 : s.re = 0 := le_antisymm (le_of_not_gt hσ) hσ0
    rw [Decomp511a.raw_mellin_zero_re δ s hs0, norm_zero]
    positivity

/-! ### Private helpers for `lemma_4_3_small_env`

P0014 Lemma 4.3, page 38, displays 4.26 to 4.28. The files `Prep1121TailRepair` and
`S11TailSmallLayer`/`S11TailSmallProofs` prove the same route for the majorant `tailEnv` of
display 4.34, but they import this module, so they cannot be imported here. The pieces are
therefore carried in below as private theorems, with the weight - f' of displays 4.27 and 4.28
written out, since a new `def` is not allowed. Statements above are unchanged. -/

open MeasureTheory Filter Topology

/-- The majorant of display 3.3 as a sum of its two branches, for t above 0. -/
private theorem smallEnv_eq (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    smallEnv δ t = exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
      exp (-(π / 4) * t) := by
  have hs : 0 < sqrt t := sqrt_pos.mpr ht
  unfold smallEnv
  field_simp

/-- The majorant of display 3.3 is nonnegative. -/
private theorem smallEnv_nn (δ : ℝ) {t : ℝ} (_ht : 0 ≤ t) : 0 ≤ smallEnv δ t := by
  unfold smallEnv
  have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t := by positivity
  have h2 : 0 ≤ exp (π / 2) * sqrt t / 2 := by positivity
  exact mul_nonneg (mul_nonneg h2 h1) (exp_pos _).le

/-- P0014 page 38: the derivative of - f is the weight - f' of displays 4.27 and 4.28. -/
private theorem hasDerivAt_neg_smallEnv (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => -smallEnv δ t) (exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x)) x := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ|
  have hs : HasDerivAt sqrt (1 / (2 * sqrt x)) x := hasDerivAt_sqrt hx.ne'
  have he : HasDerivAt (fun t : ℝ => exp (-(π / 4) * t))
      (exp (-(π / 4) * x) * (-(π / 4))) x := by
    simpa using ((hasDerivAt_id x).const_mul (-(π / 4))).exp
  have hg : HasDerivAt (fun t => -(exp (π / 2) / 2 * (sqrt t + c) * exp (-(π / 4) * t)))
      (exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x)) x := by
    have h := (((hs.add_const c).const_mul (exp (π / 2) / 2)).mul he).neg
    convert h using 1
    ring
  apply hg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [smallEnv_eq δ ht]

/-- The weight - f' is nonnegative for t at least 1, so f of display 3.3 decreases. -/
private theorem smallEnvD_nn (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) := by
  have hs : 1 ≤ sqrt t := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt ht
  have hc : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
  have hinv : 1 / (2 * sqrt t) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hpi : (1 : ℝ) / 2 ≤ π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by
    have h3 := pi_gt_three
    nlinarith
  have hk : 0 ≤ π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t) := by
    linarith
  positivity

/-- The weight - f' is at most pi/4 times f for t at least 1. -/
private theorem smallEnvD_le (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) ≤ π / 4 * smallEnv δ t := by
  have ht0 : 0 < t := by linarith
  rw [smallEnv_eq δ ht0]
  have hs : 0 < sqrt t := sqrt_pos.mpr ht0
  have hi : 0 ≤ 1 / (2 * sqrt t) := by positivity
  have h : π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t) ≤
      π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) := by linarith
  calc exp (π / 2) / 2 *
        (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) *
        exp (-(π / 4) * t)
      ≤ exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|)) *
        exp (-(π / 4) * t) := by gcongr
    _ = _ := by ring

/-- f of display 3.3 tends to 0 at infinity. -/
private theorem tendsto_neg_smallEnv (δ : ℝ) :
    Tendsto (fun t => -smallEnv δ t) atTop (𝓝 0) := by
  set c := 2 * π ^ ((3 : ℝ) / 2) * |δ|
  have hb : (0 : ℝ) < π / 4 := by positivity
  have h1 : Tendsto (fun t : ℝ => t ^ ((1 : ℝ) / 2) * exp (-(π / 4) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hb
  have h2 : Tendsto (fun t : ℝ => exp (-(π / 4) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have h3 : Tendsto (fun t : ℝ => -(exp (π / 2) / 2 *
      (t ^ ((1 : ℝ) / 2) * exp (-(π / 4) * t) + c * exp (-(π / 4) * t))))
      atTop (𝓝 0) := by
    simpa using ((h1.add (h2.const_mul c)).const_mul (exp (π / 2) / 2)).neg
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smallEnv_eq δ ht, sqrt_eq_rpow]
  ring

/-- Continuity of the majorant of display 3.3 on t above 0. -/
private theorem continuousOn_smallEnv (δ : ℝ) : ContinuousOn (smallEnv δ) (Set.Ioi 0) := by
  intro t ht
  exact (hasDerivAt_neg_smallEnv δ ht).continuousAt.neg.continuousWithinAt.congr
    (fun s _ => by simp) (by simp)

/-- Continuity of the weight - f' on t above 0. -/
private theorem continuousOn_smallEnvD (δ : ℝ) :
    ContinuousOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) (Set.Ioi 0) := by
  apply ContinuousOn.mul _ (by fun_prop)
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub (by fun_prop)
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro t ht
  have : 0 < sqrt t := sqrt_pos.mpr ht
  positivity

/-- P0014 page 38, the first display of the proof of Lemma 4.3: f(a) = int_a^oo - f'. -/
private theorem smallEnv_eq_integral (δ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) (Set.Ioi a) ∧
      smallEnv δ a = ∫ t in Set.Ioi a, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) := by
  have ha0 : 0 < a := by linarith
  have hc : ContinuousWithinAt (fun t => -smallEnv δ t) (Set.Ici a) a :=
    (hasDerivAt_neg_smallEnv δ ha0).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi a, HasDerivAt (fun t => -smallEnv δ t) (exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x)) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (ha0.trans hx)
  have hp : ∀ x ∈ Set.Ioi a, 0 ≤ exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x) :=
    fun x hx => smallEnvD_nn δ (ha.trans (le_of_lt hx))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp (tendsto_neg_smallEnv δ), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp (tendsto_neg_smallEnv δ)]
  ring

/-- t^3 e^(-0.7 t) is integrable on the tail. -/
private theorem integrable_rpow3_exp :
    IntegrableOn (fun t : ℝ => t ^ (3 : ℝ) * exp (-0.7 * t)) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := 0.7)
    (by norm_num) one_pos (by norm_num)
  simpa only [rpow_one] using this

/-- Pointwise domination of f times a quadratic-growth factor by t^3 e^(-0.7 t). -/
private theorem smallEnv_mul_abs_le (δ : ℝ) {c : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t)
    (hb : |f t| ≤ c * t ^ 2) :
    ‖smallEnv δ t * f t‖ ≤
      (exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|)) * |c| *
        (t ^ (3 : ℝ) * exp (-0.7 * t)) := by
  set K := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) with hK
  have hK0 : 0 ≤ K := by positivity
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ smallEnv δ t := smallEnv_nn δ (by linarith)
  have hs : smallEnv δ t ≤ K * t * exp (-(π / 4) * t) := by
    rw [smallEnv_eq δ ht0]
    have hsq : sqrt t ≤ t := by
      nlinarith [sq_sqrt ht0.le, sqrt_nonneg t, ht, sq_nonneg (sqrt t - 1)]
    have hle : sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ| ≤
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * t := by
      have hc0 : 0 ≤ 2 * π ^ ((3 : ℝ) / 2) * |δ| := by positivity
      nlinarith
    calc exp (π / 2) / 2 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) *
          exp (-(π / 4) * t)
        ≤ exp (π / 2) / 2 * ((1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) * t) *
          exp (-(π / 4) * t) := by gcongr
      _ = K * t * exp (-(π / 4) * t) := by rw [hK]; ring
  have hf : |f t| ≤ |c| * t ^ 2 := by
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h3 : t ^ (3 : ℝ) = t * t ^ 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    ring
  have hexp : exp (-(π / 4) * t) ≤ exp (-0.7 * t) := by
    apply exp_le_exp.mpr
    nlinarith [pi_gt_three]
  have hE : 0 < exp (-0.7 * t) := exp_pos _
  rw [h3, norm_mul, Real.norm_of_nonneg hs0, Real.norm_eq_abs]
  calc smallEnv δ t * |f t| ≤ (K * t * exp (-(π / 4) * t)) * (|c| * t ^ 2) :=
        mul_le_mul hs hf (abs_nonneg _) (by positivity)
    _ = K * |c| * (t * t ^ 2 * exp (-(π / 4) * t)) := by ring
    _ ≤ K * |c| * (t * t ^ 2 * exp (-0.7 * t)) := by gcongr
    _ = K * |c| * (t * t ^ 2 * exp (-0.7 * t)) := rfl

/-- Integrability of f times a continuous function of at most quadratic growth on the tail. -/
private theorem integrable_smallEnv_mul (δ : ℝ) {T c : ℝ} (hT : 1 ≤ T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ici T)) (hb : ∀ t, T ≤ t → |f t| ≤ c * t ^ 2) :
    IntegrableOn (fun t => smallEnv δ t * f t) (Set.Ioi T) := by
  set K := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) with hK
  have hdom : IntegrableOn (fun t : ℝ => t ^ (3 : ℝ) * exp (-0.7 * t)) (Set.Ioi T) :=
    integrable_rpow3_exp.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hm : AEStronglyMeasurable (fun t => smallEnv δ t * f t)
      (volume.restrict (Set.Ioi T)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · exact (continuousOn_smallEnv δ).mono (Set.Ioi_subset_Ioi (by linarith))
    · exact hf.mono Set.Ioi_subset_Ici_self
  refine Integrable.mono' (hdom.const_mul (K * |c|)) hm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  exact smallEnv_mul_abs_le δ (hT.trans (le_of_lt ht)) (hb t (le_of_lt ht))

/-- Integrability of - f' times a function of at most quadratic growth on the tail. -/
private theorem integrable_smallEnvD_mul (δ : ℝ) {T c : ℝ} (hT : 1 ≤ T) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ici T)) (hb : ∀ t, T ≤ t → |f t| ≤ c * t ^ 2) :
    IntegrableOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * f t) (Set.Ioi T) := by
  have h := integrable_smallEnv_mul δ hT f hf hb
  have hm : AEStronglyMeasurable (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * f t)
      (volume.restrict (Set.Ioi T)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · exact (continuousOn_smallEnvD δ).mono (Set.Ioi_subset_Ioi (by linarith))
    · exact hf.mono Set.Ioi_subset_Ici_self
  refine Integrable.mono' (h.norm.const_mul (π / 4)) hm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
  have ht1 : (1 : ℝ) ≤ t := hT.trans (le_of_lt ht)
  have hd0 := smallEnvD_nn δ ht1
  have hs0 : 0 ≤ smallEnv δ t := smallEnv_nn δ (by linarith)
  have hle := smallEnvD_le δ ht1
  rw [norm_mul, Real.norm_of_nonneg hd0, norm_mul, Real.norm_of_nonneg hs0]
  calc exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ‖f t‖ ≤ (π / 4 * smallEnv δ t) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = π / 4 * (smallEnv δ t * ‖f t‖) := by ring

/-- f of display 3.3 times a function of quadratic growth tends to 0. -/
private theorem tendsto_smallEnv_mul (δ : ℝ) (f : ℝ → ℝ) (c T : ℝ)
    (hb : ∀ t, T ≤ t → |f t| ≤ c * t ^ 2) :
    Tendsto (fun t => smallEnv δ t * f t) atTop (𝓝 0) := by
  set K := exp (π / 2) / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ|) with hK
  have h1 : Tendsto (fun t : ℝ => t ^ (3 : ℝ) * exp (-0.7 * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 0.7 (by norm_num)
  have h2 : Tendsto (fun t : ℝ => K * |c| * (t ^ (3 : ℝ) * exp (-0.7 * t)))
      atTop (𝓝 0) := by
    simpa using h1.const_mul (K * |c|)
  apply squeeze_zero_norm' _ h2
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  exact smallEnv_mul_abs_le δ (le_trans (le_max_right _ _) ht)
    (hb t (le_trans (le_max_left _ _) ht))

/-- An elementary two sided bound on the logarithm. -/
private theorem abs_log_le_add_inv {y : ℝ} (hy : 0 < y) : |log y| ≤ y + y⁻¹ := by
  have h1 := log_le_sub_one_of_pos hy
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv] at h2
  have := inv_pos.mpr hy
  rw [abs_le]; constructor <;> linarith

/-- Quadratic growth bound for the density of display 4.28. -/
private theorem mainDensity_bound (q : ℕ) [NeZero q] {t : ℝ} (ht : 1 ≤ t) :
    |1 / (2 * π) * log ((q : ℝ) * t / (2 * π))| ≤ ((q : ℝ) + 7) * t ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hy : 0 < (q : ℝ) * t / (2 * π) := by positivity
  have hl := abs_log_le_add_inv hy
  have hpi := pi_gt_three
  have h1 : (q : ℝ) * t / (2 * π) ≤ q * t := div_le_self (by positivity) (by linarith)
  have h2 : ((q : ℝ) * t / (2 * π))⁻¹ ≤ 7 := by
    rw [inv_div, div_le_iff₀ (by positivity)]
    have hqt : (1 : ℝ) ≤ q * t := by nlinarith
    nlinarith [pi_lt_d2]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  have h3 : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc 1 / (2 * π) * |log ((q : ℝ) * t / (2 * π))| ≤ 1 * (q * t + 7) := by
        apply mul_le_mul h3 (by linarith) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by nlinarith

/-- Quadratic growth bound for the density of display 4.35. -/
private theorem countDensity_bound (q : ℕ) [NeZero q] {t : ℝ} (ht : 1 ≤ t) :
    |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 := by
  have h := mainDensity_bound q ht
  have e : TailIntegral123.countDensity q t =
      (1 / (2 * π) * log ((q : ℝ) * t / (2 * π))) + 1 / (4 * t) := rfl
  have h4 : |1 / (4 * t)| ≤ t ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  rw [e]
  calc _ ≤ |1 / (2 * π) * log ((q : ℝ) * t / (2 * π))| + |1 / (4 * t)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- Quadratic growth bound for the error of display 4.26. -/
private theorem bookError_bound (q : ℕ) [NeZero q] {t : ℝ} (ht : 1 ≤ t) :
    |ZeroCount1623.bookError q t| ≤ ((q : ℝ) + 4) * t ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqt : (1 : ℝ) ≤ q * t := by nlinarith
  have hl0 := log_nonneg hqt
  have hl := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < q * t)
  unfold ZeroCount1623.bookError
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- Quadratic growth bound for the main term of display 4.26. -/
private theorem bookMain_bound (q : ℕ) [NeZero q] {t : ℝ} (ht : 1 ≤ t) :
    |ZeroCount1623.bookMain q t| ≤ ((q : ℝ) + 18) * t ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpi := pi_gt_three
  have he : exp 1 < 2.7182818286 := exp_one_lt_d9
  have hy : 0 < (q : ℝ) * t / (2 * π * exp 1) := by positivity
  have hl := abs_log_le_add_inv hy
  have h1 : (q : ℝ) * t / (2 * π * exp 1) ≤ q * t :=
    div_le_self (by positivity) (by nlinarith [add_one_le_exp (1 : ℝ)])
  have hqt : (1 : ℝ) ≤ q * t := by nlinarith
  have h2 : ((q : ℝ) * t / (2 * π * exp 1))⁻¹ ≤ 18 := by
    rw [inv_div, div_le_iff₀ (by positivity)]
    nlinarith [pi_lt_d2, exp_pos 1]
  unfold ZeroCount1623.bookMain
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / (2 * π))]
  have h3 : t / (2 * π) ≤ t := div_le_self (by linarith) (by linarith)
  calc t / (2 * π) * |log ((q : ℝ) * t / (2 * π * exp 1))| ≤ t * (q * t + 18) := by
        apply mul_le_mul h3 (by linarith) (abs_nonneg _) (by linarith)
    _ ≤ _ := by nlinarith

/-- Continuity of the density of display 4.35 on the tail. -/
private theorem continuousOn_countDensity (q : ℕ) [NeZero q] {T : ℝ} (hT : 1 ≤ T) :
    ContinuousOn (fun t => TailIntegral123.countDensity q t) (Set.Ici T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold TailIntegral123.countDensity
  apply ContinuousOn.add
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; positivity
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; positivity

/-- Continuity of the main term of display 4.26 on the tail. -/
private theorem continuousOn_bookMain (q : ℕ) [NeZero q] {T : ℝ} (hT : 1 ≤ T) :
    ContinuousOn (fun t => ZeroCount1623.bookMain q t) (Set.Ici T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold ZeroCount1623.bookMain
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.log (by fun_prop)
  intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; positivity

/-- Continuity of the error of display 4.26 on the tail. -/
private theorem continuousOn_bookError (q : ℕ) [NeZero q] {T : ℝ} (hT : 1 ≤ T) :
    ContinuousOn (fun t => ZeroCount1623.bookError q t) (Set.Ici T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold ZeroCount1623.bookError
  apply ContinuousOn.add _ continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.log (by fun_prop)
  intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; positivity

/-- Continuity of the density of display 4.28 on the tail. -/
private theorem continuousOn_mainDensity (q : ℕ) [NeZero q] {T : ℝ} (hT : 1 ≤ T) :
    ContinuousOn (fun t => 1 / (2 * π) * log ((q : ℝ) * t / (2 * π))) (Set.Ici T) := by
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.log (by fun_prop)
  intro t ht
  have : (1 : ℝ) ≤ t := hT.trans ht
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  positivity

/-- The derivative of the error of display 4.26 is 0.15 / t. -/
private theorem hasDerivAt_bookError (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ZeroCount1623.bookError q t) (0.15 / x) x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h := (((hasDerivAt_id x).const_mul (q : ℝ)).log
    (by simpa using (mul_pos hq hx).ne')).const_mul
    (0.15 : ℝ) |>.add_const (3.389 : ℝ)
  unfold ZeroCount1623.bookError
  simp only [id_eq, mul_one] at h
  convert h using 1
  rw [div_mul_cancel_left₀ hq.ne']
  ring

/-- The derivative of the main term of display 4.26 is the density of display 4.28. -/
private theorem hasDerivAt_bookMain (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ZeroCount1623.bookMain q t) (1 / (2 * π) * log ((q : ℝ) * x / (2 * π))) x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc : (0 : ℝ) < 2 * π * exp 1 := by positivity
  have hl : HasDerivAt (fun t => log ((q : ℝ) * t / (2 * π * exp 1)))
      (((q : ℝ) * 1 / (2 * π * exp 1)) / ((q : ℝ) * x / (2 * π * exp 1))) x :=
    (((hasDerivAt_id x).const_mul (q : ℝ)).div_const _).log
      (by simpa using (div_pos (mul_pos hq hx) hc).ne')
  have hm : HasDerivAt (fun t => t / (2 * π)) (1 / (2 * π)) x := by
    simpa using (hasDerivAt_id x).div_const (2 * π)
  have h := hm.mul hl
  unfold ZeroCount1623.bookMain
  convert h using 1
  have e : log ((q : ℝ) * x / (2 * π)) = log ((q : ℝ) * x / (2 * π * exp 1)) + 1 := by
    rw [show (q : ℝ) * x / (2 * π * exp 1) = (q : ℝ) * x / (2 * π) / exp 1 by ring,
      log_div (by positivity) (exp_pos 1).ne', log_exp]; ring
  rw [e]
  field_simp
/-- Quadratic growth of the increment of the main term of display 4.26. -/
private theorem bookMain_sub_bound (q : ℕ) [NeZero q] {T t : ℝ} (hT : 1 ≤ T)
    (ht : T ≤ t) :
    |ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T| ≤
      ((q : ℝ) + 18 + |ZeroCount1623.bookMain q T|) * t ^ 2 := by
  have h1 := bookMain_bound q (hT.trans ht)
  have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
  calc |ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T|
      ≤ |ZeroCount1623.bookMain q t| + |ZeroCount1623.bookMain q T| := abs_sub _ _
    _ ≤ _ := by nlinarith [abs_nonneg (ZeroCount1623.bookMain q T)]

/-- P0014 page 38, display 4.28: integration by parts of - f' against the main term increment. -/
private theorem ibp_main_aux (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) =
      ∫ t in Set.Ioi T, smallEnv δ t * (1 / (2 * π) * log ((q : ℝ) * t / (2 * π))) := by
  have hT0 : 0 < T := by linarith
  have hu : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => -smallEnv δ t) (exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x)) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (hT0.trans hx)
  have hv : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t => ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) (1 / (2 * π) * log ((q : ℝ) * x / (2 * π))) x :=
    fun x hx => (hasDerivAt_bookMain q (hT0.trans hx)).sub_const _
  have hbM : ∀ t, T ≤ t → |ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T| ≤
      ((q : ℝ) + 18 + |ZeroCount1623.bookMain q T|) * t ^ 2 :=
    fun t ht => bookMain_sub_bound q hT ht
  have huv' : IntegrableOn ((fun t => -smallEnv δ t) * fun t => 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)))
      (Set.Ioi T) := by
    have := (integrable_smallEnv_mul δ hT _ (continuousOn_mainDensity q hT)
      (fun t ht => mainDensity_bound q (hT.trans ht))).neg
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have hu'v : IntegrableOn ((fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) * fun t =>
      ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) (Set.Ioi T) :=
    integrable_smallEnvD_mul δ hT _
      (ContinuousOn.sub (continuousOn_bookMain q hT) continuousOn_const) hbM
  have hcont : ContinuousAt (fun t => -smallEnv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) T :=
    (hasDerivAt_neg_smallEnv δ hT0).continuousAt.mul
      ((hasDerivAt_bookMain q hT0).continuousAt.sub continuousAt_const)
  have h_zero : Tendsto ((fun t => -smallEnv δ t) * fun t =>
      ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) (𝓝[>] T) (𝓝 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi T))
    simpa [Pi.mul_def] using this
  have h_infty : Tendsto ((fun t => -smallEnv δ t) * fun t =>
      ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) atTop (𝓝 0) := by
    have := (tendsto_smallEnv_mul δ _ ((q : ℝ) + 18 + |ZeroCount1623.bookMain q T|) T
      hbM).neg
    simpa [Pi.mul_def, neg_mul] using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  simp only [neg_mul, integral_neg, zero_sub] at h
  simpa using (congrArg Neg.neg h).symm

/-- P0014 page 38, the display after 4.28, with the boundary term f(T) E(T) kept. -/
private theorem ibp_error_aux (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t =
      smallEnv δ T * ZeroCount1623.bookError q T +
        ∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t) := by
  have hT0 : 0 < T := by linarith
  have hI := integrable_smallEnvD_mul δ hT _ (continuousOn_bookError q hT)
    (fun t ht => bookError_bound q (hT.trans ht))
  have hu : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => -smallEnv δ t) (exp (π / 2) / 2 * (π / 4 * (sqrt x + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt x)) * exp (-(π / 4) * x)) x :=
    fun x hx => hasDerivAt_neg_smallEnv δ (hT0.trans hx)
  have hv : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t => ZeroCount1623.bookError q t) (0.15 / x) x :=
    fun x hx => hasDerivAt_bookError q (hT0.trans hx)
  have hb15 : ∀ t, T ≤ t → |0.15 / t| ≤ 1 * t ^ 2 := by
    intro t ht
    have : (1 : ℝ) ≤ t := hT.trans ht
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have hc15 : ContinuousOn (fun t : ℝ => 0.15 / t) (Set.Ici T) := by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; simp only [id]; positivity
  have huv' : IntegrableOn ((fun t => -smallEnv δ t) * fun t => 0.15 / t) (Set.Ioi T) := by
    have := (integrable_smallEnv_mul δ hT _ hc15 hb15).neg
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  have hcont : ContinuousAt (fun t => -smallEnv δ t * ZeroCount1623.bookError q t) T :=
    (hasDerivAt_neg_smallEnv δ hT0).continuousAt.mul
      (hasDerivAt_bookError q hT0).continuousAt
  have h_zero : Tendsto ((fun t => -smallEnv δ t) * fun t => ZeroCount1623.bookError q t)
      (𝓝[>] T) (𝓝 (-smallEnv δ T * ZeroCount1623.bookError q T)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto ((fun t => -smallEnv δ t) * fun t => ZeroCount1623.bookError q t)
      atTop (𝓝 0) := by
    have := (tendsto_smallEnv_mul δ _ ((q : ℝ) + 4) T
      (fun t ht => bookError_bound q (hT.trans ht))).neg
    simpa [Pi.mul_def, neg_mul] using this
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hI h_zero h_infty
  simp only [neg_mul, integral_neg] at h
  have h2 : (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) =
      (∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t) -
        smallEnv δ T * ZeroCount1623.bookError q T := by
    simpa using congrArg Neg.neg h
  exact (sub_eq_iff_eq_add.mp h2.symm).trans (add_comm _ _)

/-- P0014 page 38, displays 4.27 and 4.28 with the boundary term kept. -/
private theorem small_ibp_aux (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      2 * (∫ t in Set.Ioi T, smallEnv δ t * (1 / (2 * π) * log ((q : ℝ) * t / (2 * π)))) +
        2 * (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) +
          4 * (smallEnv δ T * ZeroCount1623.bookError q T) := by
  obtain ⟨hgint, hGT⟩ := smallEnv_eq_integral δ hT
  have hE1 := ibp_main_aux q δ hT
  have hE2 := ibp_error_aux q δ hT
  have hI1 : IntegrableOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) (Set.Ioi T) :=
    integrable_smallEnvD_mul δ hT _
      (ContinuousOn.sub (continuousOn_bookMain q hT) continuousOn_const)
      (fun t ht => bookMain_sub_bound q hT ht)
  have hI2 : IntegrableOn (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t) (Set.Ioi T) :=
    integrable_smallEnvD_mul δ hT _ (continuousOn_bookError q hT)
      (fun t ht => bookError_bound q (hT.trans ht))
  have hA : IntegrableOn (fun t => 2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T))) (Set.Ioi T) :=
    hI1.const_mul 2
  have hB : IntegrableOn (fun t => 2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t))
      (Set.Ioi T) := hI2.const_mul 2
  have hC : IntegrableOn (fun t => 2 * ZeroCount1623.bookError q T * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)))
      (Set.Ioi T) := hgint.const_mul _
  have hAB : IntegrableOn (fun t => 2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t)) (Set.Ioi T) := hA.add hB
  have hpt : ∀ t, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) =
      (2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t)) +
        (2 * ZeroCount1623.bookError q T) * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) := by
    intro t; ring
  have hsplit : (∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      ∫ t in Set.Ioi T, (2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
        (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t)) +
        (2 * ZeroCount1623.bookError q T) * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) := by
    apply integral_congr_ae
    filter_upwards with t
    exact hpt t
  have hfun : (fun t => (2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) * ZeroCount1623.bookError q t)) +
        (2 * ZeroCount1623.bookError q T) * (exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t))) =
      fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
        (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
          2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) := by
    exact funext (fun t => (hpt t).symm)
  refine ⟨?_, ?_⟩
  · exact hfun ▸ hAB.add hC
  · rw [hsplit, integral_add hAB hC, integral_add hA hB, integral_const_mul,
      integral_const_mul, integral_const_mul, ← hGT, hE1, hE2]
    ring

/-- P0014 page 38, the step after display 4.28: M' + E' is at most `countDensity`. -/
private theorem small_density_le_aux (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Ioi T, smallEnv δ t * (1 / (2 * π) * log ((q : ℝ) * t / (2 * π)))) +
        (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) ≤
      ∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t := by
  have h1 := integrable_smallEnv_mul δ hT _ (c := (q : ℝ) + 7)
    (continuousOn_mainDensity q hT)
    (fun t ht => mainDensity_bound q (hT.trans ht))
  have h2 := integrable_smallEnv_mul δ hT (fun t => 0.15 / t) (c := 1) (by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht; have : (1 : ℝ) ≤ t := hT.trans ht; simp only [id]; positivity) (by
    intro t ht
    have : (1 : ℝ) ≤ t := hT.trans ht
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith)
  have h3 := integrable_smallEnv_mul δ hT _ (continuousOn_countDensity q hT)
    (fun t ht => countDensity_bound q (hT.trans ht))
  rw [← integral_add h1 h2]
  apply setIntegral_mono_on (h1.add h2) h3 measurableSet_Ioi
  intro t ht
  have ht1 : (1 : ℝ) ≤ t := hT.trans (le_of_lt ht)
  have hG : 0 ≤ smallEnv δ t := smallEnv_nn δ (by linarith)
  have e : TailIntegral123.countDensity q t = (1 / (2 * π) * log ((q : ℝ) * t / (2 * π))) + 1 / (4 * t) := rfl
  rw [e]
  have : 0.15 / t ≤ 1 / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left this hG]

/-- A finite piece of the two sided count of display 4.26 is at most its full increment. -/
private theorem finCount_le_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (S : Finset (TailIdx χ T)) {t : ℝ} (ht : T < t) :
    (∑ ρ ∈ S, (if |ρ.val.im| < t then (ZeroCount1623.mult χ ρ.val : ℝ) else 0)) ≤
      (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ t).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) - (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) := by
  classical
  set A := (ZeroCount1623.stripZeros_finite χ t).toFinset
  set B := (ZeroCount1623.stripZeros_finite χ T).toFinset
  have hBA : B ⊆ A := by
    intro z hz
    simp only [A, B, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros] at hz ⊢
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans ht.le⟩
  have hdiff : (∑ ρ ∈ A, (ZeroCount1623.mult χ ρ : ℝ)) -
      (∑ ρ ∈ B, (ZeroCount1623.mult χ ρ : ℝ)) =
      ∑ z ∈ A \ B, (ZeroCount1623.mult χ z : ℝ) := by
    rw [← Finset.sum_sdiff hBA]; ring
  rw [hdiff, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun ρ : TailIdx χ T => ρ.val)
      ↑(S.filter fun ρ => |ρ.val.im| < t) := fun a _ b _ h => Subtype.ext h
  rw [← Finset.sum_image (f := fun z => (ZeroCount1623.mult χ z : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_image, Finset.mem_filter] at hz
    obtain ⟨ρ, ⟨_, hρt⟩, rfl⟩ := hz
    simp only [A, B, Finset.mem_sdiff, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros]
    refine ⟨⟨ρ.property.1, ρ.property.2.1, ρ.property.2.2.1, hρt.le⟩, ?_⟩
    intro h; exact absurd h.2.2.2 (not_le.mpr ρ.property.2.2.2)
  · intro _ _ _; positivity

/-- The finite Stieltjes swap of page 38. -/
private theorem finCount_integral_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (g : ℝ → ℝ) (hgint : IntegrableOn g (Set.Ioi T)) (S : Finset (TailIdx χ T)) :
    ∑ ρ ∈ S, (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, g t =
      ∫ t in Set.Ioi T, g t *
        ∑ ρ ∈ S, (if |ρ.val.im| < t then (ZeroCount1623.mult χ ρ.val : ℝ) else 0) := by
  classical
  have hterm : ∀ ρ : TailIdx χ T, (fun t => g t *
      (if |ρ.val.im| < t then (ZeroCount1623.mult χ ρ.val : ℝ) else 0)) =
      fun t => (ZeroCount1623.mult χ ρ.val : ℝ) * (Set.Ioi |ρ.val.im|).indicator g t := by
    intro ρ; funext t
    by_cases h : |ρ.val.im| < t
    · simp [h]; ring
    · simp [h]
  have hint : ∀ ρ ∈ S, Integrable (fun t => g t *
      (if |ρ.val.im| < t then (ZeroCount1623.mult χ ρ.val : ℝ) else 0))
      (volume.restrict (Set.Ioi T)) := by
    intro ρ _
    rw [hterm ρ]
    exact (hgint.indicator measurableSet_Ioi).const_mul _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum S hint]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [hterm ρ, integral_const_mul, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ρ.property.2.2.2.le)]

/-- P0014 page 38, the first display of the proof of Lemma 4.3: the Stieltjes rewriting of a
sum over zeros above T as an integral of - f' against the count, as an inequality against any
upper bound U of the count increment. -/
private theorem layer_cake_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (g U : ℝ → ℝ) (hg : ∀ t, T < t → 0 ≤ g t) (hgint : IntegrableOn g (Set.Ioi T))
    (hU : ∀ t, T < t → (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ t).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) - (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) ≤ U t)
    (hgU : IntegrableOn (fun t => g t * U t) (Set.Ioi T)) :
    Summable (fun ρ : TailIdx χ T =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, g t) ∧
      (∑' ρ : TailIdx χ T,
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, g t) ≤
        ∫ t in Set.Ioi T, g t * U t := by
  have hnn : 0 ≤ fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, g t := by
    intro ρ
    apply mul_nonneg (Nat.cast_nonneg _)
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact hg t (ρ.property.2.2.2.trans ht)
  have hfin : ∀ S : Finset (TailIdx χ T), ∑ ρ ∈ S,
      (ZeroCount1623.mult χ ρ.val : ℝ) * (∫ t in Set.Ioi |ρ.val.im|, g t) ≤
        ∫ t in Set.Ioi T, g t * U t := by
    intro S
    rw [finCount_integral_aux χ g hgint S]
    apply integral_mono_of_nonneg
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      apply mul_nonneg (hg t ht)
      apply Finset.sum_nonneg; intro _ _; split_ifs <;> positivity
    · exact hgU
    · refine (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => ?_)
      exact mul_le_mul_of_nonneg_left ((finCount_le_aux χ S ht).trans (hU t ht)) (hg t ht)
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- Display 4.26, the increment of the two sided count, from `ZeroCount1623.zero_count_two_sided`
and hence from the cited `ZeroCount1623.book_zero_count`, both error terms kept. -/
private theorem count_increment_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T t : ℝ} (hT : 1 ≤ T) (hTt : T ≤ t) :
    (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ t).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) - (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) ≤
      2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) := by
  have h1 := abs_le.mp (ZeroCount1623.zero_count_two_sided χ hχ (hT.trans hTt))
  have h2 := abs_le.mp (ZeroCount1623.zero_count_two_sided χ hχ hT)
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- LEAF: P0014 Lemma 4.3, page 38, displays 4.26 to 4.28, applied to the decreasing function
f = `smallEnv delta` of display 3.3, with the boundary term 2 f(T) E(T) KEPT, in place of the
printed step after 4.28 that drops it. MEDIUM.
Route: partial summation on each half plane against ZeroCount1623.bookCount, zeros of chi below
-T going to zeros of chi inverse above T by ZeroCount1623.mult_inv_conj; N(t) is within bookError
of bookMain by ZeroCount1623.book_zero_count; bookMain' + bookError' is at most countDensity;
f(X) N(X) tends to 0, and smallEnv is decreasing on t at least 1. -/
theorem lemma_4_3_small_env (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  obtain ⟨hgint, -⟩ := smallEnv_eq_integral δ hT1
  obtain ⟨hgU, hint⟩ := small_ibp_aux q δ hT1
  have hU : ∀ t, T < t →
      (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ t).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) -
        (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset, (ZeroCount1623.mult χ ρ : ℝ)) ≤
        2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) :=
    fun t ht => count_increment_le χ hχ hT1 ht.le
  obtain ⟨hsum, hle⟩ := layer_cake_le χ T (fun t => exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t))
    (fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))
    (fun t ht => smallEnvD_nn δ (hT1.trans ht.le)) hgint hU hgU
  have hle' :
      (∑' ρ : TailIdx χ T,
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t)) ≤
        ∫ t in Set.Ioi T, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) *
          (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) := by
    simpa using hle
  have hpt : ∀ ρ : TailIdx χ T,
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| =
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) := by
    intro ρ
    have h1 : (1 : ℝ) ≤ |ρ.val.im| := by linarith [ρ.property.2.2.2]
    rw [(smallEnv_eq_integral δ h1).2]
  have hfun : (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) * exp (-(π / 4) * t) :=
    funext hpt
  have hdens := small_density_le_aux q δ hT1
  refine ⟨hfun ▸ hsum, ?_⟩
  rw [hfun]
  refine hle'.trans ?_
  rw [hint]
  unfold smallBound
  linarith

/-- PROVED. The majorant of display 3.3 is nonnegative for t >= 0. -/
theorem smallEnv_nonneg (δ : ℝ) {t : ℝ} (_ht : 0 ≤ t) : 0 ≤ smallEnv δ t := by
  unfold smallEnv
  have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t := by positivity
  have h2 : 0 ≤ exp (π / 2) * sqrt t / 2 := by positivity
  exact mul_nonneg (mul_nonneg h2 h1) (exp_pos _).le

/-- PROVED from the LEAF `display_3_3`: on the small side, the multiplicity weighted Mellin norm
of a zero above height T is at most its multiplicity times `smallEnv` at its height,
using abs tau^(sigma/2) <= abs tau^(1/2) for abs tau >= 1 and sigma <= 1. -/
theorem small_side_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ (largeSide χ δ T)ᶜ) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have h2 : (2 : ℝ) ≤ |ρ.val.im| := by linarith
  have hsgn : δ = 0 ∨ 0 < δ * ρ.val.im := by
    simp only [largeSide, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_lt] at hρ
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      have hle := hρ hδ
      have hne : ρ.val.im ≠ 0 := by
        intro h; rw [h, abs_zero] at him; linarith
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd h.symm (mul_ne_zero hδ hne)
  have hF := display_3_3 δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le h2 hsgn
  have hpow : |ρ.val.im| ^ (ρ.val.re / 2) ≤ sqrt |ρ.val.im| := by
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le (by linarith)
    linarith [ρ.property.2.2.1]
  have hF' : ‖gaussianMellin δ ρ.val‖ ≤ smallEnv δ |ρ.val.im| := by
    refine hF.trans ?_
    unfold smallEnv
    have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im| := by positivity
    have he := (exp_pos (-(π / 4) * |ρ.val.im|)).le
    have hc : 0 ≤ exp (π / 2) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hpow hc
    calc exp (π / 2) * |ρ.val.im| ^ (ρ.val.re / 2) / 2 *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|)
        = (exp (π / 2) / 2 * |ρ.val.im| ^ (ρ.val.re / 2)) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          ring
      _ ≤ (exp (π / 2) / 2 * sqrt |ρ.val.im|) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          gcongr
      _ = _ := by ring
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hF' (Nat.cast_nonneg _)

/-- PROVED from the LEAFs `display_3_3` and `lemma_4_3_small_env`: the statement of
the small side of the tail, the zeros off `largeSide`. Numerics: smallBound is below 3e-26 of the sealed budget at q = 1, 5, 100, T = 100, delta = 0, and below 1e-6 of it in every tested case, see route-tail.md. -/
theorem small_side_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := lemma_4_3_small_env q χ hχ δ T hT
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
    intro ρ
    by_cases hρ : ρ ∈ (largeSide χ δ T)ᶜ
    · rw [Set.indicator_of_mem hρ]
      exact small_side_pointwise χ δ T hT ρ hρ
    · rw [Set.indicator_of_notMem hρ]
      exact mul_nonneg (Nat.cast_nonneg _) (smallEnv_nonneg δ (abs_nonneg _))
  have hnn : ∀ ρ : TailIdx χ T,
      0 ≤ Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
    intro ρ
    apply Set.indicator_nonneg
    intro ρ _
    unfold mellinMassTerm
    positivity
  have hsi := Summable.of_nonneg_of_le hnn hle hs
  exact (hsi.tsum_le_tsum hle hs).trans hb

/-- LEAF: P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, one sided, for the large half plane
sgn Im rho opposite to sgn delta, with the small side allowance of display 3.3 subtracted. HARD.
Each zero costs at most 4.226 times the envelope by hcor, Corollary 3.2 display 3.4, and the
zeros are counted by Lemma 4.3 on one half plane only. Believed TRUE: at most 0.54 of the budget
with true Mellin norms and an adversarial count. QUESTION: display 3.1 with the one sided count
overshoots the budget by up to 1.67; see notes/fable-20261129/HelfgottMajor-S11-tail-split.md. -/
theorem large_side_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  sorry

/-- PROVED from the two LEAFs and the proved summability
`SplitGaussian123.tail_mass_summable_of_corollary`, which is CONDITIONAL ON
ZeroCount1623.book_zero_count. The sealed statement of `tail_mass_of_corollary`, verbatim:
the tail sum splits into its large side and its small side. -/
theorem tail_mass_of_corollary_S11 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  have hs := tail_mass_summable_of_corollary χ hχ δ T hT hcor
  refine ⟨hs, ?_⟩
  have h1 := large_side_mass_le q χ hχ δ T hT hzeros hcor
  have h2 := small_side_mass_le q χ hχ δ T hT
  have hsplit : (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) =
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) +
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) := by
    rw [← (hs.indicator _).tsum_add (hs.indicator _)]
    apply tsum_congr
    intro ρ
    exact (Set.indicator_self_add_compl_apply (largeSide χ δ T)
      (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ρ).symm
  change (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤ _
  rw [hsplit]
  linarith

/-- Match check: the assembly has exactly the type of the sealed statement. -/
example : type_of% @SplitGaussian123.tail_mass_of_corollary =
    type_of% @tail_mass_of_corollary_S11 := rfl

end LeanLab.HelfgottMajor.S11TailSplit

#print axioms LeanLab.HelfgottMajor.S11TailSplit.tail_mass_of_corollary_S11
#print axioms LeanLab.HelfgottMajor.S11TailSplit.small_side_mass_le
#print axioms LeanLab.HelfgottMajor.S11TailSplit.small_side_pointwise
#print axioms LeanLab.HelfgottMajor.S11TailSplit.smallEnv_nonneg
#print axioms LeanLab.HelfgottMajor.S11TailSplit.display_3_3