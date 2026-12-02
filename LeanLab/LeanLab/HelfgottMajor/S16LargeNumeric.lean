import LeanLab.HelfgottMajor.S16SmallBound

/-!
S16 large side unit, fourth pass, built on S16SmallBound, branch large-small-p6. Split of the two
HARD numeric LEAFs `S16LargeSide.large_budget_numeric` and
`S16LargeSide.large_budget_numeric_zeta`, the step of P0014 Lemma 4.5, page 41, after display
4.35, with the function phi = `S16LargeSide.bookEnv` of the book, display 16.34.

The integrals are replaced by closed forms, each a separate LEAF, and what is left is one
inequality between elementary functions of q, delta and T:

* LEAF `bookEnv_integral_le`, HARD: the integral of phi against the zero density is at most
  phi(T) (L / (2 pi R) + 1 / (4 T R1)), L = log(q T / 2 pi), by book Lemma 16.12, page 436,
  as applied on pages 437 to 439, with R = `rateMain` and R1 = `rateInv`.
* PROVED `expTail_lower`: the exponential tail integral is at least
  e^(-0.1598 T) L / (2 pi 0.1598).
* LEAF `gaussTail_lower`, MEDIUM: the Gaussian tail integral is at least
  e^(-a T^2) L / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T), a = 0.1065 / (pi delta)^2.
* the small side allowance is at most 10^(-6) expTail, the PROVED
  `S16SmallBound.smallBound_le_expTail`.
* LEAF `large_scalar`, HARD: the inequality between the closed forms for q at least 3.
* LEAF `large_scalar_zeta`, HARD: the same for q = 1 with the boundary 2 phi(T) (0.17 log T + 2).
* PROVED `large_budget_numeric_S16`, `large_budget_numeric_zeta_S16`, rfl checks.

QUESTION on the book, page 438: the display for R = g'(T) - f2'(T)/f2(T) subtracts 1/(2T) when
T is above (2 pi delta)^2 and nothing below it. The factor min(1, sqrt t / (2 pi abs delta)) of
f2 has logarithmic derivative 1/(2t) BELOW (2 pi delta)^2 and 0 above, so the two cases are
swapped. `rateMain` and `rateInv` use the corrected cases. The printed constants of displays
16.35 and 16.36 are not used here.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16LargeNumeric
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailSplit LeanLab.HelfgottMajor.S16LargeSide

/-- The rate R1 = g'(T) - f2'(T)/f2(T) of book Lemma 16.12, page 436, for the second integral
of Lemma 16.14, page 439, f2 = min(1, sqrt t / (2 pi abs delta)), g = E(r) t:
g'(T) = (1/2) arccos(1 / upsilon(r)), r = T / (pi delta)^2, by book Lemma 15.21, and
f2'/f2 = 1/(2T) for T below (2 pi delta)^2, 0 above. Cases as corrected in the header. -/
noncomputable def rateInv (δ T : ℝ) : ℝ :=
  arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0

/-- The rate R = g'(T) - f2'(T)/f2(T) of book Lemma 16.12 for the first integral of Lemma 16.14,
page 438, at c = 0, f2 = min(1, sqrt t / (2 pi abs delta)) log(q t / 2 pi): `rateInv` minus
1 / (T log(q T / 2 pi)). -/
noncomputable def rateMain (q δ T : ℝ) : ℝ :=
  rateInv δ T - 1 / (T * log (q * T / (2 * π)))

/-- LEAF: book Part IV, Lemma 16.14, pages 437 to 439, at c = 0 and c0 = 5.6, in the sharp form
that Lemma 16.12 gives before the rates are rounded: the integral of phi against the density
log(q t / 2 pi) / 2 pi + 1/(4t) over (T, oo) is at most
phi(T) (log(q T / 2 pi) / (2 pi R) + 1 / (4 T R1)). HARD.
Route: Lemma 16.12 with f1 = sqrt(2 pi)(1 + c0/t), then with f1 divided by t; log f2 concave;
g convex by book Lemma 15.23. Numerics: left over right between 0.975 and 1 on 7245 points,
the bound is sharp as T grows; six points rechecked with 40 digits, largest 0.99999992. -/
theorem bookEnv_integral_le (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
  sorry

/-- PROVED. P0014 page 41, display 4.36, from below: the exponential tail integral of display
4.35 is at least e^(-0.1598 T) log(q T / 2 pi) / (2 pi 0.1598), for T >= 100. The density is at
least log(q T / 2 pi) / 2 pi on (T, oo), and the integral of e^(-0.1598 t) over (T, oo) is
e^(-0.1598 T) / 0.1598, Mathlib `integral_exp_mul_Ioi`. -/
theorem expTail_lower (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  have hD : ∀ t, T ≤ t →
      1 / (2 * π) * log (q * T / (2 * π)) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : 1 / (2 * π) * log (q * T / (2 * π)) ≤ 1 / (2 * π) * log (q * t / (2 * π)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    unfold TailIntegral123.countDensity
    linarith
  have hi := integrableOn_exp_mul_Ioi (a := -0.1598) (by norm_num) T
  have hm := setIntegral_mono_on (hi.mul_const (1 / (2 * π) * log (q * T / (2 * π)))) h0
    measurableSet_Ioi (fun t ht => mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le)
  rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num) T] at hm
  unfold TailIntegral123.expTailIntegral
  refine le_trans (le_of_eq ?_) hm
  ring

/-- PROVED. Transplanted from `S16GaussTail.hasDerivAt_K` (a later pass in the same folder, which
imports this file, so it cannot be imported here): the antiderivative of the Gaussian integrand,
-K(t) with K(t) = - e^(-a t^2) (1/(2 a t) - 1/(4 a^2 t^3)), has derivative
e^(-a x^2) (1 - 3/(4 a^2 x^4)) at x above 0. The function is written out as a lambda, since a new
`def` is not allowed here. -/
private theorem hasDerivAt_gaussTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x := by
  have h1 := ((hasDerivAt_pow 2 x).const_mul (-a)).exp
  have h2 := ((hasDerivAt_id' x).const_mul (2 * a)).inv (by positivity)
  have h3 := ((hasDerivAt_pow 3 x).const_mul (4 * a ^ 2)).inv (by positivity)
  have h := (h1.mul (h2.sub h3)).neg
  show HasDerivAt (fun t => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹))) _ x
  refine HasDerivAt.congr_deriv h ?_
  have hx' := hx.ne'
  have ha' := ha.ne'
  simp only [Pi.sub_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp
  ring

/-- PROVED. Transplanted from `S16GaussTail.K_tendsto`: the antiderivative above tends to 0. -/
private theorem tendsto_gaussTail {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun t : ℝ => a * t ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
  have hneg : Filter.Tendsto (fun t : ℝ => -(a * t ^ 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsq
  have h1 : Filter.Tendsto (fun t : ℝ => exp (-a * t ^ 2)) Filter.atTop (nhds 0) := by
    have e : (fun t : ℝ => exp (-a * t ^ 2)) = fun t => exp (-(a * t ^ 2)) := by
      funext t
      congr 1
      ring
    rw [e]
    exact tendsto_exp_atBot.comp hneg
  have h2a : Filter.Tendsto (fun t : ℝ => (2 * a * t)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
  have h2b : Filter.Tendsto (fun t : ℝ => (4 * a ^ 2 * t ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero
      ((Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity))
  have h := (h1.mul (h2a.sub h2b)).neg
  have h0 : -((0 : ℝ) * (0 - 0)) = 0 := by norm_num
  rw [h0] at h
  exact h

/-- PROVED. Transplanted from `S16GaussTail.gauss_tail_lower`: for a above 0, T above 0 and a T^2
at least 1, the integral of e^(-a t^2) over (T, oo) is at least
e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T), by one integration by parts. -/
private theorem gauss_tail_lower {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (haT : 1 ≤ a * T ^ 2) :
    exp (-a * T ^ 2) * ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T)) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
  have hpos : ∀ x ∈ Set.Ioi T,
      0 ≤ exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4)) := by
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have hTx : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt hx) 2
    have hax : 1 ≤ a * x ^ 2 := haT.trans (mul_le_mul_of_nonneg_left hTx ha.le)
    have hsq : 1 ≤ (a * x ^ 2) ^ 2 := one_le_pow₀ hax
    have h4 : 3 / (4 * a ^ 2 * x ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hcont : ContinuousWithinAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (Set.Ici T) T :=
    (hasDerivAt_gaussTail ha hT).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x :=
    fun x hx => hasDerivAt_gaussTail ha (hT.trans hx)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hle : (∫ x in Set.Ioi T, exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
    apply setIntegral_mono_on hi hg measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have h3 : 0 ≤ 3 / (4 * a ^ 2 * x ^ 4) := by positivity
    have he := exp_pos (-a * x ^ 2)
    nlinarith
  rw [hint] at hle
  refine le_trans (le_of_eq ?_) hle
  have hT' := hT.ne'
  have ha' := ha.ne'
  field_simp
  ring

/-- LEAF: P0014 page 42, display 4.40, from below: with a = 0.1065 / (pi delta)^2, the Gaussian
tail integral is at least e^(-a T^2) log(q T / 2 pi) / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T).
MEDIUM. Route: the density is at least log(q T / 2 pi) / 2 pi, and the integral of e^(-a t^2)
over (T, oo) is at least e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T) by one integration by parts.
Numerics: left over right at most 0.99993. -/
theorem gaussTail_lower (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  set a : ℝ := 0.1065 / (π * δ) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have haT : 1 ≤ a * T ^ 2 := by
    have h16 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
    have e16 : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have hpi : (9 : ℝ) ≤ π ^ 2 := by
      have := pi_gt_three
      nlinarith
    have h1 : (π * δ) ^ 2 ≤ 0.1065 * T ^ 2 := by nlinarith
    rw [ha_def, div_mul_eq_mul_div, le_div_iff₀ hpd]
    linarith
  have hm0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by
    have h1 : (1 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_le_four
      nlinarith
    exact div_nonneg (log_nonneg h1) (by positivity)
  have hD : ∀ t, T ≤ t →
      log (q * T / (2 * π)) / (2 * π) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : log (q * T / (2 * π)) ≤ log (q * t / (2 * π)) := by
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    have e : log (q * t / (2 * π)) / (2 * π) = 1 / (2 * π) * log (q * t / (2 * π)) := by ring
    have hdiv : log (q * T / (2 * π)) / (2 * π) ≤ log (q * t / (2 * π)) / (2 * π) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    unfold TailIntegral123.countDensity
    linarith
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hδI := (Prep1121TailRepair.integrable_env_mul δ hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hgD : IntegrableOn (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
      TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have := hδI.sub h0
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Prep1121TailRepair.tailEnv, hδ, ite_false, ite_true]
    ring
  have hexp : ∀ t : ℝ, exp (-0.1065 * (t / (π * |δ|)) ^ 2) = exp (-a * t ^ 2) := by
    intro t
    congr 1
    rw [ha_def, div_pow, mul_pow, sq_abs, mul_pow]
    ring
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hmono : (∫ t in Set.Ioi T, exp (-a * t ^ 2) * (log (q * T / (2 * π)) / (2 * π))) ≤
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    apply setIntegral_mono_on (hg.mul_const _) hgD measurableSet_Ioi
    intro t ht
    rw [hexp t]
    exact mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le
  rw [integral_mul_const] at hmono
  have hG := gauss_tail_lower ha hT0 haT
  unfold TailIntegral123.gaussianTailIntegral
  rw [if_neg hδ]
  refine le_trans ?_ hmono
  have hstep := mul_le_mul_of_nonneg_right hG hm0
  refine le_trans (le_of_eq ?_) hstep
  ring

/-- LEAF: the scalar inequality behind P0014 Lemma 4.5, page 41, for q >= 3, between closed
forms only: phi(T) (L / (2 pi R) + 1 / (4 T R1) + 2 (0.15 log(q T) + 3.389)) is at most
4.226 - 10^(-6) times the lower bound of expTail plus 4.226 times that of gaussTail. HARD.
No integrals, no zeros. Numerics: left over right at most 0.964, at q = 3, delta 2.92,
T 115.3, r 1.37; scan delta 0.001 to 10^5, T up to 100 times its floor, q up to 10^12. -/
theorem large_scalar (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  sorry

/-- LEAF: the scalar inequality behind P0014 Lemma 4.5, page 41, for q = 1, with the boundary
term 2 phi(T) (0.17 log T + 2) of the count of Trudgian 2012. HARD. No integrals, no zeros.
Numerics: left over right at most 0.895, at delta 2.92, T 115.3. -/
theorem large_scalar_zeta (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    bookEnv δ T * (log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π * rateMain ((1 : ℕ) : ℝ) δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * (0.17 * log T + 2) ≤
      (4.226 - 1 / 10 ^ 6) *
          (exp (-0.1598 * T) * log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) *
          (log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  sorry

/-- PROVED from the LEAFs `bookEnv_integral_le`, `gaussTail_lower` and `large_scalar`, with
the proved `expTail_lower` and `S16SmallBound.smallBound_le_expTail`. The exact statement of
the HARD LEAF `S16LargeSide.large_budget_numeric`. -/
theorem large_budget_numeric_S16 (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  haveI : NeZero q := ⟨by omega⟩
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le q δ T hδ hT
  have h2 := expTail_lower q T hT100
  have h3 := gaussTail_lower q δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail q δ T hT
  have h5 := large_scalar q hq δ T hδ hT
  linarith

/-- Match check: the assembly has exactly the type of the HARD LEAF it splits. -/
example : type_of% @S16LargeSide.large_budget_numeric =
    type_of% @large_budget_numeric_S16 := rfl

/-- PROVED from the LEAFs `bookEnv_integral_le`, `gaussTail_lower` and `large_scalar_zeta`,
with the proved `expTail_lower` and `S16SmallBound.smallBound_le_expTail`. The exact statement
of the HARD LEAF `S16LargeSide.large_budget_numeric_zeta`. -/
theorem large_budget_numeric_zeta_S16 (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) ≤
      4.226 * (TailIntegral123.expTailIntegral ((1 : ℕ) : ℝ) T +
        TailIntegral123.gaussianTailIntegral ((1 : ℕ) : ℝ) δ T) - smallBound 1 δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le 1 δ T hδ hT
  have h2 := expTail_lower 1 T hT100
  have h3 := gaussTail_lower 1 δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail 1 δ T hT
  have h5 := large_scalar_zeta δ T hδ hT
  linarith

/-- Match check: the assembly has exactly the type of the HARD LEAF it splits. -/
example : type_of% @S16LargeSide.large_budget_numeric_zeta =
    type_of% @large_budget_numeric_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16LargeNumeric

#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.gaussTail_lower
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.expTail_lower
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.large_budget_numeric_S16
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.large_budget_numeric_zeta_S16
