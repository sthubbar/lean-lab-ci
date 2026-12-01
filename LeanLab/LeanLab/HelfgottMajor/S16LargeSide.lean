import LeanLab.HelfgottMajor.S11TailFinal

/-!
S16 large side unit, split of the HARD LEAF `S11TailSplit.large_side_mass_le`, the large half
plane of P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5,
page 41, displays 4.33 to 4.35.

WHY A NEW ROUTE. The printed proof sums the envelope 4.226 f of display 4.34 by Lemma 4.3,
page 38, whose decreasing clause drops the boundary term 2 f(y) g(y) of the partial summation.
The book, Part IV draft of 2020-04-01, Lemma 16.9 page 431, has the same slip. With the boundary
term kept, the envelope of Corollary 3.2 overshoots the sealed budget by a factor up to 3.5, and
display 3.1 of Theorem 3.1 by up to 1.67, see notes/fable-20261129/HelfgottMajor-S16-large-side.md.
The route here uses the sharp pointwise bound of the book, Theorem 15.1, display 15.1, page 380,
whose constant is sqrt(2 pi) min(1, sqrt t / (2 pi abs delta)) in place of 4.226, and it keeps
the boundary term. Then the sealed budget holds with margin for every primitive character:
the left side is at most 0.946 of the right side for q at least 3 with the book count, and at
most 0.875 for q = 1 with the count of Trudgian 2012; there is no primitive character mod 2.
For q = 1 the book count alone is NOT enough: ratio 1.18 at delta 2.93, T 115.8.

Split, with phi = `bookEnv` the function of the book, display 16.34 at c0 = 5.6:
* LEAF `book_theorem_15_1`, HARD: Theorem 15.1, display 15.1, sigma in [0, 1], verbatim.
* LEAF `lemma_16_9_large_side`, MEDIUM: Lemma 16.9 on one half plane for phi, boundary term
  kept, against the book count ZeroCount1623.book_zero_count.
* LEAF `lemma_16_9_large_side_zeta`, MEDIUM: the same for q = 1 against the count of the book,
  display 3.62 with the first line of 3.63, Trudgian 2012.
* LEAF `large_budget_numeric`, HARD: the numeric comparison with the sealed budget, q at least 3.
* LEAF `large_budget_numeric_zeta`, HARD: the same for q = 1.
* LEAF `small_bound_zero_shift`, EASY: at delta = 0 the small side allowance fits the budget.
* PROVED `bookEnv_ge`, `large_side_pointwise`, `large_mass_le_env_sum`, `not_primitive_mod_two`.
* PROVED `large_side_mass_le_S16`, the statement of `S11TailSplit.large_side_mass_le` verbatim,
  rfl check, and `tail_mass_of_corollary_S16`, the sealed tail statement, rfl check.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16LargeSide
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- The decreasing majorant of the book, Part IV, Lemma 16.14, display 16.34, page 437, at
c0 = 5.6, the constant c_sigma of Theorem 15.1 for sigma in [0, 1]:
phi(t) = (1 + 5.6/t) sqrt(2 pi) min(1, sqrt t / (2 pi abs delta)) e^(- E(r) t),
r = t / (pi delta)^2, with E the function of display 15.2, `BookE.E`. -/
noncomputable def bookEnv (δ t : ℝ) : ℝ :=
  (1 + 5.6 / t) * (sqrt (2 * π) * min 1 (sqrt t / (2 * π * |δ|))) *
    exp (-BookE.E (t / (π * δ) ^ 2) * t)

/-- LEAF: book Part IV, Theorem 15.1, display 15.1, page 380, for sigma in [0, 1]. HARD.
If delta is nonzero, sgn delta differs from sgn t and abs t >= max(4 pi abs delta, 40), then
abs F_delta(sigma + i t) <= (1 + 5.6/abs t) sqrt(2 pi) abs t^(sigma - 1/2) /
max(sqrt abs t, 2 pi abs delta)^sigma times e^(- E(r) abs t), r = abs t / (pi delta)^2.
Proof in the book: chapter 15, the saddle point method for the parabolic cylinder function.
Numerics: true norm over bound between 0.51 and 0.95 on 16 pairs, delta 0.01 to 6. -/
theorem book_theorem_15_1 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : δ ≠ 0) (hsgn : δ * s.im < 0) (ht : max (4 * π * |δ|) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (sqrt (2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (sqrt |s.im|) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  sorry

/-- LEAF: book Part IV, Lemma 16.9, page 431, display 16.20, on the large half plane, for the
decreasing function phi = `bookEnv delta` of display 16.34, boundary term 2 phi(T) g(T) KEPT.
MEDIUM. Route: zeros below -T of chi are zeros above T of chi inverse,
`S11TailLemma43.lower_to_upper`; partial summation against ZeroCount1623.bookCount, within
bookError of bookMain by ZeroCount1623.book_zero_count; bookMain' + bookError' is at most
countDensity; phi decreases for t >= T by Lemma 16.14. -/
theorem lemma_16_9_large_side (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T := by
  sorry

/-- LEAF: book Part IV, Lemma 16.9, page 431, on the large half plane for q = 1, zeta, with the
count of book Part I display 3.62 and the first line of 3.63, Trudgian 2012 Theorem 1:
N(t) = M(t) + 7/8 up to 0.17 log t + 1.998 + 5/(48 pi t) + 0.068/t^3, the LEAF
`BookZeroSplit1122.zeta_362_363_first`. MEDIUM. Boundary term kept; the error at T >= 100 is at
most 0.17 log T + 2 and its derivative at most 0.17/t, below the 1/(4t) of countDensity.
The character mod 1 is its own inverse, so both half planes use the same count. -/
theorem lemma_16_9_large_side_zeta (χ : DirichletCharacter ℂ 1)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) := by
  sorry

/-- LEAF: the numeric step of P0014 Lemma 4.5, page 41, after display 4.35, for q >= 3: the
integral of phi against the zero density plus the kept boundary term fits the sealed budget
4.226 (expTail + gaussTail) minus the small side allowance. HARD. No zeros, no characters.
Route: book Lemma 16.14, displays 16.35 and 16.36, bound the integral of phi; the budget
integrals are bounded below by their value at T over the decay rate.
Numerics: left over right at most 0.946, at q = 3, delta 2.93, T 115.8, r 1.36; scan over
delta 0.001 to 10^5, T up to 100 times its floor, q up to 10^40. -/
theorem large_budget_numeric (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  sorry

/-- LEAF: the numeric step of P0014 Lemma 4.5, page 41, after display 4.35, for q = 1, with the
boundary term of the count of Trudgian 2012, 2 phi(T) (0.17 log T + 2). HARD. No zeros.
Route as for `large_budget_numeric`. Numerics: left over right at most 0.875, at
delta 2.93, T 115.8. With the book error 0.15 log T + 3.389 in place of 0.17 log T + 2 the
ratio is 1.18 there, so the book count alone does not give q = 1. -/
theorem large_budget_numeric_zeta (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) ≤
      4.226 * (TailIntegral123.expTailIntegral ((1 : ℕ) : ℝ) T +
        TailIntegral123.gaussianTailIntegral ((1 : ℕ) : ℝ) δ T) - smallBound 1 δ T := by
  sorry

/-- LEAF: at delta = 0 the small side allowance of display 3.3, `S11TailSplit.smallBound`, fits
the budget 4.226 expTail of P0014 display 4.35, page 41, for T >= 100. EASY. No zeros.
Route: smallEnv 0 t = e^(pi/2) sqrt t e^(- pi t / 4) / 2 is below 10^(-20) e^(-0.1598 t) for
t >= 100, and expTail is at least e^(-0.1598 (T + 1)) countDensity q T, while bookError is at
most 10 countDensity. Numerics: left over right below 10^(-25) at T = 100. -/
theorem small_bound_zero_shift (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    smallBound q 0 T ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  sorry

/-- PROVED. The bound of display 15.1 of the book at any sigma <= 1 is at most `bookEnv`, its
value at sigma = 1, for t >= 100 and t >= 4 pi abs delta: with m = max(sqrt t, 2 pi abs delta)
one has m <= t, so (t/m)^sigma <= t/m, and sqrt t / m = min(1, sqrt t / (2 pi abs delta)).
This is the step from Theorem 15.1 to display 16.34 in the book, page 437. -/
theorem bookEnv_ge {δ t σ : ℝ} (hδ : δ ≠ 0) (ht : 100 ≤ t) (h4 : 4 * π * |δ| ≤ t)
    (hσ1 : σ ≤ 1) :
    (1 + 5.6 / t) * (sqrt (2 * π) * t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ) *
        exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ bookEnv δ t := by
  have ht0 : 0 < t := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hs : 0 < sqrt t := sqrt_pos.mpr ht0
  have h2 : 0 < 2 * π * |δ| := by positivity
  have hm0 : 0 < max (sqrt t) (2 * π * |δ|) := lt_max_of_lt_left hs
  have hmt : max (sqrt t) (2 * π * |δ|) ≤ t := by
    apply max_le
    · exact Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩
    · linarith
  have hA : 1 ≤ t / max (sqrt t) (2 * π * |δ|) := (one_le_div hm0).mpr hmt
  have e1 : t ^ (σ - 1 / 2) = t ^ σ / sqrt t := by
    rw [rpow_sub ht0, ← sqrt_eq_rpow]
  have e2 : t ^ σ / (max (sqrt t) (2 * π * |δ|)) ^ σ = (t / max (sqrt t) (2 * π * |δ|)) ^ σ :=
    (div_rpow ht0.le hm0.le σ).symm
  have e3 : (t / max (sqrt t) (2 * π * |δ|)) ^ σ ≤ t / max (sqrt t) (2 * π * |δ|) := by
    calc (t / max (sqrt t) (2 * π * |δ|)) ^ σ
        ≤ (t / max (sqrt t) (2 * π * |δ|)) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hA hσ1
      _ = _ := rpow_one _
  have e4 : sqrt t / max (sqrt t) (2 * π * |δ|) ≤ min 1 (sqrt t / (2 * π * |δ|)) := by
    apply le_min
    · rw [div_le_one hm0]; exact le_max_left _ _
    · exact div_le_div_of_nonneg_left hs.le h2 (le_max_right _ _)
  have e5 : t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ ≤
      sqrt t / max (sqrt t) (2 * π * |δ|) := by
    have e6 : t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ =
        (t / max (sqrt t) (2 * π * |δ|)) ^ σ / sqrt t := by
      rw [e1, ← e2]; ring
    have e7 : t / max (sqrt t) (2 * π * |δ|) / sqrt t = sqrt t / max (sqrt t) (2 * π * |δ|) := by
      rw [div_div, div_eq_div_iff (mul_pos hm0 hs).ne' hm0.ne']
      linear_combination (-(max (sqrt t) (2 * π * |δ|))) * mul_self_sqrt ht0.le
    rw [e6, ← e7]
    exact div_le_div_of_nonneg_right e3 hs.le
  have hc : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
  have key : sqrt (2 * π) * t ^ (σ - 1 / 2) / (max (sqrt t) (2 * π * |δ|)) ^ σ ≤
      sqrt (2 * π) * min 1 (sqrt t / (2 * π * |δ|)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (e5.trans e4) hc
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  unfold bookEnv
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key h1) (exp_pos _).le

/-- PROVED from the LEAF `book_theorem_15_1`: on the large side, the multiplicity weighted
Mellin norm of a zero above height T is at most its multiplicity times `bookEnv` at its
height. P0014 page 41, display 4.33, with Theorem 15.1 of the book in place of Corollary 3.2. -/
theorem large_side_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ largeSide χ δ T) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im| := by
  obtain ⟨hδ, hneg⟩ := hρ
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have h4 : 4 * π * |δ| ≤ |ρ.val.im| := by
    nlinarith [mul_pos hpd (by linarith : (0 : ℝ) < π - 1)]
  have hcond : max (4 * π * |δ|) 40 ≤ |ρ.val.im| := max_le h4 (by linarith)
  have hF := book_theorem_15_1 δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hδ hneg hcond
  have hE := bookEnv_ge (σ := ρ.val.re) hδ (by linarith : (100 : ℝ) ≤ |ρ.val.im|) h4
    ρ.property.2.2.1.le
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left (hF.trans hE) (Nat.cast_nonneg _)

/-- PROVED from `large_side_pointwise`: the large side Mellin mass is at most the large side
sum of `bookEnv`, once that sum converges. P0014 page 41, display 4.33, one sided. -/
theorem large_mass_le_env_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hs : Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ)) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
    ∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ := by
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        Set.indicator (largeSide χ δ T)
          (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ := by
    intro ρ
    by_cases hρ : ρ ∈ largeSide χ δ T
    · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ]
      exact large_side_pointwise χ δ T hT ρ hρ
    · rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ]
  have hnn : ∀ ρ : TailIdx χ T,
      0 ≤ Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
    intro ρ
    apply Set.indicator_nonneg
    intro ρ _
    unfold mellinMassTerm
    positivity
  have hsi := Summable.of_nonneg_of_le hnn hle hs
  exact hsi.tsum_le_tsum hle hs

/-- PROVED. There is no primitive Dirichlet character mod 2: the unit group of Z/2 is trivial,
so the only character is the trivial one, of conductor 1. So q = 2 never occurs in P0014
Lemma 4.5, whose characters are primitive. -/
theorem not_primitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  intro h
  have h1 : χ = 1 := by
    ext a
    have ha : a = 1 := Subsingleton.elim a 1
    rw [ha]
    simp
  rw [h1] at h
  have h2 := (DirichletCharacter.isPrimitive_def _).mp h
  rw [DirichletCharacter.conductor_one] at h2
  norm_num at h2

/-- PROVED from the six LEAFs of this file: the statement of the HARD LEAF
`S11TailSplit.large_side_mass_le`, verbatim. P0014 Lemma 4.5, page 41, displays 4.33 to 4.35,
on the large half plane, by Theorem 15.1 and Lemma 16.9 of the book with the boundary term
kept. The hypotheses hzeros and hcor are not used. -/
theorem large_side_mass_le_S16 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  by_cases hδ : δ = 0
  · have hz : ∀ ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ = 0 := by
      intro ρ
      apply Set.indicator_of_notMem
      intro h
      exact h.1 hδ
    simp only [hz, tsum_zero]
    subst hδ
    have h := small_bound_zero_shift q T hT100
    have hg : TailIntegral123.gaussianTailIntegral (q : ℝ) 0 T = 0 := by
      unfold TailIntegral123.gaussianTailIntegral
      rw [if_pos rfl]
    rw [hg]
    linarith
  · have hq : q = 1 ∨ q = 2 ∨ 3 ≤ q := by
      have := NeZero.pos q
      omega
    rcases hq with rfl | rfl | hq3
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side_zeta χ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := large_budget_numeric_zeta δ T hδ hT
      exact h1.trans (hb.trans h2)
    · exact absurd hχ (not_primitive_mod_two χ)
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side q χ hχ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := large_budget_numeric q hq3 δ T hδ hT
      exact h1.trans (hb.trans h2)

/-- Match check: the assembly has exactly the type of the HARD LEAF it splits. -/
example : type_of% @S11TailSplit.large_side_mass_le = type_of% @large_side_mass_le_S16 := rfl

/-- PROVED CONDITIONAL ON the six LEAFs of this file and on ZeroCount1623.book_zero_count:
the sealed statement of P0014 Lemma 4.5, displays 4.33 to 4.35,
`SplitGaussian123.tail_mass_of_corollary`, with `large_side_mass_le_S16` in place of the HARD
LEAF `S11TailSplit.large_side_mass_le` in `S11TailFinal.tail_mass_of_corollary_S11c`. -/
theorem tail_mass_of_corollary_S16 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := large_side_mass_le_S16 q χ hχ δ T hT hzeros hcor
  have h2 := S11TailFinal.small_side_mass_le_final q χ hχ δ T hT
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

/-- Match check: the final assembly has exactly the type of the sealed statement. -/
example : type_of% @SplitGaussian123.tail_mass_of_corollary =
    type_of% @tail_mass_of_corollary_S16 := rfl

end LeanLab.HelfgottMajor.S16LargeSide

#print axioms LeanLab.HelfgottMajor.S16LargeSide.bookEnv_ge
#print axioms LeanLab.HelfgottMajor.S16LargeSide.large_side_pointwise
#print axioms LeanLab.HelfgottMajor.S16LargeSide.large_mass_le_env_sum
#print axioms LeanLab.HelfgottMajor.S16LargeSide.not_primitive_mod_two
#print axioms LeanLab.HelfgottMajor.S16LargeSide.large_side_mass_le_S16
#print axioms LeanLab.HelfgottMajor.S16LargeSide.tail_mass_of_corollary_S16
