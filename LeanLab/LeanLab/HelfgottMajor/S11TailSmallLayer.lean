import LeanLab.HelfgottMajor.S11TailSplit
import LeanLab.HelfgottMajor.Prep1121TailRepair

/-!
S11 fourth pass on the tail unit, built on S11TailSplit. A second, zero free split of the MEDIUM
LEAF `S11TailSplit.lemma_4_3_small_env`, P0014 Lemma 4.3, page 38, displays 4.26 to 4.28, for
the decreasing majorant `smallEnv` of display 3.3, both half planes, boundary term kept.

It follows the proof of Lemma 4.3 on page 38 exactly as `Prep1121TailRepair` does for the
majorant of display 4.34: the Stieltjes step is the PROVED `Prep1121TailRepair.layer_cake_le`,
the count increment is the PROVED `Prep1121TailRepair.count_increment_le`, CONDITIONAL ON the
cited count `ZeroCount1623.book_zero_count`, and what remains is elementary calculus on
`smallEnv` alone, with no zeros and no characters:

* LEAF `smallEnv_eq_integral`, MEDIUM: f(a) is the integral of - f' over (a, oo), a at least 1.
* LEAF `small_ibp`, MEDIUM: the integration by parts of display 4.28 against M and E.
* LEAF `small_density_le`, EASY: M' + E' is at most countDensity under the integral.
* PROVED `smallEnvDeriv_nonneg`: - f' is nonnegative for t at least 1, so f decreases.
* PROVED `lemma_4_3_small_env_layer`, the exact statement of `lemma_4_3_small_env`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailSmallLayer
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- Minus the derivative of `S11TailSplit.smallEnv`, the weight - f' of displays 4.27 and 4.28,
P0014 page 38, for f the majorant of display 3.3, page 10. For t above 0,
smallEnv δ t = e^(π/2)/2 (sqrt t + 2 π^(3/2) |δ|) e^(- π t / 4). -/
noncomputable def smallEnvDeriv (δ t : ℝ) : ℝ :=
  exp (π / 2) / 2 * (π / 4 * (sqrt t + 2 * π ^ ((3 : ℝ) / 2) * |δ|) - 1 / (2 * sqrt t)) *
    exp (-(π / 4) * t)

/-- PROVED. P0014 page 38, the hypothesis of Lemma 4.3 that f decreases: - f' is nonnegative
for t at least 1, since π/4 times sqrt t is at least π/4, above 1/2. -/
theorem smallEnvDeriv_nonneg (δ : ℝ) {t : ℝ} (ht : 1 ≤ t) : 0 ≤ smallEnvDeriv δ t := by
  unfold smallEnvDeriv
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

/-- LEAF: P0014 page 38, proof of Lemma 4.3, the first display: f(a) = ∫_a^∞ - f'(t) dt for the
majorant f = smallEnv δ of display 3.3, at a at least 1, with - f' integrable there. The
analogue of `Prep1121TailRepair.tailEnv_eq_integral`: HasDerivAt of - smallEnv is
smallEnvDeriv for t above 0, and smallEnv tends to 0 at infinity. MEDIUM. -/
theorem smallEnv_eq_integral (δ : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (smallEnvDeriv δ) (Set.Ioi a) ∧
      smallEnv δ a = ∫ t in Set.Ioi a, smallEnvDeriv δ t := by
  sorry

/-- LEAF: P0014 page 38, displays 4.27 and 4.28, the integration by parts against the count:
with M = bookMain, E = bookError and U(t) = 2 (M(t) - M(T)) + 2 (E(t) + E(T)), the bound of
`Prep1121TailRepair.count_increment_le`, the integral of - f' U over (T, ∞) is
2 ∫ f M' + 2 ∫ f E' + 4 f(T) E(T), with M' = mainDensity and E' = 0.15/t, and - f' U is
integrable. The analogue of `Prep1121TailRepair.ibp_main` and `ibp_error`. MEDIUM. -/
theorem small_ibp (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => smallEnvDeriv δ t *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, smallEnvDeriv δ t *
      (2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T))) =
      2 * (∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t) +
        2 * (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) +
          4 * (smallEnv δ T * ZeroCount1623.bookError q T) := by
  sorry

/-- LEAF: P0014 page 38, the step after display 4.28: M'(t) + E'(t) = log(q t / 2π) / 2π
+ 0.15/t is at most countDensity q t = log(q t / 2π) / 2π + 1/(4t), integrated against
f = smallEnv δ over (T, ∞), T at least 1. The analogue of
`Prep1121TailRepair.density_integral_le`. EASY. -/
theorem small_density_le (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in Set.Ioi T, smallEnv δ t * Prep1121TailRepair.mainDensity q t) +
        (∫ t in Set.Ioi T, smallEnv δ t * (0.15 / t)) ≤
      ∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t := by
  sorry

/-- PROVED CONDITIONAL ON the three LEAFs above and on ZeroCount1623.book_zero_count through
`Prep1121TailRepair.count_increment_le`. The exact statement of
`S11TailSplit.lemma_4_3_small_env`: P0014 Lemma 4.3, page 38, for the majorant of display 3.3,
both half planes, boundary term kept, by the Stieltjes step `layer_cake_le`. -/
theorem lemma_4_3_small_env_layer (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  have hB : MainHyps123.BookZeroCount := fun _ _ χ' hχ' _ hT' =>
    ZeroCount1623.book_zero_count χ' hχ' hT'
  set U : ℝ → ℝ := fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgint, -⟩ := smallEnv_eq_integral δ hT1
  obtain ⟨hgU, hint⟩ := small_ibp q δ hT1
  have hU : ∀ t, T < t →
      Prep1121TailRepair.twoSidedCount χ t - Prep1121TailRepair.twoSidedCount χ T ≤ U t :=
    fun t ht => Prep1121TailRepair.count_increment_le hB χ hχ hT1 ht.le
  obtain ⟨hsum, hle⟩ := Prep1121TailRepair.layer_cake_le χ T (smallEnvDeriv δ) U
    (fun t ht => smallEnvDeriv_nonneg δ (hT1.trans ht.le)) hgint hU hgU
  have hpt : ∀ ρ : TailIdx χ T,
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| =
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t := by
    intro ρ
    have h1 : (1 : ℝ) ≤ |ρ.val.im| := by linarith [ρ.property.2.2.2]
    rw [(smallEnv_eq_integral δ h1).2]
  have hfun : (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t :=
    funext hpt
  have hdens := small_density_le q δ hT1
  refine ⟨hfun ▸ hsum, ?_⟩
  rw [hfun]
  refine hle.trans ?_
  rw [hint]
  unfold smallBound
  linarith

/-- Match check: the assembly has exactly the type of the LEAF it splits. -/
example : type_of% @lemma_4_3_small_env = type_of% @lemma_4_3_small_env_layer := rfl

end LeanLab.HelfgottMajor.S11TailSmallLayer

#print axioms LeanLab.HelfgottMajor.S11TailSmallLayer.smallEnvDeriv_nonneg
#print axioms LeanLab.HelfgottMajor.S11TailSmallLayer.lemma_4_3_small_env_layer
