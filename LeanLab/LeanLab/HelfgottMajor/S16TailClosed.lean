import LeanLab.HelfgottMajor.S16TailFinal
import LeanLab.HelfgottMajor.S16GaussTail

/-!
S16 last wiring of the large side of the tail, on a branch that joins
claude/HelfgottMajor-S16-large-final-p8 and claude/HelfgottMajor-S16-large-gauss-p8.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35.

Wiring only, no new sorry and no new definition: the assemblies of S16LargeNumeric and
S16TailFinal are repeated with the MEDIUM LEAF `S16LargeNumeric.gaussTail_lower` replaced by
the proved `S16GaussTail.gaussTail_lower_proved`. The sealed
`SplitGaussian123.tail_mass_of_corollary` now rests on these 9 open LEAFs only:

* `S16LargeSide.book_theorem_15_1`, HARD, book Theorem 15.1, display 15.1;
* `S16OneSided.abel_antitone_le`, MEDIUM, the partial summation on finite sums;
* `S16OneSided.up_count_le`, MEDIUM, and `S16OneSided.up_count_le_zeta`, MEDIUM, the counts;
* `S16LargeCount.bookEnv_antitone`, MEDIUM, and `S16LargeCount.bookEnv_integrable`, MEDIUM;
* `S16LargeNumeric.bookEnv_integral_le`, HARD, book Lemma 16.12 as applied in Lemma 16.14;
* `S16LargeNumeric.large_scalar`, HARD, and `S16LargeNumeric.large_scalar_zeta`, HARD;
* and the cited count `ZeroCount1623.book_zero_count`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TailClosed
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.S16LargeCount LeanLab.HelfgottMajor.S16LargeNumeric

/-- PROVED CONDITIONAL ON the LEAFs `S16LargeNumeric.bookEnv_integral_le` and
`S16LargeNumeric.large_scalar`. The statement of the HARD LEAF
`S16LargeSide.large_budget_numeric`, with the Gaussian tail from below now proved. -/
theorem large_budget_numeric_closed (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  haveI : NeZero q := ⟨by omega⟩
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le q δ T hδ hT
  have h2 := expTail_lower q T hT100
  have h3 := S16GaussTail.gaussTail_lower_proved q δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail q δ T hT
  have h5 := large_scalar q hq δ T hδ hT
  linarith

/-- Match check against the HARD LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.large_budget_numeric =
    type_of% @large_budget_numeric_closed := rfl

/-- PROVED CONDITIONAL ON the LEAFs `S16LargeNumeric.bookEnv_integral_le` and
`S16LargeNumeric.large_scalar_zeta`. The statement of the HARD LEAF
`S16LargeSide.large_budget_numeric_zeta`. -/
theorem large_budget_numeric_zeta_closed (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) ≤
      4.226 * (TailIntegral123.expTailIntegral ((1 : ℕ) : ℝ) T +
        TailIntegral123.gaussianTailIntegral ((1 : ℕ) : ℝ) δ T) - smallBound 1 δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le 1 δ T hδ hT
  have h2 := expTail_lower 1 T hT100
  have h3 := S16GaussTail.gaussTail_lower_proved 1 δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail 1 δ T hT
  have h5 := large_scalar_zeta δ T hδ hT
  linarith

/-- Match check against the HARD LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.large_budget_numeric_zeta =
    type_of% @large_budget_numeric_zeta_closed := rfl

/-- PROVED CONDITIONAL ON the 9 open LEAFs listed in the header. The statement of the HARD LEAF
`S11TailSplit.large_side_mass_le`: P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, on the
large half plane. -/
theorem large_side_mass_le_closed (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
    have h := S16SmallBound.small_bound_zero_shift_proved q T hT100
    have hg : TailIntegral123.gaussianTailIntegral (q : ℝ) 0 T = 0 := by
      unfold TailIntegral123.gaussianTailIntegral
      rw [if_pos rfl]
    rw [hg]
    linarith
  · have hq : q = 1 ∨ q = 2 ∨ 3 ≤ q := by
      have := NeZero.pos q
      omega
    rcases hq with rfl | rfl | hq3
    · obtain ⟨hs, hb⟩ := S16TailFinal.lemma_16_9_large_side_zeta_final χ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := large_budget_numeric_zeta_closed δ T hδ hT
      exact h1.trans (hb.trans h2)
    · exact absurd hχ (not_primitive_mod_two χ)
    · obtain ⟨hs, hb⟩ := S16TailFinal.lemma_16_9_large_side_final q χ hχ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := large_budget_numeric_closed q hq3 δ T hδ hT
      exact h1.trans (hb.trans h2)

/-- Match check against the HARD LEAF of S11TailSplit. -/
example : type_of% @S11TailSplit.large_side_mass_le = type_of% @large_side_mass_le_closed := rfl

/-- PROVED CONDITIONAL ON the 9 open LEAFs listed in the header and on
ZeroCount1623.book_zero_count: the sealed statement of P0014 Lemma 4.5, displays 4.33 to 4.35,
`SplitGaussian123.tail_mass_of_corollary`. -/
theorem tail_mass_of_corollary_closed (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := large_side_mass_le_closed q χ hχ δ T hT hzeros hcor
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

/-- Match check: the assembly has exactly the type of the sealed statement. -/
example : type_of% @SplitGaussian123.tail_mass_of_corollary =
    type_of% @tail_mass_of_corollary_closed := rfl

end LeanLab.HelfgottMajor.S16TailClosed

#print axioms LeanLab.HelfgottMajor.S16TailClosed.large_budget_numeric_closed
#print axioms LeanLab.HelfgottMajor.S16TailClosed.large_budget_numeric_zeta_closed
#print axioms LeanLab.HelfgottMajor.S16TailClosed.large_side_mass_le_closed
#print axioms LeanLab.HelfgottMajor.S16TailClosed.tail_mass_of_corollary_closed
