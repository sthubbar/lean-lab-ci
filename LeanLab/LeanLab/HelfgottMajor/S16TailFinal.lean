import LeanLab.HelfgottMajor.S16OneSided
import LeanLab.HelfgottMajor.S16LargeNumeric

/-!
S16 final wiring of the large side of the tail, on a branch that joins
claude/HelfgottMajor-S16-large-abel-p7 and claude/HelfgottMajor-S16-large-numeric-p7.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35, by the route of S16LargeSide: Theorem 15.1 and Lemma 16.9 of the book,
Part IV draft of 2020-04-01, with the boundary term of the partial summation kept.

Wiring only, no new sorry and no new definition. The four theorems below repeat the assemblies
of S16LargeCount and S16LargeSide with every split LEAF replaced by its proved twin, so the
sealed `SplitGaussian123.tail_mass_of_corollary` now rests on these open LEAFs only:

* `S16LargeSide.book_theorem_15_1`, HARD, book Theorem 15.1, display 15.1;
* `S16OneSided.abel_antitone_le`, MEDIUM, the partial summation on finite sums;
* `S16OneSided.up_count_le`, MEDIUM, and `S16OneSided.up_count_le_zeta`, MEDIUM, the counts;
* `S16LargeCount.bookEnv_antitone`, MEDIUM, and `S16LargeCount.bookEnv_integrable`, MEDIUM;
* `S16LargeNumeric.bookEnv_integral_le`, HARD, book Lemma 16.12 as applied in Lemma 16.14;
* `S16LargeNumeric.gaussTail_lower`, MEDIUM;
* `S16LargeNumeric.large_scalar`, HARD, and `S16LargeNumeric.large_scalar_zeta`, HARD;
* and the cited count `ZeroCount1623.book_zero_count`, through the proved small half plane
  `S11TailFinal.small_side_mass_le_final` and the proved summability.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TailFinal
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.S16LargeCount

/-- PROVED CONDITIONAL ON the LEAFs `S16OneSided.abel_antitone_le`, `S16OneSided.up_count_le`,
`S16LargeCount.bookEnv_antitone`, `S16LargeCount.bookEnv_integrable`. The statement of
`S16LargeSide.lemma_16_9_large_side`: book Lemma 16.9, page 431, on the large half plane. -/
theorem lemma_16_9_large_side_final (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have hcond : max (4 * π * |δ|) 40 ≤ T := max_le (by nlinarith) (by linarith)
  have hχ' : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  have hanti := bookEnv_antitone δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := bookEnv_integrable q δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := S16OneSided.lemma_16_9_one_sided_S16 χ hχ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := S16OneSided.lemma_16_9_one_sided_S16 χ⁻¹ hχ' hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check against the LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side =
    type_of% @lemma_16_9_large_side_final := rfl

/-- PROVED CONDITIONAL ON the LEAFs `S16OneSided.abel_antitone_le`,
`S16OneSided.up_count_le_zeta`, `S16LargeCount.bookEnv_antitone`,
`S16LargeCount.bookEnv_integrable`. The statement of
`S16LargeSide.lemma_16_9_large_side_zeta`: book Lemma 16.9 on the large half plane, q = 1. -/
theorem lemma_16_9_large_side_zeta_final (χ : DirichletCharacter ℂ 1)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have hcond : max (4 * π * |δ|) 40 ≤ T := max_le (by nlinarith) (by linarith)
  have hanti := bookEnv_antitone δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := bookEnv_integrable 1 δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := S16OneSided.lemma_16_9_one_sided_zeta_S16 χ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := S16OneSided.lemma_16_9_one_sided_zeta_S16 χ⁻¹ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check against the LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side_zeta =
    type_of% @lemma_16_9_large_side_zeta_final := rfl

/-- PROVED CONDITIONAL ON the open LEAFs listed in the header. The statement of the HARD LEAF
`S11TailSplit.large_side_mass_le`: P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, on the
large half plane. The small side allowance at delta = 0 is the proved
`S16SmallBound.small_bound_zero_shift_proved`. -/
theorem large_side_mass_le_final (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side_zeta_final χ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := S16LargeNumeric.large_budget_numeric_zeta_S16 δ T hδ hT
      exact h1.trans (hb.trans h2)
    · exact absurd hχ (not_primitive_mod_two χ)
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side_final q χ hχ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := S16LargeNumeric.large_budget_numeric_S16 q hq3 δ T hδ hT
      exact h1.trans (hb.trans h2)

/-- Match check against the HARD LEAF of S11TailSplit. -/
example : type_of% @S11TailSplit.large_side_mass_le = type_of% @large_side_mass_le_final := rfl

/-- PROVED CONDITIONAL ON the open LEAFs listed in the header and on
ZeroCount1623.book_zero_count: the sealed statement of P0014 Lemma 4.5, displays 4.33 to 4.35,
`SplitGaussian123.tail_mass_of_corollary`. -/
theorem tail_mass_of_corollary_final (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := large_side_mass_le_final q χ hχ δ T hT hzeros hcor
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
    type_of% @tail_mass_of_corollary_final := rfl

end LeanLab.HelfgottMajor.S16TailFinal

#print axioms LeanLab.HelfgottMajor.S16TailFinal.lemma_16_9_large_side_final
#print axioms LeanLab.HelfgottMajor.S16TailFinal.lemma_16_9_large_side_zeta_final
#print axioms LeanLab.HelfgottMajor.S16TailFinal.large_side_mass_le_final
#print axioms LeanLab.HelfgottMajor.S16TailFinal.tail_mass_of_corollary_final
