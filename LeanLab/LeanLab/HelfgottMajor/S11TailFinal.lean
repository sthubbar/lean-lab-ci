import LeanLab.HelfgottMajor.S11TailWire
import LeanLab.HelfgottMajor.S11TailSmallProofs

/-!
S11 final wiring of the tail unit, on a branch that joins claude/HelfgottMajor-S11-tail-split-p3
and claude/HelfgottMajor-S11-tail-layer-p3. P0014 Lemma 4.5, page 41, displays 4.33 to 4.35.
The small half plane of the tail uses `S11TailWire.small_side_pointwise_high`, display 3.3 at
height at least 100, PROVED, and `S11TailSmallProofs.lemma_4_3_small_env_proved`, Lemma 4.3 for
the majorant of display 3.3, PROVED from ZeroCount1623.book_zero_count. So the sealed
`SplitGaussian123.tail_mass_of_corollary` follows from the single HARD LEAF
`S11TailSplit.large_side_mass_le` and the cited count. No new sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailFinal
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- PROVED CONDITIONAL ON ZeroCount1623.book_zero_count only: the statement of
`S11TailSplit.small_side_mass_le`, the small half plane of the tail, P0014 page 41. -/
theorem small_side_mass_le_final (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := S11TailSmallProofs.lemma_4_3_small_env_proved q χ hχ δ T hT
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
    intro ρ
    by_cases hρ : ρ ∈ (largeSide χ δ T)ᶜ
    · rw [Set.indicator_of_mem hρ]
      exact S11TailWire.small_side_pointwise_high χ δ T hT ρ hρ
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

/-- PROVED CONDITIONAL ON the HARD LEAF `S11TailSplit.large_side_mass_le` and on
ZeroCount1623.book_zero_count: the sealed statement of P0014 Lemma 4.5, displays 4.33 to 4.35. -/
theorem tail_mass_of_corollary_S11c (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := S11TailSplit.large_side_mass_le q χ hχ δ T hT hzeros hcor
  have h2 := small_side_mass_le_final q χ hχ δ T hT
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
    type_of% @tail_mass_of_corollary_S11c := rfl

end LeanLab.HelfgottMajor.S11TailFinal

#print axioms LeanLab.HelfgottMajor.S11TailFinal.small_side_mass_le_final
#print axioms LeanLab.HelfgottMajor.S11TailFinal.tail_mass_of_corollary_S11c
