import LeanLab.HelfgottMajor.S11TailFinal
import LeanLab.HelfgottMajor.S16MainNamed

/-!
Route burst S16, FABLE RESET BURST fable-20261129, tag frontier-large-side.
P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4. Hypothesis forms of the
S11 tail assembly, P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, and with them Theorem 1.1,
page 3, as an implication with NO sorry in its closure from two explicit hypotheses:
- `hB`, BookZeroCount, the cited zero count, book display 3.95, Trudgian 2015 Theorem 1;
- `hL`, of the type of the HARD LEAF `S11TailSplit.large_side_mass_le`, the large half plane
  of the tail of P0014 Lemma 4.5.

The S11 files reach the count through the sorry declaration `ZeroCount1623.book_zero_count`.
A Lean dependency scan of `S11TailFinal.tail_mass_of_corollary_S11c` finds three S11 or
Gaussian123Base declarations that depend on it: `S11TailSmallProofs.lemma_4_3_small_env_proved`,
`S11TailFinal.small_side_mass_le_final` and `SplitGaussian123.tail_mass_summable_of_corollary`.
The first two are copied here from the carried S11 files of branch
claude/HelfgottMajor-S11-tail-final-p4 with the hypothesis `hB` in place of the sorry
declaration and no other change; the third has the hypothesis form
`MainTail123.tail_mass_summable_of_book` on main already. Existing files cannot be edited.
No sorry, no new definition.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TailNamed
open Real MeasureTheory Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailSmallLayer LeanLab.HelfgottMajor.S11TailSmallProofs

/-- P0014 Lemma 4.3, page 38, for the majorant of display 3.3, both half planes, boundary term
kept: the statement of the MEDIUM LEAF `S11TailSplit.lemma_4_3_small_env` under the explicit
hypothesis BookZeroCount. Copy of `S11TailSmallProofs.lemma_4_3_small_env_proved` with `hB` as
an argument. -/
theorem lemma_4_3_small_env_of_book (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  set U : ℝ → ℝ := fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) with hUdef
  obtain ⟨hgint, -⟩ := S11TailSmallProofs.smallEnv_eq_integral δ hT1
  obtain ⟨hgU, hint⟩ := S11TailSmallProofs.small_ibp q δ hT1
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
    rw [(S11TailSmallProofs.smallEnv_eq_integral δ h1).2]
  have hfun : (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        (ZeroCount1623.mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t :=
    funext hpt
  have hdens := S11TailSmallProofs.small_density_le q δ hT1
  refine ⟨hfun ▸ hsum, ?_⟩
  rw [hfun]
  refine hle.trans ?_
  rw [hint]
  unfold smallBound
  linarith

/-- P0014 page 41, the small half plane of the tail: the statement of
`S11TailSplit.small_side_mass_le` under the explicit hypothesis BookZeroCount. Copy of
`S11TailFinal.small_side_mass_le_final` with `hB` as an argument. -/
theorem small_side_mass_le_of_book (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := lemma_4_3_small_env_of_book hB q χ hχ δ T hT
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

/-- P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, the bound half: exactly the type of the LEAF
`MainTail123.tail_mass_bound_leaf`, from `hL`, the large half plane bound of the type of the HARD
LEAF `S11TailSplit.large_side_mass_le`. The tail sum splits into its large side and its small
side as in `S11TailFinal.tail_mass_of_corollary_S11c`; the small side is proved above from the
hypothesis BookZeroCount. -/
theorem tail_mass_bound_of_large_side
    (hL : type_of% @S11TailSplit.large_side_mass_le) :
    type_of% @MainTail123.tail_mass_bound_leaf := by
  intro hB q _ χ hχ δ T hT hzeros hcor
  have hs := MainTail123.tail_mass_summable_of_book hB q χ hχ δ T hT hcor
  have h1 := hL q χ hχ δ T hT hzeros hcor
  have h2 := small_side_mass_le_of_book hB q χ hχ δ T hT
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

/-- P0014 Theorem 1.1, page 3, proof on pages 56 and 57, in the lab form `Decomp123.Theorem11`,
CONDITIONAL ON exactly two explicit hypotheses: `hB`, the cited zero count BookZeroCount, book
page 431 display 16.21, and `hL`, the large half plane of the tail of P0014 Lemma 4.5, page 41,
of the type of the HARD LEAF `S11TailSplit.large_side_mass_le`. No sorry in the closure. -/
theorem theorem_1_1_of_book_and_large_side
    (hB : MainHyps123.BookZeroCount)
    (hL : type_of% @S11TailSplit.large_side_mass_le) :
    Decomp123.Theorem11 :=
  S16MainNamed.theorem_1_1_of_book_and_tail hB (tail_mass_bound_of_large_side hL)

end LeanLab.HelfgottMajor.S16TailNamed

#print axioms LeanLab.HelfgottMajor.S16TailNamed.lemma_4_3_small_env_of_book
#print axioms LeanLab.HelfgottMajor.S16TailNamed.small_side_mass_le_of_book
#print axioms LeanLab.HelfgottMajor.S16TailNamed.tail_mass_bound_of_large_side
#print axioms LeanLab.HelfgottMajor.S16TailNamed.theorem_1_1_of_book_and_large_side
