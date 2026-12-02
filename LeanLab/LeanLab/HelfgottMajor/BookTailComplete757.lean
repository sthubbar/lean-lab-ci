import LeanLab.HelfgottMajor.BookTailMass757
import LeanLab.HelfgottMajor.BookZeroLevelOne757
import LeanLab.HelfgottMajor.MainTail123

/-!
Helfgott Major arcs page 41, Lemma 4.5 and displays 4.33 to 4.35.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real MeasureTheory ZeroCount1623 BookZeroS1127
open SplitGaussian123 S11TailSplit S11TailSmallLayer

/-- Summability and the complete two sided tail bound.
CONDITIONAL ON book Theorem 15.1, display 3.95 for nontrivial conductors, and Ismail row 2. -/
theorem tail_mass_of_analytic_inputs
    (hF : type_of% @S16LargeSide.book_theorem_15_1)
    (hCount : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → 3 ≤ q → ∀ {T : ℝ}, 1 ≤ T →
      |bookCount χ T - bookMain q T| ≤ bookError q T)
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    type_of% @SplitGaussian123.tail_mass_of_corollary := by
  have hB : MainHyps123.BookZeroCount := by
    intro q _ ψ hψ t ht
    have hq : q = 1 ∨ q = 2 ∨ 3 ≤ q := by
      have := NeZero.pos q
      omega
    rcases hq with rfl | rfl | hq3
    · exact BookZeroWindow757.zeta_book_395_of_ismail ψ ht hS
    · exact absurd hψ (S16LargeSide.not_primitive_mod_two ψ)
    · exact hCount ψ hψ hq3 ht
  intro q _ χ hχ δ T hT hzeros hcor
  have hT1 : (1 : ℝ) ≤ T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  let U (t : ℝ) := 2 * (bookMain q t - bookMain q T) + 2 * (bookError q t + bookError q T)
  obtain ⟨hgint, _⟩ := S11TailSmallProofs.smallEnv_eq_integral δ hT1
  obtain ⟨hgU, hint⟩ := S11TailSmallProofs.small_ibp q δ hT1
  have hCountInc (t : ℝ) (ht : T < t) :
      Prep1121TailRepair.twoSidedCount χ t - Prep1121TailRepair.twoSidedCount χ T ≤ U t :=
    Prep1121TailRepair.count_increment_le hB χ hχ hT1 ht.le
  obtain ⟨hLayerSum, hLayerBound⟩ := Prep1121TailRepair.layer_cake_le χ T (smallEnvDeriv δ) U
    (fun t ht => smallEnvDeriv_nonneg δ (hT1.trans ht.le)) hgint hCountInc hgU
  have hLayer : (fun ρ : TailIdx χ T => (mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) =
      fun ρ : TailIdx χ T =>
        (mult χ ρ.val : ℝ) * ∫ t in Set.Ioi |ρ.val.im|, smallEnvDeriv δ t := by
    funext ρ
    have hpos : 1 ≤ |ρ.val.im| := hT1.trans ρ.property.2.2.2.le
    rw [(S11TailSmallProofs.smallEnv_eq_integral δ hpos).2]
  have hsmall :
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤ smallBound q δ T := by
    have hle (ρ : TailIdx χ T) :
        Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
          (mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
      by_cases hm : ρ ∈ (largeSide χ δ T)ᶜ
      · rw [Set.indicator_of_mem hm]
        exact S11TailWire.small_side_pointwise_high χ δ T hT ρ hm
      · rw [Set.indicator_of_notMem hm]
        exact mul_nonneg (Nat.cast_nonneg _) (smallEnv_nonneg δ (abs_nonneg _))
    have hnn (ρ : TailIdx χ T) :
        0 ≤ Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
      apply Set.indicator_nonneg
      intro x _
      unfold mellinMassTerm
      positivity
    have hs : Summable (fun ρ : TailIdx χ T => (mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) :=
      hLayer ▸ hLayerSum
    have ht := (Summable.of_nonneg_of_le hnn hle hs).tsum_le_tsum hle hs
    apply ht.trans
    rw [hLayer]
    apply hLayerBound.trans
    rw [hint]
    unfold smallBound
    linarith [S11TailSmallProofs.small_density_le q δ hT1]
  have hs := MainTail123.tail_mass_summable_of_book hB q χ hχ δ T hT hcor
  have hl := large_side_mass_of_analytic_inputs hF hCount hS q χ hχ δ T hT hzeros hcor
  refine ⟨hs, ?_⟩
  change (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤ _
  have hsplit :
      (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) =
        (∑' ρ : TailIdx χ T,
          Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) +
        (∑' ρ : TailIdx χ T,
          Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) := by
    rw [← (hs.indicator _).tsum_add (hs.indicator _)]
    apply tsum_congr
    intro ρ
    exact (Set.indicator_self_add_compl_apply (largeSide χ δ T)
      (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ρ).symm
  rw [hsplit]
  linarith

end LeanLab.HelfgottMajor.BookTail757
