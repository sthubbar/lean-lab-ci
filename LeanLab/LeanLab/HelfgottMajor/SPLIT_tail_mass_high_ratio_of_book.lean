import LeanLab.HelfgottMajor.GaussOppDeepS1
import LeanLab.HelfgottMajor.SPLIT_small_side_mass_of_book_765
import LeanLab.HelfgottMajor.S16OneSided
import LeanLab.HelfgottMajor.UpperWeightedTail748
import LeanLab.HelfgottMajor.SPLIT_exp_tail_count_budget

/-!
The large saddle ratio case of the Gaussian zero sum.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real MeasureTheory LeanLab.HelfgottArcs
open SplitGaussian123 S11TailSplit S11TailLemma43 S16LargeCount

/-- LEAF. Class MEDIUM. P0014 pages 40 and 41, Lemma 4.5, and Helfgott Part IV
page 431, Lemma 16.9. For a saddle ratio at least three the opposite sign
Mellin estimate fits in the one sided exponential tail. The small side
uses display 3.3. The cited one sided count supplies the endpoint allowance. -/
theorem tail_mass_high_ratio_of_book (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : 3 ≤ T / (π * δ) ^ 2) :
    Summable (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  have h100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  let f := fun t : ℝ => exp (-0.1598 * t)
  have hf : AntitoneOn f (Set.Ici T) := by
    intro a _ b _ hab
    exact exp_le_exp.mpr (by linarith only [hab])
  have hfi : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have h := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht))).1
    simpa [Prep1121TailRepair.tailEnv, f] using h
  have hup (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :=
    upper_weighted_tail_of_book_count ψ h100 (fun t ht => hB q ψ hψ (hT1.trans ht))
      f hf (fun t _ => exp_nonneg _) hfi
  let g := fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
    (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) ρ
  have hg : Summable g ∧ (∑' ρ, g ρ) ≤ TailIntegral123.expTailIntegral q T +
      2 * f T * ZeroCount1623.bookError q T := by
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · obtain ⟨hs, hb⟩ := hup χ hχ
      have h := large_hasSum_of_neg χ hneg hT0 f _ hs.hasSum
      exact ⟨h.summable, h.tsum_eq.trans_le hb⟩
    · have hχ' : χ⁻¹.IsPrimitive := by
        simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
      obtain ⟨hs, hb⟩ := hup χ⁻¹ hχ'
      have h := large_hasSum_of_pos χ hpos hT0 f _ hs.hasSum
      exact ⟨h.summable, h.tsum_eq.trans_le hb⟩
  let m := fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val
  let S := largeSide χ δ T
  have hmg : ∀ ρ, Set.indicator S m ρ ≤ g ρ := by
    intro ρ
    by_cases hρ : ρ ∈ S
    · have hi : T ≤ |ρ.val.im| := ρ.property.2.2.2.le
      have hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |ρ.val.im| := by
        rw [max_comm]
        exact hT.trans hi
      have hr' : 3 ≤ |ρ.val.im| / (π * δ) ^ 2 :=
        hr.trans (div_le_div_of_nonneg_right hi (sq_nonneg _))
      have hM := GaussOppDeepS1.opposite_deep_exp_le δ ρ.val ρ.property.2.1.le
        ρ.property.2.2.1.le hτ hρ.2 hr'
      change Set.indicator S _ ρ ≤ Set.indicator S _ ρ
      rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ]
      exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
    · change Set.indicator S _ ρ ≤ Set.indicator S _ ρ
      rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ]
  have hm0 (ρ : TailIdx χ T) : 0 ≤ Set.indicator S m ρ := by
    apply Set.indicator_nonneg
    intro z _
    dsimp [m, mellinMassTerm]
    positivity
  have hsumLarge := Summable.of_nonneg_of_le hm0 hmg hg.1
  have hlarge := (hsumLarge.tsum_le_tsum hmg hg.1).trans hg.2
  obtain ⟨hsumSmall, hsmall⟩ := small_side_mass_of_book_765 hB q χ hχ δ T hT
  change Summable (Set.indicator Sᶜ m) at hsumSmall
  have hdecomp : (fun ρ => Set.indicator S m ρ + Set.indicator Sᶜ m ρ) = m :=
    funext (Set.indicator_self_add_compl_apply S m)
  have hs : Summable m := hdecomp ▸ hsumLarge.add hsumSmall
  have hsum := hsumLarge.tsum_add hsumSmall
  change (∑' ρ, (Set.indicator S m ρ + Set.indicator Sᶜ m ρ)) =
    (∑' ρ, Set.indicator S m ρ) + (∑' ρ, Set.indicator Sᶜ m ρ) at hsum
  rw [hdecomp] at hsum
  have hgauss : 0 ≤ TailIntegral123.gaussianTailIntegral q δ T := by
    rw [TailIntegral123.gaussianTailIntegral, ite_eq_right hδ]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (exp_nonneg _) (S16OneSided.countDensity_nonneg q (h100.trans (Set.mem_Ioi.mp ht).le))
  have heg : 0 ≤ TailIntegral123.expTailIntegral q T := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (exp_nonneg _) (S16OneSided.countDensity_nonneg q
      (h100.trans (Set.mem_Ioi.mp ht).le))
  refine ⟨hs, ?_⟩
  change (∑' ρ, m ρ) ≤ _
  rw [hsum]
  have hb := exp_tail_count_budget q T h100
  have hs' := S16SmallBound.smallBound_le_expTail q δ T hT
  change _ ≤ TailIntegral123.expTailIntegral q T +
    2 * exp (-0.1598 * T) * ZeroCount1623.bookError q T at hlarge
  change (∑' ρ, Set.indicator Sᶜ m ρ) ≤ _ at hsmall
  linarith only [hlarge, hsmall, hb, hs', heg, hgauss]

end LeanLab.HelfgottMajor
