import LeanLab.HelfgottMajor.BookTailBudget757
import LeanLab.HelfgottMajor.BookZetaWeighted757
import LeanLab.HelfgottMajor.S16TailWired

/-!
The large side of Helfgott Major arcs page 41 displays 4.33 to 4.35.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real MeasureTheory LeanLab.HelfgottArcs
open SplitGaussian123 S11TailSplit S11TailLemma43 S16LargeSide S16LargeCount
open ZeroCount1623 BookZeroS1127

/-- The large side with its endpoint term retained.
CONDITIONAL ON book Theorem 15.1, display 3.95 for nontrivial conductors, and Ismail row 2. -/
theorem large_side_mass_of_analytic_inputs
    (hF : type_of% @S16LargeSide.book_theorem_15_1)
    (hCount : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → 3 ≤ q → ∀ {T : ℝ}, 1 ≤ T →
      |bookCount χ T - bookMain q T| ≤ bookError q T)
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    type_of% @S11TailSplit.large_side_mass_le := by
  intro q _ χ hχ δ T hT _ _
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  by_cases hδ : δ = 0
  · have hz (ρ : TailIdx χ T) :
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ = 0 := by
      apply Set.indicator_of_notMem
      intro h
      exact h.1 hδ
    simp only [hz, tsum_zero]
    subst δ
    have h := S16SmallBound.small_bound_zero_shift_proved q T hT100
    have hg : TailIntegral123.gaussianTailIntegral (q : ℝ) 0 T = 0 := by
      unfold TailIntegral123.gaussianTailIntegral
      rw [ite_eq_left rfl]
    rw [hg]
    linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hcond : max (4 * π * |δ|) 40 ≤ T := by
    have hpi : 4 * π ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three, sq_nonneg (π - 3)]
    exact max_le ((mul_le_mul_of_nonneg_right hpi hd0.le).trans ((le_max_left _ _).trans hT))
      (by linarith)
  have hanti := S16TailWired.bookEnv_antitone_wired δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hEnvelope (ρ : TailIdx χ T) (hρ : ρ ∈ largeSide χ δ T) :
      mellinMassTerm χ δ ρ.val ≤ (mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im| := by
    have ht := ρ.property.2.2.2
    have h4 := ((le_max_left _ _).trans hcond).trans ht.le
    have h100 : 100 ≤ |ρ.val.im| := hT100.trans ht.le
    have hf := hF δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hδ hρ.2
      (max_le h4 (by linarith))
    have he := bookEnv_ge (σ := ρ.val.re) hδ h100 h4 ρ.property.2.2.1.le
    unfold mellinMassTerm
    exact mul_le_mul_of_nonneg_left (hf.trans he) (Nat.cast_nonneg _)
  have hcompare :
      ∀ C : ℝ,
      (∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
        Summable (fun ρ : UpIdx ψ T => (mult ψ ρ.val : ℝ) * bookEnv δ ρ.val.im) ∧
        (∑' ρ : UpIdx ψ T, (mult ψ ρ.val : ℝ) * bookEnv δ ρ.val.im) ≤ C) →
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤ C := by
    intro C hUp
    have hχinv : χ⁻¹.IsPrimitive := by
      simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
    have hLarge :
        ∃ a ≤ C, HasSum (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
          (fun ρ => (mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) a := by
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · obtain ⟨hs, hb⟩ := hUp χ hχ
        exact ⟨_, hb, large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum⟩
      · obtain ⟨hs, hb⟩ := hUp χ⁻¹ hχinv
        exact ⟨_, hb, large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum⟩
    obtain ⟨a, ha, hw⟩ := hLarge
    have hbound (ρ : TailIdx χ T) :
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
          Set.indicator (largeSide χ δ T)
            (fun ρ => (mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ := by
      by_cases hρ : ρ ∈ largeSide χ δ T
      · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ]
        exact hEnvelope ρ hρ
      · rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ]
    have hm (ρ : TailIdx χ T) :
        0 ≤ Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
      apply Set.indicator_nonneg
      intro x _
      unfold mellinMassTerm
      positivity
    have hSum := Summable.of_nonneg_of_le hm hbound hw.summable
    exact (hSum.tsum_le_tsum hbound hw.summable).trans (hw.tsum_eq.trans_le ha)
  have hq : q = 1 ∨ q = 2 ∨ 3 ≤ q := by
    have := NeZero.pos q
    omega
  rcases hq with rfl | rfl | hq3
  · have hzi := S16EnvProof.bookEnv_integrable_S16 1 δ T hδ hcond
    exact (hcompare _ (fun ψ _ =>
      BookZeroWindow757.zeta_weighted_tail_of_ismail hS ψ hT100 (bookEnv δ) hanti hnn hzi)).trans
      (large_budget_zeta_certified δ T hδ hT)
  · exact absurd hχ (not_primitive_mod_two χ)
  · have hqi := S16EnvProof.bookEnv_integrable_S16 q δ T hδ hcond
    exact (hcompare _ (fun ψ hψ =>
      upper_weighted_tail_of_book_count ψ hT100
        (fun t ht => hCount ψ hψ hq3 (by linarith)) (bookEnv δ) hanti hnn hqi)).trans
      (large_budget_certified q hq3 δ T hδ hT)

end LeanLab.HelfgottMajor.BookTail757
