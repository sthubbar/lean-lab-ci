import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

namespace LeanLab.BhowmikGrimmelt2026

open Filter

private theorem LFunction_eventually_ne897 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∀ᶠ s in nhds (1 : ℂ), s ≠ 1 → χ.LFunction s ≠ 0 := by
  by_cases hχ : χ = 1
  · subst χ
    have hc := (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).continuous.continuousAt (x := (1 : ℂ))
    have h₁ := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    filter_upwards [hc.eventually_ne h₁] with s h hs hzero
    apply h
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
      DirichletCharacter.LFunctionTrivChar, hzero, mul_zero]
  · have hc := (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt (x := (1 : ℂ))
    filter_upwards [hc.eventually_ne (DirichletCharacter.LFunction_apply_one_ne_zero hχ)]
      with s h _
    exact h

/-- For a bounded range of X in the hypothesis of Proposition 8.1, page 30,
one positive near-one constant excludes all the candidate zeros. The result
also applies to nonprimitive characters. -/
theorem no_exceptional_zero_bounded_range897 (B ϑ : ℝ) (hϑ : 0 ≤ ϑ) :
    ∃ h : ℝ, 0 < h ∧ ∀ X : ℝ, 2 ≤ X → X ≤ B →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
        (r : ℝ) ≤ X ^ ϑ → 0 < δ → δ < h / Real.log X →
        χ.LFunction ((1 - δ : ℝ) : ℂ) ≠ 0 := by
  classical
  let Q : ℕ := ⌊B ^ ϑ⌋₊
  have hall : ∀ᶠ s in nhds (1 : ℂ), ∀ k : Fin Q,
      ∀ χ : DirichletCharacter ℂ (k.val + 1), s ≠ 1 → χ.LFunction s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro χ
    exact LFunction_eventually_ne897 χ
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨η * Real.log 2, mul_pos hη (Real.log_pos (by norm_num)), ?_⟩
  intro X hX hXB r hrne χ δ hr hδ hδclose
  have hX0 : 0 < X := by linarith
  have hrQ : r ≤ Q := Nat.le_floor (hr.trans (Real.rpow_le_rpow hX0.le hXB hϑ))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrne.out
  have hs : ((1 - δ : ℝ) : ℂ) ≠ 1 := by
    intro heq
    have := congrArg Complex.re heq
    simp at this
    linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hδlt : δ < η := by
    calc
      δ < η * Real.log 2 / Real.log X := hδclose
      _ ≤ η * Real.log X / Real.log X :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hX) hη.le) hlog.le
      _ = η := mul_div_cancel_right₀ _ hlog.ne'
  have hdist : dist ((1 - δ : ℝ) : ℂ) 1 < η := by
    rw [← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    simpa [show (1 - δ - 1 : ℝ) = -δ by ring, abs_of_pos hδ] using hδlt
  exact hball hdist ⟨k, by omega⟩ χ hs

end LeanLab.BhowmikGrimmelt2026
