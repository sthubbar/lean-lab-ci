import Mathlib

namespace LeanLab.Perelli1996.Decomp582a
noncomputable section

theorem leaf_zero_density_all_moduli :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
          σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q,
          ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) *
            Real.log ((q : ℝ) * T) ^ d := by
  refine ⟨1, 1, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro q hq T σ hT hσ_half hσ_le1 Z hZ
    sorry

end

end LeanLab.Perelli1996.Decomp582a
