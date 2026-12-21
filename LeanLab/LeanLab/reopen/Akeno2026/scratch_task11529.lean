import LeanLab.Akeno2026.Statements

namespace LeanLab.Akeno2026
open Real Finset

-- Search probes at the open step of leaf_first_sum_single_factor, FREE-nv-4 task11529.
-- The goal is exactly the trace_state recorded from the leaf attempt.

example (θ : ℝ) (η : ℝ) (k : ℕ) (w₁ w₂ : ℝ → ℝ) (A : ℝ) :
    ∃ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
      (k = 1 ∧ ∀ i, lo i = 1 ∧ hi i = X) → ∀ N : ℕ,
        betaSum θ (beta k lo hi) w₁ w₂ X N ≤ C₂ * X / Real.log X ^ A := by
  exact?

example (θ : ℝ) (η : ℝ) (k : ℕ) (w₁ w₂ : ℝ → ℝ) (A : ℝ) :
    ∃ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
      (k = 1 ∧ ∀ i, lo i = 1 ∧ hi i = X) → ∀ N : ℕ,
        betaSum θ (beta k lo hi) w₁ w₂ X N ≤ C₂ * X / Real.log X ^ A := by
  apply?

end LeanLab.Akeno2026
