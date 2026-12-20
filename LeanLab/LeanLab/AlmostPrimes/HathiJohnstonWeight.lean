import LeanLab.AlmostPrimes.Burst8P2

/-! Hathi and Johnston, arXiv:2109.11883v2, Section 2, p. 3.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.AlmostPrimes

open LeanLab.AlmostPrimes.Burst8P2 Finset

/-- Hathi and Johnston p. 3. A representation contributes a positive summand. -/
theorem hjR_pos_of_rep {k n p η : ℕ} (hp : p.Prime) (hη : Squarefree η)
    (hk : Nat.Coprime η k) (hn : n = p + η) : 0 < hjR k n := by
  classical
  have hdiff : n - p = η := by omega
  have hmem : p ∈ (range (n + 1)).filter (fun q => q.Prime ∧ Nat.Coprime (n - q) k) := by
    rw [mem_filter, mem_range, hdiff]
    exact ⟨by omega, hp, hk⟩
  have hone : 0 < (if Squarefree (n - p) then (1 : ℝ) else 0) * Real.log p := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    simp [hdiff, hη, Real.log_pos (show (1 : ℝ) < p by linarith)]
  unfold hjR
  refine hone.trans_le (single_le_sum
    (f := fun q => (if Squarefree (n - q) then (1 : ℝ) else 0) * Real.log q) ?_ hmem)
  intro q _
  exact mul_nonneg (by split_ifs <;> norm_num) (Real.log_natCast_nonneg q)

end LeanLab.AlmostPrimes
