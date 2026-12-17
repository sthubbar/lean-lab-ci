import LeanLab.Teravainen2016.SPLIT_display71_half

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: for any fixed natural exponent B and any ε > 0, the logarithm log N is eventually bounded by N^ε / ε.
This is a standard estimate from real analysis, available in Mathlib as Real.log_le_rpow_div. -/
theorem leaf_log_le_rpow_div (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := by
  sorry

/-- LEAF: for any fixed natural exponent B, the power (log N)^B is eventually bounded by a constant times N^(1/2).
This follows from the previous leaf by taking ε = 1/(2B) (for B > 0) and raising both sides to the power B. -/
theorem leaf_log_pow_le_sqrt (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → (Real.log (N : ℝ) : ℝ) ^ B ≤ C * Real.sqrt (N : ℝ) := by
  sorry

/-- LEAF: for any fixed constant C ≥ 0, the inequality 3 * C * Real.sqrt N ≤ N holds for all sufficiently large N.
This is an elementary estimate: N grows faster than Real.sqrt N. -/
theorem leaf_sqrt_bound (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (3 : ℝ) * C * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
  sorry

/-- LEAF: for B = 0, the statement holds trivially with N₁ = 3 because (log N)^0 = 1 and we need 3 * Q ≤ N for Q = 1. -/
theorem leaf_case_B_zero :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ 0 → 3 * Q ≤ N := by
  sorry

/-- LEAF: for B > 0, combining the previous leaves gives an explicit N₁ such that 3 * (log N)^B ≤ N for all N ≥ N₁.
This is the main asymptotic estimate that implies the target statement. -/
theorem leaf_main_estimate (B : ℕ) (hB : 0 < B) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → (3 : ℝ) * (Real.log (N : ℝ) : ℝ) ^ B ≤ (N : ℝ) := by
  sorry

/-- Assembly theorem: the target statement follows from the leaves by case analysis on B = 0 and B > 0.
For B = 0 we use the trivial bound; for B > 0 we use the main estimate and the fact that Q ≤ (log N)^B implies 3 * Q ≤ 3 * (log N)^B ≤ N. -/
theorem leaf_display71_half_large_N_quarter_F10122 (B : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B → 3 * Q ≤ N := by
  by_cases hB : B = 0
  · -- Case B = 0
    obtain ⟨N₁, hN₁⟩ := leaf_case_B_zero
    exact ⟨N₁, fun N hN Q hQ hQlog => hN₁ N hN Q hQ hQlog⟩
  · -- Case B > 0
    have hB' : 0 < B := Nat.pos_of_ne_zero hB
    obtain ⟨N₁, hN₁⟩ := leaf_main_estimate B hB'
    refine' ⟨N₁, fun N hN Q hQ hQlog => _⟩
    have h₁ : (3 : ℝ) * (Real.log (N : ℝ) : ℝ) ^ B ≤ (N : ℝ) := hN₁ N hN
    have h₂ : (Q : ℝ) ≤ Real.log (N : ℝ) ^ B := hQlog
    have h₃ : (3 : ℝ) * (Q : ℝ) ≤ (3 : ℝ) * (Real.log (N : ℝ) : ℝ) ^ B := by
      gcongr
    have h₄ : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by linarith
    have h₅ : 3 * Q ≤ N := by
      norm_cast at h₄ ⊢
      <;>
      (try norm_num) <;>
      (try linarith) <;>
      (try ring_nf at h₄ ⊢) <;>
      (try simp_all [pow_succ]) <;>
      (try nlinarith)
    exact h₅

end LeanLab.Teravainen2016