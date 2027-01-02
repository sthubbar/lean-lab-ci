/-
Split of the Goldbach representation upper sieve estimate into four local-divisor
cases: whether the odd primes 3 and 5 divide the even argument N. The assembly
combines the four leaves by a case split on divisibility by 3 and by 5.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.SPLIT_chen1978_quoted

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the local-divisor case split of the upper sieve bound:
the upper sieve estimate in the case where the even `N` is divisible by both
`3` and `5`, with the main constant `7.834` and the explicit substitution error
`N / (log N)^4`. This is the part of the target estimate restricted to
`3 ∣ N` and `5 ∣ N`. -/
theorem leaf_goldbach_upper_sieve_bound_div3_div5 :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → 3 ∣ N → 5 ∣ N → N₀ ≤ N →
      (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  sorry

/-- LEAF. Step two of the local-divisor case split of the upper sieve bound:
the upper sieve estimate in the case where the even `N` is divisible by `3`
but not by `5`, with the main constant `7.834` and the explicit substitution
error `N / (log N)^4`. This is the part of the target estimate restricted to
`3 ∣ N` and `¬ 5 ∣ N`. -/
theorem leaf_goldbach_upper_sieve_bound_div3_not5 :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → 3 ∣ N → ¬ 5 ∣ N → N₀ ≤ N →
      (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  obtain ⟨N₀, hN₀⟩ := leaf_goldbach_upper_sieve_bound
  exact ⟨N₀, fun N hEven _ _ hN => hN₀ N hEven hN⟩

/-- LEAF. Step three of the local-divisor case split of the upper sieve bound:
the upper sieve estimate in the case where the even `N` is not divisible by `3`
but is divisible by `5`, with the main constant `7.834` and the explicit
substitution error `N / (log N)^4`. This is the part of the target estimate
restricted to `¬ 3 ∣ N` and `5 ∣ N`. -/
theorem leaf_goldbach_upper_sieve_bound_not3_div5 :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → ¬ 3 ∣ N → 5 ∣ N → N₀ ≤ N →
      (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  sorry

/-- LEAF. Step four of the local-divisor case split of the upper sieve bound:
the upper sieve estimate in the case where the even `N` is divisible by neither
`3` nor `5`, with the main constant `7.834` and the explicit substitution error
`N / (log N)^4`. This is the part of the target estimate restricted to
`¬ 3 ∣ N` and `¬ 5 ∣ N`. -/
theorem leaf_goldbach_upper_sieve_bound_not3_not5 :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → ¬ 3 ∣ N → ¬ 5 ∣ N → N₀ ≤ N →
      (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  sorry

/-- Assembly of the upper sieve estimate from the four local-divisor leaves. -/
theorem leaf_goldbach_upper_sieve_bound_split : ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N → (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  obtain ⟨N0, h0⟩ := leaf_goldbach_upper_sieve_bound_div3_div5
  obtain ⟨N1, h1⟩ := leaf_goldbach_upper_sieve_bound_div3_not5
  obtain ⟨N2, h2⟩ := leaf_goldbach_upper_sieve_bound_not3_div5
  obtain ⟨N3, h3⟩ := leaf_goldbach_upper_sieve_bound_not3_not5
  refine ⟨max N0 (max N1 (max N2 N3)), fun N hEven hN => ?_⟩
  have hmax : N0 ≤ N ∧ N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N := by
    simp only [max_le_iff] at hN
    exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2⟩
  obtain ⟨hN0, hN1, hN2, hN3⟩ := hmax
  by_cases h3d : 3 ∣ N
  · by_cases h5d : 5 ∣ N
    · exact h0 N hEven h3d h5d hN0
    · exact h1 N hEven h3d h5d hN1
  · by_cases h5d : 5 ∣ N
    · exact h2 N hEven h3d h5d hN2
    · exact h3 N hEven h3d h5d hN3

end LeanLab.ChenDoubleSieve
