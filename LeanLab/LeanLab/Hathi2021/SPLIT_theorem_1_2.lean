/-
Split of theorem_1_2 into two leaves: an analytic weighted-count lower bound
and the reduction from a positive weighted count to a representation.
-/
import LeanLab.Hathi2021.Statements

open Finset

namespace LeanLab.Hathi2021

/-- LEAF. Analytic lower bound step: the weighted count of tuples consisting of
three primes and twelve positive powers of two summing to an odd integer `n` is
positive for every sufficiently large odd `n`. -/
theorem odd_weighted_count_pos_v8m3q :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      0 < (∑ x : (Fin 3 → Fin (n + 1)) × (Fin 12 → Fin (n + 1)),
        if (∀ i : Fin 3, (x.1 i).val.Prime) ∧
           (∀ i : Fin 12, 1 ≤ (x.2 i).val) ∧
           n = (x.1 0).val + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
               ∑ i : Fin 12, 2 ^ (x.2 i).val
        then ∏ i : Fin 3, Real.log ((x.1 i).val : ℝ) else 0) := by
  sorry

/-- LEAF. Reduction step: a positive weighted count at `n` produces one tuple of
three primes and twelve positive powers of two representing `n`, hence
`OneTwoAtMost 12 n`. -/
theorem oneTwo_of_weighted_count_pos_v8m3q (n : ℕ)
    (h : 0 < (∑ x : (Fin 3 → Fin (n + 1)) × (Fin 12 → Fin (n + 1)),
        if (∀ i : Fin 3, (x.1 i).val.Prime) ∧
           (∀ i : Fin 12, 1 ≤ (x.2 i).val) ∧
           n = (x.1 0).val + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
               ∑ i : Fin 12, 2 ^ (x.2 i).val
        then ∏ i : Fin 3, Real.log ((x.1 i).val : ℝ) else 0)) :
    OneTwoAtMost 12 n := by
  -- If no tuple met the condition, every summand would vanish, contradicting `h`.
  have hex : ∃ x : (Fin 3 → Fin (n + 1)) × (Fin 12 → Fin (n + 1)),
      (∀ i : Fin 3, (x.1 i).val.Prime) ∧
      (∀ i : Fin 12, 1 ≤ (x.2 i).val) ∧
      n = (x.1 0).val + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
        ∑ i : Fin 12, 2 ^ (x.2 i).val := by
    by_contra hcon
    have hz : (∑ x : (Fin 3 → Fin (n + 1)) × (Fin 12 → Fin (n + 1)),
        if (∀ i : Fin 3, (x.1 i).val.Prime) ∧
           (∀ i : Fin 12, 1 ≤ (x.2 i).val) ∧
           n = (x.1 0).val + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
               ∑ i : Fin 12, 2 ^ (x.2 i).val
        then ∏ i : Fin 3, Real.log ((x.1 i).val : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun hP => hcon ⟨x, hP⟩)
    rw [hz] at h
    exact lt_irrefl 0 h
  obtain ⟨x, hx3, hx12, hxn⟩ := hex
  exact ⟨12, le_rfl, (x.1 0).val, (x.1 1).val, (x.1 2).val,
    hx3 0, hx3 1, hx3 2, fun i => (x.2 i).val, fun i => hx12 i, hxn⟩

/-- Theorem 1.2 assembled from the two leaf steps. -/
theorem theorem_1_2_split : Theorem12 := by
  unfold Theorem12 AllLargeOdd
  obtain ⟨N₀, hN⟩ := odd_weighted_count_pos_v8m3q
  exact ⟨N₀, fun n ho hn => oneTwo_of_weighted_count_pos_v8m3q n (hN n ho hn)⟩

end LeanLab.Hathi2021
