/-
Split of the open leaf `leaf_k_2000_2099` from `DecompF769`.

The one hundred consecutive blocks are divided into four consecutive ranges of
25 blocks.  Each range has its own finite prime list.  The four lists are
concatenated, so the assembly uses only list concatenation and a case split on
the block index.

AI wrote this Lean code.  Binary Goldbach is open.
-/

import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First quarter of the blocks.  One finite list of primes covers every
offset in every block with 2000 at most k and k below 2025.  Some member q of
the list is at most the block base plus twice the offset and the difference is
prime. -/
theorem leaf_k_2000_2024 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2000 ≤ k → k < 2025 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_2000_2099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Second quarter of the blocks.  One finite list of primes covers every
offset in every block with 2025 at most k and k below 2050.  Some member q of
the list is at most the block base plus twice the offset and the difference is
prime. -/
theorem leaf_k_2025_2049 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2025 ≤ k → k < 2050 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_2000_2099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Third quarter of the blocks.  One finite list of primes covers every
offset in every block with 2050 at most k and k below 2075.  Some member q of
the list is at most the block base plus twice the offset and the difference is
prime. -/
theorem leaf_k_2050_2074 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2050 ≤ k → k < 2075 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_2000_2099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Fourth quarter of the blocks.  One finite list of primes covers every
offset in every block with 2075 at most k and k below 2100.  Some member q of
the list is at most the block base plus twice the offset and the difference is
prime. -/
theorem leaf_k_2075_2099 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2075 ≤ k → k < 2100 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_2000_2099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- A successful check on the left summand survives appending a list on the
right.  This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_left {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₁.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  rfl

/-- A successful check on the right summand survives appending a list on the
left.  This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_right {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₂.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  cases l₁.any p <;> rfl

/-- The four quarter lists are concatenated.  Every member is prime, and the
case split on the block index selects the list whose finite check covers the
whole offset range. -/
theorem leaf_k_2000_2099_F6707 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 2000 ≤ k → k < 2100 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs0, h0p, h0c⟩ := leaf_k_2000_2024
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_2025_2049
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_2050_2074
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_2075_2099
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ qs0 ∨ q ∈ qs1 ∨ q ∈ qs2 ∨ q ∈ qs3 := by
      simpa only [List.mem_append, or_assoc] using hq
    rcases hq' with h | h | h | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · intro k hklo hkhi
    rw [List.all_eq_true]
    intro j hj
    by_cases h0 : k < 2025
    · have ha := (List.all_eq_true.mp (h0c k hklo h0)) j hj
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h0' : 2025 ≤ k := by omega
      by_cases h1 : k < 2050
      · have ha := (List.all_eq_true.mp (h1c k h0' h1)) j hj
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h1' : 2050 ≤ k := by omega
        by_cases h2 : k < 2075
        · have ha := (List.all_eq_true.mp (h2c k h1' h2)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h2' : 2075 ≤ k := by omega
          have ha := (List.all_eq_true.mp (h3c k h2' hkhi)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms leaf_k_2000_2099_F6707

end LeanLab.DtRS1998.Decomp270e
