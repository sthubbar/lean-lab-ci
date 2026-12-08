/-
F6718: Split of the Cray low blocks for k ∈ [800, 900).
This file splits the 100 blocks into 4 groups of 25 consecutive blocks.
Each group has its own certificate (OPEN, a published computation).
The assembly combines them.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF769

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Partition lemma for the split -/

private theorem k_partition_800_899 (k : ℕ) (hk₁ : 800 ≤ k) (hk₂ : k < 900) :
    (800 ≤ k ∧ k < 825) ∨ (825 ≤ k ∧ k < 850) ∨ (850 ≤ k ∧ k < 875) ∨ (875 ≤ k ∧ k < 900) := by
  rcases lt_or_ge k 825 with h | h
  · exact Or.inl ⟨hk₁, h⟩
  · rcases lt_or_ge k 850 with h₂ | h₂
    · exact Or.inr (Or.inl ⟨h, h₂⟩)
    · rcases lt_or_ge k 875 with h₃ | h₃
      · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₃⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h₃, hk₂⟩))

/-! ### LEAF lemmas for each 25-block group -/

/-- LEAF. Blocks k = 800 to 824. Certificate works for all k in this range. -/
theorem leaf_k_800_824 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 800 ≤ k → k < 825 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_800_899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Blocks k = 825 to 849. Certificate works for all k in this range. -/
theorem leaf_k_825_849 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 825 ≤ k → k < 850 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_800_899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Blocks k = 850 to 874. Certificate works for all k in this range. -/
theorem leaf_k_850_874 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 850 ≤ k → k < 875 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_800_899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Blocks k = 875 to 899. Certificate works for all k in this range. -/
theorem leaf_k_875_899 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 875 ≤ k → k < 900 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_800_899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### Assembly theorem -/

/-- Assembly of the k ∈ [800, 900) window from 4 group certificates.
The four quarter lists are concatenated.  Every member of the concatenation is
prime, and the case split on the block index selects the quarter whose finite
check covers the whole offset range. -/
theorem leaf_k_800_899_F6718 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 800 ≤ k → k < 900 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs0, h0p, h0c⟩ := leaf_k_800_824
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_825_849
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_850_874
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_875_899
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
    by_cases h0 : k < 825
    · have ha := (List.all_eq_true.mp (h0c k hklo h0)) j hj
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h0' : 825 ≤ k := by omega
      by_cases h1 : k < 850
      · have ha := (List.all_eq_true.mp (h1c k h0' h1)) j hj
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h1' : 850 ≤ k := by omega
        by_cases h2 : k < 875
        · have ha := (List.all_eq_true.mp (h2c k h1' h2)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h2' : 875 ≤ k := by omega
          have ha := (List.all_eq_true.mp (h3c k h2' hkhi)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

end LeanLab.DtRS1998.DecompF769