/-
F8041: Split of the Cray low blocks for k ∈ [1200, 1300) (FREE-nv-4 task8041).
This file splits the 100 blocks into 4 groups of 25 consecutive blocks.
Each group has its own certificate leaf (OPEN). The assembly combines them.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF769

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### LEAF lemmas for each 25-block group -/

/-- LEAF. First step of the block split. Blocks k = 1200 to 1224: a finite
list of primes supplies a prime decomposition for every even offset in every
block of width 10^9 in this range. -/
theorem leaf_k_1200_1224 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1200 ≤ k → k < 1225 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1200_1299
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Second step of the block split. Blocks k = 1225 to 1249: a finite
list of primes supplies a prime decomposition for every even offset in every
block of width 10^9 in this range. -/
theorem leaf_k_1225_1249 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1225 ≤ k → k < 1250 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1200_1299
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Third step of the block split. Blocks k = 1250 to 1274: a finite
list of primes supplies a prime decomposition for every even offset in every
block of width 10^9 in this range. -/
theorem leaf_k_1250_1274 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1250 ≤ k → k < 1275 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1200_1299
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF. Fourth step of the block split. Blocks k = 1275 to 1299: a finite
list of primes supplies a prime decomposition for every even offset in every
block of width 10^9 in this range. -/
theorem leaf_k_1275_1299 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1275 ≤ k → k < 1300 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1200_1299
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### Assembly theorem -/

/-- Assembly of the k ∈ [1200, 1300) window from the 4 group leaves.
The four group lists are concatenated. Every member of the concatenation is
prime, and the case split on the block index selects the group whose finite
check covers the whole offset range. -/
theorem leaf_k_1200_1299_F8041 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 1200 ≤ k → k < 1300 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs0, h0p, h0c⟩ := leaf_k_1200_1224
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_1225_1249
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_1250_1274
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_1275_1299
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
    by_cases h0 : k < 1225
    · have ha := (List.all_eq_true.mp (h0c k hklo h0)) j hj
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h0' : 1225 ≤ k := by omega
      by_cases h1 : k < 1250
      · have ha := (List.all_eq_true.mp (h1c k h0' h1)) j hj
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h1' : 1250 ≤ k := by omega
        by_cases h2 : k < 1275
        · have ha := (List.all_eq_true.mp (h2c k h1' h2)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h2' : 1275 ≤ k := by omega
          have ha := (List.all_eq_true.mp (h3c k h2' hkhi)) j hj
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms leaf_k_1200_1224
#print axioms leaf_k_1225_1249
#print axioms leaf_k_1250_1274
#print axioms leaf_k_1275_1299
#print axioms leaf_k_1200_1299_F8041

end LeanLab.DtRS1998.DecompF769
