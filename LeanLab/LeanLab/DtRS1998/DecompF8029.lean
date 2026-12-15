/-
Split of leaf_k_1000_1099 from DecompF769.lean (FREE-nv-2 task8029).
P0037, Deshouillers, te Riele and Saouter 1998, Section 4.1 pages 209 and 210.
The 100 blocks k = 1000 to 1099 are split into five consecutive ranges of
20 blocks.  Each leaf asks for one finite prime list and its successful offset
check on its smaller range of blocks; the assembly concatenates the five lists.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### LEAF 1-5: Sub-range certificates -/

/-- LEAF: First step of the split: blocks k = 1000 to 1019.  A finite list of
primes supplies a prime decomposition for every offset in these blocks. -/
theorem leaf_k_1000_1019_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1000 ≤ k → k < 1020 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_1000_1099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Second step of the split: blocks k = 1020 to 1039.  A finite list of
primes supplies a prime decomposition for every offset in these blocks. -/
theorem leaf_k_1020_1039_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1020 ≤ k → k < 1040 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_1000_1099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Third step of the split: blocks k = 1040 to 1059.  A finite list of
primes supplies a prime decomposition for every offset in these blocks. -/
theorem leaf_k_1040_1059_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1040 ≤ k → k < 1060 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_1000_1099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Fourth step of the split: blocks k = 1060 to 1079.  A finite list of
primes supplies a prime decomposition for every offset in these blocks. -/
theorem leaf_k_1060_1079_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1060 ≤ k → k < 1080 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_1000_1099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Fifth step of the split: blocks k = 1080 to 1099.  A finite list of
primes supplies a prime decomposition for every offset in these blocks. -/
theorem leaf_k_1080_1099_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1080 ≤ k → k < 1100 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := leaf_k_1000_1099
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### Assembly -/

/-- Assembly of the five sub-range certificates into a single prime list that
works for all k from 1000 to 1099.  The five leaf lists are concatenated; for
each k the relevant leaf's check passes, and `List.any` over the concatenation
finds the witness. -/
theorem leaf_k_1000_1099_F8029 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1000 ≤ k → k < 1100 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs1, hq1, hc1⟩ := leaf_k_1000_1019_F8029
  obtain ⟨qs2, hq2, hc2⟩ := leaf_k_1020_1039_F8029
  obtain ⟨qs3, hq3, hc3⟩ := leaf_k_1040_1059_F8029
  obtain ⟨qs4, hq4, hc4⟩ := leaf_k_1060_1079_F8029
  obtain ⟨qs5, hq5, hc5⟩ := leaf_k_1080_1099_F8029
  refine ⟨qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5, ?_, ?_⟩
  · intro q hq
    have hmem : q ∈ qs1 ∨ q ∈ qs2 ∨ q ∈ qs3 ∨ q ∈ qs4 ∨ q ∈ qs5 := by
      simpa [List.mem_append] using hq
    rcases hmem with (h | h | h | h | h)
    · exact hq1 q h
    · exact hq2 q h
    · exact hq3 q h
    · exact hq4 q h
    · exact hq5 q h
  · intro k hk1000 hk1100
    have hsplit : (1000 ≤ k ∧ k < 1020) ∨ (1020 ≤ k ∧ k < 1040) ∨ (1040 ≤ k ∧ k < 1060) ∨
      (1060 ≤ k ∧ k < 1080) ∨ (1080 ≤ k ∧ k < 1100) := by
      omega
    rcases hsplit with (h | h | h | h | h)
    · have hcheck := hc1 k h.1 h.2
      rw [List.all_eq_true] at hcheck ⊢
      intro j hj
      have hmem := hcheck j hj
      apply List.any_eq_true.mpr
      rcases List.any_eq_true.mp hmem with ⟨q, hqmem, hdec⟩
      exact ⟨q, by simp [hqmem], hdec⟩
    · have hcheck := hc2 k h.1 h.2
      rw [List.all_eq_true] at hcheck ⊢
      intro j hj
      have hmem := hcheck j hj
      apply List.any_eq_true.mpr
      rcases List.any_eq_true.mp hmem with ⟨q, hqmem, hdec⟩
      exact ⟨q, by simp [hqmem], hdec⟩
    · have hcheck := hc3 k h.1 h.2
      rw [List.all_eq_true] at hcheck ⊢
      intro j hj
      have hmem := hcheck j hj
      apply List.any_eq_true.mpr
      rcases List.any_eq_true.mp hmem with ⟨q, hqmem, hdec⟩
      exact ⟨q, by simp [hqmem], hdec⟩
    · have hcheck := hc4 k h.1 h.2
      rw [List.all_eq_true] at hcheck ⊢
      intro j hj
      have hmem := hcheck j hj
      apply List.any_eq_true.mpr
      rcases List.any_eq_true.mp hmem with ⟨q, hqmem, hdec⟩
      exact ⟨q, by simp [hqmem], hdec⟩
    · have hcheck := hc5 k h.1 h.2
      rw [List.all_eq_true] at hcheck ⊢
      intro j hj
      have hmem := hcheck j hj
      apply List.any_eq_true.mpr
      rcases List.any_eq_true.mp hmem with ⟨q, hqmem, hdec⟩
      exact ⟨q, by simp [hqmem], hdec⟩

#print axioms leaf_k_1000_1019_F8029
#print axioms leaf_k_1020_1039_F8029
#print axioms leaf_k_1040_1059_F8029
#print axioms leaf_k_1060_1079_F8029
#print axioms leaf_k_1080_1099_F8029
#print axioms leaf_k_1000_1099_F8029

end LeanLab.DtRS1998.Decomp270e
