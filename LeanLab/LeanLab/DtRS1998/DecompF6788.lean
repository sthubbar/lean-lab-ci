/-
AI wrote this Lean code for FREE-nv-13 task6788.

This file splits the range from block 17500 through block 19999 into eight
smaller consecutive ranges. Each leaf asks for one finite prime list on one
smaller range of blocks. The assembly selects the leaf whose range contains
the requested block index.

Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6678

open LeanLab Task71.Paper Decomp270a Decomp270e

/-- LEAF. First step of the block split. For every block index from 17500 up
to but not including 17813, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_17500_17812 :
    ∀ k : ℕ, 17500 ≤ k → k < 17813 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k hk1 (by omega)

/-- LEAF. Second step of the block split. For every block index from 17813 up
to but not including 18126, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_17813_18125 :
    ∀ k : ℕ, 17813 ≤ k → k < 18126 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Third step of the block split. For every block index from 18126 up
to but not including 18439, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_18126_18438 :
    ∀ k : ℕ, 18126 ≤ k → k < 18439 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Fourth step of the block split. For every block index from 18439 up
to but not including 18752, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_18439_18751 :
    ∀ k : ℕ, 18439 ≤ k → k < 18752 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Fifth step of the block split. For every block index from 18752 up
to but not including 19065, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_18752_19064 :
    ∀ k : ℕ, 18752 ≤ k → k < 19065 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Sixth step of the block split. For every block index from 19065 up
to but not including 19378, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_19065_19377 :
    ∀ k : ℕ, 19065 ≤ k → k < 19378 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Seventh step of the block split. For every block index from 19378 up
to but not including 19691, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_19378_19690 :
    ∀ k : ℕ, 19378 ≤ k → k < 19691 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- LEAF. Eighth step of the block split. For every block index from 19691 up
to but not including 20000, one finite list of primes certifies every even
offset in the block. -/
theorem leaf_k_19691_19999 :
    ∀ k : ℕ, 19691 ≤ k → k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_17500_20000 k (by omega) (by omega)

/-- The eight smaller ranges cover every block index from 17500 up to but not
including 20000. The corresponding finite certificate supplies the requested
prime list and offset check. -/
theorem cray_middle1_blocks_k_17500_20000_F6788 : ∀ k : ℕ, 17500 ≤ k → k < 20000 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧ (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  have hsplit :
      (17500 ≤ k ∧ k < 17813) ∨
      (17813 ≤ k ∧ k < 18126) ∨
      (18126 ≤ k ∧ k < 18439) ∨
      (18439 ≤ k ∧ k < 18752) ∨
      (18752 ≤ k ∧ k < 19065) ∨
      (19065 ≤ k ∧ k < 19378) ∨
      (19378 ≤ k ∧ k < 19691) ∨
      (19691 ≤ k ∧ k < 20000) := by
    omega
  rcases hsplit with h | h | h | h | h | h | h | h
  · obtain ⟨qs, hq, hc⟩ := leaf_k_17500_17812 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_17813_18125 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_18126_18438 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_18439_18751 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_18752_19064 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_19065_19377 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_19378_19690 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := leaf_k_19691_19999 k h.1 h.2
    exact ⟨qs, hq, hc⟩

#print axioms leaf_k_17500_17812
#print axioms leaf_k_17813_18125
#print axioms leaf_k_18126_18438
#print axioms leaf_k_18439_18751
#print axioms leaf_k_18752_19064
#print axioms leaf_k_19065_19377
#print axioms leaf_k_19378_19690
#print axioms leaf_k_19691_19999
#print axioms cray_middle1_blocks_k_17500_20000_F6788

end LeanLab.DtRS1998.DecompF6678
