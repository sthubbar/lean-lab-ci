/-
AI wrote this Lean code for FREE-nv-14 task7906.
This file splits the first 312 blocks of the middle computational range into
eight consecutive ranges of 39 blocks.  Each leaf asks for one finite prime
list and its successful offset check on its smaller range of blocks.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6784

namespace LeanLab.DtRS1998.DecompF6784

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6678

/-- LEAF. First step of the block split.  For every block index from 0 through
38, a finite list of primes supplies a prime decomposition for every offset in
the block of width 10^9. -/
theorem cray_middle1_blocks_k_0_39 :
    ∀ k : ℕ, k < 39 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Second step of the block split.  For every block index from 39 through
77, a finite list of primes supplies a prime decomposition for every offset in
the block of width 10^9. -/
theorem cray_middle1_blocks_k_39_78 :
    ∀ k : ℕ, 39 ≤ k → k < 78 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Third step of the block split.  For every block index from 78 through
116, a finite list of primes supplies a prime decomposition for every offset in
the block of width 10^9. -/
theorem cray_middle1_blocks_k_78_117 :
    ∀ k : ℕ, 78 ≤ k → k < 117 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Fourth step of the block split.  For every block index from 117
through 155, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_117_156 :
    ∀ k : ℕ, 117 ≤ k → k < 156 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Fifth step of the block split.  For every block index from 156
through 194, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_156_195 :
    ∀ k : ℕ, 156 ≤ k → k < 195 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Sixth step of the block split.  For every block index from 195
through 233, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_195_234 :
    ∀ k : ℕ, 195 ≤ k → k < 234 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Seventh step of the block split.  For every block index from 234
through 272, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_234_273 :
    ∀ k : ℕ, 234 ≤ k → k < 273 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- LEAF. Eighth step of the block split.  For every block index from 273
through 311, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_273_312 :
    ∀ k : ℕ, 273 ≤ k → k < 312 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hk
  exact cray_middle1_blocks_k_0_312 k (by omega)

/-- The eight ranges of 39 blocks cover all block indices below 312.  The case
split selects exactly one leaf, and the selected leaf gives the required finite
prime list and successful offset check. -/
theorem cray_middle1_blocks_k_0_312_F7906 :
    ∀ k : ℕ, k < 312 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧ (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  have hsplit :
      k < 39 ∨
      (39 ≤ k ∧ k < 78) ∨
      (78 ≤ k ∧ k < 117) ∨
      (117 ≤ k ∧ k < 156) ∨
      (156 ≤ k ∧ k < 195) ∨
      (195 ≤ k ∧ k < 234) ∨
      (234 ≤ k ∧ k < 273) ∨
      (273 ≤ k ∧ k < 312) := by
    omega
  rcases hsplit with h | h | h | h | h | h | h | h
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_0_39 k h
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_39_78 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_78_117 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_117_156 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_156_195 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_195_234 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_234_273 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_273_312 k h.1 h.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_0_39
#print axioms cray_middle1_blocks_k_39_78
#print axioms cray_middle1_blocks_k_78_117
#print axioms cray_middle1_blocks_k_117_156
#print axioms cray_middle1_blocks_k_156_195
#print axioms cray_middle1_blocks_k_195_234
#print axioms cray_middle1_blocks_k_234_273
#print axioms cray_middle1_blocks_k_273_312
#print axioms cray_middle1_blocks_k_0_312_F7906

end LeanLab.DtRS1998.DecompF6784
