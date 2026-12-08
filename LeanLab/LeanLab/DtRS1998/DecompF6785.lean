/-
Split of `cray_middle1_blocks_k_10000_12500` from `DecompF6678`.

The range of 2500 blocks is divided into four consecutive ranges of 625
blocks.  Each leaf supplies the finite prime list for its own smaller range
of block indices.  The assembly chooses the leaf containing `k`.

AI wrote this Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6785

open LeanLab Task71.Paper Decomp270a Decomp270e

set_option maxHeartbeats 0

/-- LEAF. First quarter of the blocks.  For every `k` from 10000 through
10624, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_10000_10625 :
    ∀ k : ℕ, 10000 ≤ k → k < 10625 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Second quarter of the blocks.  For every `k` from 10625 through
11249, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_10625_11250 :
    ∀ k : ℕ, 10625 ≤ k → k < 11250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Third quarter of the blocks.  For every `k` from 11250 through
11874, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_11250_11875 :
    ∀ k : ℕ, 11250 ≤ k → k < 11875 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Fourth quarter of the blocks.  For every `k` from 11875 through
12499, a finite list of primes supplies a prime decomposition for every
offset in the block of width 10^9. -/
theorem cray_middle1_blocks_k_11875_12500 :
    ∀ k : ℕ, 11875 ≤ k → k < 12500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- The four quarter ranges cover the block indices from 10000 through 12499.
The case split selects exactly one leaf, and the selected leaf gives the
required finite prime list and successful offset check. -/
theorem cray_middle1_blocks_k_10000_12500_F6785 : ∀ k : ℕ, 10000 ≤ k → k < 12500 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧ (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  have hsplit :
      (10000 ≤ k ∧ k < 10625) ∨
      (10625 ≤ k ∧ k < 11250) ∨
      (11250 ≤ k ∧ k < 11875) ∨
      (11875 ≤ k ∧ k < 12500) := by
    omega
  rcases hsplit with h | h | h | h
  · obtain ⟨qs, hq, hc⟩ :=
      cray_middle1_blocks_k_10000_10625 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ :=
      cray_middle1_blocks_k_10625_11250 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ :=
      cray_middle1_blocks_k_11250_11875 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ :=
      cray_middle1_blocks_k_11875_12500 k h.1 h.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_10000_12500_F6785

end LeanLab.DtRS1998.DecompF6785
