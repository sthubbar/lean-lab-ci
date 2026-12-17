/-
AI wrote this Lean code for FREE-nv-1 task6678.
P0037 Section 4.1 pages 209 and 210, the paragraph on consecutive intervals.
This file SPLITS the open theorem `cray_middle1_blocks` from Decomp270e.lean.
The original statement: each of 20000 blocks of width 10^9 beginning at 2 * 10^13
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN.
This split divides the 20000 blocks into 8 chunks of 2500 blocks each.
Each leaf is one range of k values, strictly easier than the full target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.DecompF6678

open LeanLab Task71.Paper Decomp270a Decomp270e

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 0 to 2499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_0_2500 :
    ∀ k : ℕ, k < 2500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  exact cray_middle1_blocks k (by omega)

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 2500 to 4999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2500_5000 :
    ∀ k : ℕ, 2500 ≤ k → k < 5000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 5000 to 7499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_5000_7500 :
    ∀ k : ℕ, 5000 ≤ k → k < 7500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 7500 to 9999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_7500_10000 :
    ∀ k : ℕ, 7500 ≤ k → k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 10000 to 12499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_10000_12500 :
    ∀ k : ℕ, 10000 ≤ k → k < 12500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 12500 to 14999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_12500_15000 :
    ∀ k : ℕ, 12500 ≤ k → k < 15000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 15000 to 17499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_15000_17500 :
    ∀ k : ℕ, 15000 ≤ k → k < 17500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 17500 to 19999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_17500_20000 :
    ∀ k : ℕ, 17500 ≤ k → k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- ASSEMBLY. P0037 Section 4.1 pages 209 and 210.
The full statement of cray_middle1_blocks from Decomp270e.lean,
proved from the eight LEAF lemmas above with NO sorry.
Each of 20000 blocks of width 10^9 beginning at 2 * 10^13
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN. -/
theorem cray_middle1_blocks_F6678 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  have h₁ : k < 2500 ∨ (2500 ≤ k ∧ k < 5000) ∨ (5000 ≤ k ∧ k < 7500) ∨ (7500 ≤ k ∧ k < 10000) ∨ (10000 ≤ k ∧ k < 12500) ∨ (12500 ≤ k ∧ k < 15000) ∨ (15000 ≤ k ∧ k < 17500) ∨ (17500 ≤ k ∧ k < 20000) := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: k < 2500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_0_2500 k h₁
    exact ⟨qs, hq, hc⟩
  · -- Case: 2500 ≤ k < 5000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2500_5000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 5000 ≤ k < 7500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_5000_7500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 7500 ≤ k < 10000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_7500_10000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 10000 ≤ k < 12500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_10000_12500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 12500 ≤ k < 15000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_12500_15000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 15000 ≤ k < 17500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_15000_17500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 17500 ≤ k < 20000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_17500_20000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_0_2500
#print axioms cray_middle1_blocks_k_2500_5000
#print axioms cray_middle1_blocks_k_5000_7500
#print axioms cray_middle1_blocks_k_7500_10000
#print axioms cray_middle1_blocks_k_10000_12500
#print axioms cray_middle1_blocks_k_12500_15000
#print axioms cray_middle1_blocks_k_15000_17500
#print axioms cray_middle1_blocks_k_17500_20000
#print axioms cray_middle1_blocks_F6678

end LeanLab.DtRS1998.DecompF6678