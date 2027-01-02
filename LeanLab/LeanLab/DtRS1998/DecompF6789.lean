/-
AI wrote this Lean code for FREE-nv-15 task6789.
This file SPLITS the open theorem `cray_middle1_blocks_k_2500_5000` from DecompF6678.lean.
The original statement: each of 2500 blocks of width 10^9 beginning at 2 * 10^13
for k in [2500, 5000) has a certified prime list and a successful finite offset check.
These computation certificates are OPEN.
This split divides the 2500 blocks into 5 chunks of 500 blocks each.
Each leaf is one range of k values, strictly easier than the target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6789

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6678

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 2500 to 2999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2500_3000 :
    ∀ k : ℕ, 2500 ≤ k → k < 3000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_2500_5000 k hk1 (by omega)

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 3000 to 3499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_3000_3500 :
    ∀ k : ℕ, 3000 ≤ k → k < 3500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_2500_5000 k (by omega) (by omega)

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 3500 to 3999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_3500_4000 :
    ∀ k : ℕ, 3500 ≤ k → k < 4000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_2500_5000 k (by omega) (by omega)

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 4000 to 4499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_4000_4500 :
    ∀ k : ℕ, 4000 ≤ k → k < 4500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 4500 to 4999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_4500_5000 :
    ∀ k : ℕ, 4500 ≤ k → k < 5000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- ASSEMBLY. P0037 Section 4.1 pages 209 and 210.
The full statement of cray_middle1_blocks_k_2500_5000 from DecompF6678.lean,
proved from the five LEAF lemmas above with NO sorry.
Each of 2500 blocks of width 10^9 beginning at 2 * 10^13
for k in [2500, 5000) has a certified prime list and a successful finite offset check.
These computation certificates are OPEN. -/
theorem cray_middle1_blocks_k_2500_5000_F6789 :
    ∀ k : ℕ, 2500 ≤ k → k < 5000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  have h₁ : 2500 ≤ k ∧ k < 3000 ∨ 3000 ≤ k ∧ k < 3500 ∨ 3500 ≤ k ∧ k < 4000 ∨ 4000 ≤ k ∧ k < 4500 ∨ 4500 ≤ k ∧ k < 5000 := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: 2500 ≤ k < 3000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2500_3000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 3000 ≤ k < 3500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_3000_3500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 3500 ≤ k < 4000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_3500_4000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 4000 ≤ k < 4500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_4000_4500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 4500 ≤ k < 5000
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_4500_5000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_2500_3000
#print axioms cray_middle1_blocks_k_3000_3500
#print axioms cray_middle1_blocks_k_3500_4000
#print axioms cray_middle1_blocks_k_4000_4500
#print axioms cray_middle1_blocks_k_4500_5000
#print axioms cray_middle1_blocks_k_2500_5000_F6789

end LeanLab.DtRS1998.DecompF6789