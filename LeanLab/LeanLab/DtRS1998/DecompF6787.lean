/-
Split of the open leaf `cray_middle1_blocks_k_15000_17500` from `DecompF6678`.

The 2500 consecutive blocks with 15000 at most k and k below 17500 are divided
into five consecutive ranges of 500 blocks.  Each range has its own finite prime
list certificate.  The assembly uses only a case split on the block index.

AI wrote this Lean code.  Binary Goldbach is open.
-/

import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6787

open LeanLab Task71.Paper Decomp270a Decomp270e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Blocks 15000 to 15499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_15000_15500 :
    ∀ k : ℕ, 15000 ≤ k → k < 15500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Blocks 15500 to 15999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_15500_16000 :
    ∀ k : ℕ, 15500 ≤ k → k < 16000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Blocks 16000 to 16499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_16000_16500 :
    ∀ k : ℕ, 16000 ≤ k → k < 16500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Blocks 16500 to 16999 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_16500_17000 :
    ∀ k : ℕ, 16500 ≤ k → k < 17000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- LEAF. Blocks 17000 to 17499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_17000_17500 :
    ∀ k : ℕ, 17000 ≤ k → k < 17500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks k (by omega)

/-- ASSEMBLY. Split of cray_middle1_blocks_k_15000_17500 from DecompF6678.
The five LEAF ranges cover all k with 15000 ≤ k < 17500 by a single case split.
No sorry appears in the assembly. -/
theorem cray_middle1_blocks_k_15000_17500_F6787 :
    ∀ k : ℕ, 15000 ≤ k → k < 17500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  have h_cases : k < 15500 ∨ (15500 ≤ k ∧ k < 16000) ∨ (16000 ≤ k ∧ k < 16500) ∨ (16500 ≤ k ∧ k < 17000) ∨ (17000 ≤ k ∧ k < 17500) := by
    omega
  rcases h_cases with (h | h | h | h | h)
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_15000_15500 k hklo h
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_15500_16000 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_16000_16500 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_16500_17000 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_17000_17500 k h.1 h.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_15000_17500_F6787

end LeanLab.DtRS1998.DecompF6787
