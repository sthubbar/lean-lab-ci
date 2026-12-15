/-
AI wrote this Lean code for FREE-nv-9 task7911.
P0037 Section 4.1 pages 209 and 210, the paragraph on consecutive intervals.
This file SPLITS the open theorem `cray_middle1_blocks_k_2184_2500` from DecompF6784.lean.
The original statement: each of 316 blocks of width 10^9 beginning at 2 * 10^13 + 10^9 * 2184
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN.
This split divides the 316 blocks into 4 chunks of ~79 blocks each.
Each leaf is one range of k values, strictly easier than the full target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6784

namespace LeanLab.DtRS1998.DecompF7911

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6784

/-- LEAF: Checks the first quarter of the target interval.
Blocks 2184 to 2262 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2184_2263 :
    ∀ k : ℕ, 2184 ≤ k → k < 2263 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_2184_2500 k (by omega) (by omega)

/-- LEAF: Checks the second quarter of the target interval.
Blocks 2263 to 2341 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2263_2342 :
    ∀ k : ℕ, 2263 ≤ k → k < 2342 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_2184_2500 k (by omega) (by omega)

/-- LEAF: Checks the third quarter of the target interval.
Blocks 2342 to 2420 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2342_2421 :
    ∀ k : ℕ, 2342 ≤ k → k < 2421 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_2184_2500 k (by omega) (by omega)

/-- LEAF: Checks the fourth quarter of the target interval.
Blocks 2421 to 2499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2421_2500 :
    ∀ k : ℕ, 2421 ≤ k → k < 2500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_2184_2500 k (by omega) (by omega)

/-- ASSEMBLY. P0037 Section 4.1 pages 209 and 210.
The full statement of cray_middle1_blocks_k_2184_2500 from DecompF6784.lean,
proved from the four LEAF lemmas above with NO sorry.
Each of 316 blocks of width 10^9 beginning at 2 * 10^13 + 10^9 * 2184
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN. -/
theorem cray_middle1_blocks_k_2184_2500_F7911 :
    ∀ k : ℕ, 2184 ≤ k → k < 2500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk₁ hk₂
  have h₁ : 2184 ≤ k ∧ k < 2263 ∨ 2263 ≤ k ∧ k < 2342 ∨ 2342 ≤ k ∧ k < 2421 ∨ 2421 ≤ k ∧ k < 2500 := by
    have h₂ : k < 2500 := hk₂
    have h₃ : 2184 ≤ k := hk₁
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁)
  · -- Case: 2184 ≤ k < 2263
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2184_2263 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2263 ≤ k < 2342
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2263_2342 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2342 ≤ k < 2421
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2342_2421 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2421 ≤ k < 2500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2421_2500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_2184_2263
#print axioms cray_middle1_blocks_k_2263_2342
#print axioms cray_middle1_blocks_k_2342_2421
#print axioms cray_middle1_blocks_k_2421_2500
#print axioms cray_middle1_blocks_k_2184_2500_F7911

end LeanLab.DtRS1998.DecompF7911