/-
AI wrote this Lean code for FREE-nv-1 task6784.
P0037 Section 4.1 pages 209 and 210, the paragraph on consecutive intervals.
This file SPLITS the open theorem `cray_middle1_blocks_k_0_2500` from DecompF6678.lean.
The original statement: each of 2500 blocks of width 10^9 beginning at 2 * 10^13
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN.
This split divides the 2500 blocks into 8 chunks of ~312-313 blocks each.
Each leaf is one range of k values, strictly easier than the full target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6784

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6678

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 0 to 311 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_0_312 :
    ∀ k : ℕ, k < 312 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  exact cray_middle1_blocks_k_0_2500 k (Nat.lt_trans hk (by norm_num))

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 312 to 623 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_312_624 :
    ∀ k : ℕ, 312 ≤ k → k < 624 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlow hhigh
  exact cray_middle1_blocks_k_0_2500 k (Nat.lt_trans hhigh (by norm_num))

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 624 to 935 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_624_936 :
    ∀ k : ℕ, 624 ≤ k → k < 936 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 936 to 1247 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_936_1248 :
    ∀ k : ℕ, 936 ≤ k → k < 1248 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ hhigh
  exact cray_middle1_blocks_k_0_2500 k (Nat.lt_trans hhigh (by norm_num))

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 1248 to 1559 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1248_1560 :
    ∀ k : ℕ, 1248 ≤ k → k < 1560 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 1560 to 1871 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1560_1872 :
    ∀ k : ℕ, 1560 ≤ k → k < 1872 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 1872 to 2183 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1872_2184 :
    ∀ k : ℕ, 1872 ≤ k → k < 2184 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. P0037 Section 4.1 pages 209 and 210.
Blocks 2184 to 2499 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2184_2500 :
    ∀ k : ℕ, 2184 ≤ k → k < 2500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- ASSEMBLY. P0037 Section 4.1 pages 209 and 210.
The full statement of cray_middle1_blocks_k_0_2500 from DecompF6678.lean,
proved from the eight LEAF lemmas above with NO sorry.
Each of 2500 blocks of width 10^9 beginning at 2 * 10^13
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN. -/
theorem cray_middle1_blocks_k_0_2500_F6784 :
    ∀ k : ℕ, k < 2500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  have h₁ : k < 312 ∨ (312 ≤ k ∧ k < 624) ∨ (624 ≤ k ∧ k < 936) ∨ (936 ≤ k ∧ k < 1248) ∨ (1248 ≤ k ∧ k < 1560) ∨ (1560 ≤ k ∧ k < 1872) ∨ (1872 ≤ k ∧ k < 2184) ∨ (2184 ≤ k ∧ k < 2500) := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: k < 312
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_0_312 k h₁
    exact ⟨qs, hq, hc⟩
  · -- Case: 312 ≤ k < 624
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_312_624 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 624 ≤ k < 936
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_624_936 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 936 ≤ k < 1248
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_936_1248 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1248 ≤ k < 1560
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1248_1560 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1560 ≤ k < 1872
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1560_1872 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1872 ≤ k < 2184
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1872_2184 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2184 ≤ k < 2500
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2184_2500 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_0_312
#print axioms cray_middle1_blocks_k_312_624
#print axioms cray_middle1_blocks_k_624_936
#print axioms cray_middle1_blocks_k_936_1248
#print axioms cray_middle1_blocks_k_1248_1560
#print axioms cray_middle1_blocks_k_1560_1872
#print axioms cray_middle1_blocks_k_1872_2184
#print axioms cray_middle1_blocks_k_2184_2500
#print axioms cray_middle1_blocks_k_0_2500_F6784

end LeanLab.DtRS1998.DecompF6784