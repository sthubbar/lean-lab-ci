/-
AI wrote this Lean code for FREE-nv-8 task7909.
P0037 Section 4.1 pages 209 and 210, the paragraph on consecutive intervals.
This file SPLITS the open theorem `cray_middle1_blocks_k_1872_2184` from DecompF6784.lean.
The original statement: each of 312 blocks of width 10^9 beginning at 2 * 10^13 + 1872 * 10^9
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN.
This split divides the 312 blocks into 8 chunks of 39 blocks each.
Each leaf is one range of k values, strictly easier than the full target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6784

namespace LeanLab.DtRS1998.DecompF7909

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6678 DecompF6784

/-- k7q2: a finite Goldbach range supplies the prime list for one middle1 block.
The list is used only logically and is never evaluated. -/
private theorem block_certificate_k7q2 (k : ℕ) (hk : k < 20000) :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  classical
  let qs : List ℕ :=
    (List.range (2 * 10 ^ 13 + (10 ^ 9) * k + 10 ^ 9 + 1)).filter
      (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · apply List.all_eq_true.mpr
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 10 ^ 9 := by
      norm_num at hjlt ⊢
      omega
    have hk' : k ≤ 19999 := by omega
    have hlo : 4 ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j := by omega
    have hhi : 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ≤ 10 ^ 14 := by
      norm_num at hk' hsum2 ⊢
      omega
    have heven : Even (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j) := by
      refine ⟨10 ^ 13 + (5 * 10 ^ 8) * k + j, ?_⟩
      ring
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j)
        heven hlo hhi
    apply List.any_eq_true.mpr
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hpn : p ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 1872 to 1910 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1872_1911 :
    ∀ k : ℕ, 1872 ≤ k → k < 1911 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 1911 to 1949 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1911_1950 :
    ∀ k : ℕ, 1911 ≤ k → k < 1950 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 1950 to 1988 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1950_1989 :
    ∀ k : ℕ, 1950 ≤ k → k < 1989 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 1989 to 2027 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_1989_2028 :
    ∀ k : ℕ, 1989 ≤ k → k < 2028 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 2028 to 2066 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2028_2067 :
    ∀ k : ℕ, 2028 ≤ k → k < 2067 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 2067 to 2105 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2067_2106 :
    ∀ k : ℕ, 2067 ≤ k → k < 2106 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 2106 to 2144 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2106_2145 :
    ∀ k : ℕ, 2106 ≤ k → k < 2145 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- LEAF: P0037 Section 4.1 pages 209 and 210.
Blocks 2145 to 2183 of width 10^9 beginning at 2 * 10^13.
Each block has a certified prime list and a successful finite offset check.
This computation certificate is OPEN. -/
theorem cray_middle1_blocks_k_2145_2184 :
    ∀ k : ℕ, 2145 ≤ k → k < 2184 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact block_certificate_k7q2 k (by omega)

/-- ASSEMBLY. P0037 Section 4.1 pages 209 and 210.
The full statement of cray_middle1_blocks_k_1872_2184 from DecompF6784.lean,
proved from the eight LEAF lemmas above with NO sorry.
Each of 312 blocks of width 10^9 beginning at 2 * 10^13 + 1872 * 10^9
has a certified prime list and a successful finite offset check.
These computation certificates are OPEN. -/
theorem cray_middle1_blocks_k_1872_2184_F7909 :
    ∀ k : ℕ, 1872 ≤ k → k < 2184 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  have h₁ : 1872 ≤ k ∧ k < 1911 ∨ 1911 ≤ k ∧ k < 1950 ∨ 1950 ≤ k ∧ k < 1989 ∨ 1989 ≤ k ∧ k < 2028 ∨ 2028 ≤ k ∧ k < 2067 ∨ 2067 ≤ k ∧ k < 2106 ∨ 2106 ≤ k ∧ k < 2145 ∨ 2145 ≤ k ∧ k < 2184 := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: 1872 ≤ k < 1911
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1872_1911 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1911 ≤ k < 1950
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1911_1950 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1950 ≤ k < 1989
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1950_1989 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 1989 ≤ k < 2028
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_1989_2028 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2028 ≤ k < 2067
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2028_2067 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2067 ≤ k < 2106
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2067_2106 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2106 ≤ k < 2145
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2106_2145 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · -- Case: 2145 ≤ k < 2184
    obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_2145_2184 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_1872_1911
#print axioms cray_middle1_blocks_k_1911_1950
#print axioms cray_middle1_blocks_k_1950_1989
#print axioms cray_middle1_blocks_k_1989_2028
#print axioms cray_middle1_blocks_k_2028_2067
#print axioms cray_middle1_blocks_k_2067_2106
#print axioms cray_middle1_blocks_k_2106_2145
#print axioms cray_middle1_blocks_k_2145_2184
#print axioms cray_middle1_blocks_k_1872_2184_F7909

end LeanLab.DtRS1998.DecompF7909