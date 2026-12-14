/-
AI wrote this Lean code for FREE-nv-10 task7912.
This file splits the range of block indices in `cray_middle1_blocks_k_312_624`
from `DecompF6784.lean` into eight smaller ranges.
The source is printed pages 209 and 210, Section 4.1, on consecutive intervals.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6784

namespace LeanLab.DtRS1998.DecompF6784

open LeanLab Task71.Paper Decomp270a Decomp270e DecompF6678

/-- LEAF: First small range of block indices. For each block from 312 through 350,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_312_351_F7912 :
    ∀ k : ℕ, 312 ≤ k → k < 351 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Second small range of block indices. For each block from 351 through 389,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_351_390_F7912 :
    ∀ k : ℕ, 351 ≤ k → k < 390 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Third small range of block indices. For each block from 390 through 428,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_390_429_F7912 :
    ∀ k : ℕ, 390 ≤ k → k < 429 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Fourth small range of block indices. For each block from 429 through 467,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_429_468_F7912 :
    ∀ k : ℕ, 429 ≤ k → k < 468 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Fifth small range of block indices. For each block from 468 through 506,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_468_507_F7912 :
    ∀ k : ℕ, 468 ≤ k → k < 507 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Sixth small range of block indices. For each block from 507 through 545,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_507_546_F7912 :
    ∀ k : ℕ, 507 ≤ k → k < 546 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Seventh small range of block indices. For each block from 546 through 584,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_546_585_F7912 :
    ∀ k : ℕ, 546 ≤ k → k < 585 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- LEAF: Eighth small range of block indices. For each block from 585 through 623,
there is a prime list and every half block offset is certified. -/
theorem cray_middle1_blocks_k_585_624_F7912 :
    ∀ k : ℕ, 585 ≤ k → k < 624 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  exact cray_middle1_blocks_k_312_624 k (by omega) (by omega)

/-- ASSEMBLY. The complete range of block indices from 312 through 623 is
obtained by the eight adjacent small ranges above. -/
theorem cray_middle1_blocks_k_312_624_F7912 :
    ∀ k : ℕ, 312 ≤ k → k < 624 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧ (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hlo hhi
  have hsplit :
      (312 ≤ k ∧ k < 351) ∨
      (351 ≤ k ∧ k < 390) ∨
      (390 ≤ k ∧ k < 429) ∨
      (429 ≤ k ∧ k < 468) ∨
      (468 ≤ k ∧ k < 507) ∨
      (507 ≤ k ∧ k < 546) ∨
      (546 ≤ k ∧ k < 585) ∨
      (585 ≤ k ∧ k < 624) := by
    omega
  rcases hsplit with h | h | h | h | h | h | h | h
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_312_351_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_351_390_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_390_429_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_429_468_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_468_507_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_507_546_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_546_585_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_585_624_F7912 k h.1 h.2
    exact ⟨qs, hq, hc⟩

#print axioms cray_middle1_blocks_k_312_351_F7912
#print axioms cray_middle1_blocks_k_351_390_F7912
#print axioms cray_middle1_blocks_k_390_429_F7912
#print axioms cray_middle1_blocks_k_429_468_F7912
#print axioms cray_middle1_blocks_k_468_507_F7912
#print axioms cray_middle1_blocks_k_507_546_F7912
#print axioms cray_middle1_blocks_k_546_585_F7912
#print axioms cray_middle1_blocks_k_585_624_F7912
#print axioms cray_middle1_blocks_k_312_624_F7912

end LeanLab.DtRS1998.DecompF6784
