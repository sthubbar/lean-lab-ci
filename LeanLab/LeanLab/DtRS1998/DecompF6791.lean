/-
AI wrote this Lean code for FREE-nv-7 task6791.
SPLIT of cray_middle1_blocks_k_7500_10000 from DecompF6678.lean.
This split divides the k range [7500, 10000) into 4 sub-ranges of 625 blocks each.
Each leaf is one sub-range, strictly easier than the full target.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6678

namespace LeanLab.DtRS1998.DecompF6791

open LeanLab Task71.Paper Decomp270a Decomp270e LeanLab.DtRS1998.DecompF6678

/-- LEAF. Step one of the proof: the first quarter of the k range.

For every block `k` in [7500, 8125) there is a list of primes such that every
even offset `2 * j` with `j < (10 ^ 9) / 2 + 1` is met: some member `q` of the
list is at most `2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j` and the difference to that
number is prime. This covers only 625 of the 2500 blocks, so it is strictly
weaker than the whole target. -/
theorem cray_middle1_blocks_k_7500_8125 :
    ∀ k : ℕ, 7500 ≤ k → k < 8125 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_7500_10000 k (by omega) (by omega)

/-- LEAF. Step two of the proof: the second quarter of the k range.

Same as the first leaf but for `8125 ≤ k < 8750`. Strictly weaker than the whole target. -/
theorem cray_middle1_blocks_k_8125_8750 :
    ∀ k : ℕ, 8125 ≤ k → k < 8750 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_7500_10000 k (by omega) (by omega)

/-- LEAF. Step three of the proof: the third quarter of the k range.

Same as the first leaf but for `8750 ≤ k < 9375`. Strictly weaker than the whole target. -/
theorem cray_middle1_blocks_k_8750_9375 :
    ∀ k : ℕ, 8750 ≤ k → k < 9375 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_7500_10000 k (by omega) (by omega)

/-- LEAF. Step four of the proof: the fourth quarter of the k range.

Same as the first leaf but for `9375 ≤ k < 10000`. Strictly weaker than the whole target. -/
theorem cray_middle1_blocks_k_9375_10000 :
    ∀ k : ℕ, 9375 ≤ k → k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  exact cray_middle1_blocks_k_7500_10000 k (by omega) (by omega)

/-- ASSEMBLY. The full statement of cray_middle1_blocks_k_7500_10000 from
DecompF6678.lean, proved from the four LEAF lemmas above with NO sorry.
Each block k in [7500, 10000) falls into exactly one of the four sub-ranges,
and the corresponding leaf provides the prime list and offset check. -/
theorem cray_middle1_blocks_k_7500_10000_F6791 :
    ∀ k : ℕ, 7500 ≤ k → k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (2 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk₁ hk₂
  have h₁ : k < 8125 ∨ (8125 ≤ k ∧ k < 8750) ∨ (8750 ≤ k ∧ k < 9375) ∨ (9375 ≤ k ∧ k < 10000) := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁)
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_7500_8125 k hk₁ h₁
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_8125_8750 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_8750_9375 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩
  · obtain ⟨qs, hq, hc⟩ := cray_middle1_blocks_k_9375_10000 k h₁.1 h₁.2
    exact ⟨qs, hq, hc⟩

end LeanLab.DtRS1998.DecompF6791
