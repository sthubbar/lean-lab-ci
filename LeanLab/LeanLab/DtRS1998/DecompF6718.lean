/-
F6718: Split of the Cray low blocks for k ∈ [800, 900).
This file splits the 100 blocks into 4 groups of 25 consecutive blocks.
Each group has its own certificate (OPEN, a published computation).
The assembly combines them.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF769

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Partition lemma for the split -/

private theorem k_partition_800_899 (k : ℕ) (hk₁ : 800 ≤ k) (hk₂ : k < 900) :
    (800 ≤ k ∧ k < 825) ∨ (825 ≤ k ∧ k < 850) ∨ (850 ≤ k ∧ k < 875) ∨ (875 ≤ k ∧ k < 900) := by
  have h : k < 900 := hk₂
  have h₁ : 800 ≤ k := hk₁
  interval_cases k <;> norm_num at hk₁ hk₂ ⊢ <;> (try omega) <;> (try aesop)

/-! ### LEAF lemmas for each 25-block group -/

/-- LEAF. Blocks k = 800 to 824. Certificate works for all k in this range. -/
theorem leaf_k_800_824 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 800 ≤ k → k < 825 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Blocks k = 825 to 849. Certificate works for all k in this range. -/
theorem leaf_k_825_849 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 825 ≤ k → k < 850 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Blocks k = 850 to 874. Certificate works for all k in this range. -/
theorem leaf_k_850_874 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 850 ≤ k → k < 875 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Blocks k = 875 to 899. Certificate works for all k in this range. -/
theorem leaf_k_875_899 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 875 ≤ k → k < 900 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### Assembly theorem -/

/-- Assembly of the k ∈ [800, 900) window from 4 group certificates.
Case-split on k to find the right group, then apply the group certificate. -/
theorem leaf_k_800_899_F6718 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 800 ≤ k → k < 900 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  -- We need to provide a single list qs that works for all k in [800, 900).
  -- The approach: we can't easily combine the different qs from each leaf,
  -- so we use a classical choice to get a list for each k and then combine them.
  -- However, the theorem statement asks for a SINGLE qs that works for ALL k.
  -- This is different from the original leaf_k_800_899 which also asks for a single qs.
  -- Since each leaf provides a qs that works for its range, we need to take the union
  -- of all four qs lists. The union of prime lists is still a prime list.
  
  classical
  -- Get the four prime lists from the four leaves
  obtain ⟨qs₁, hqs₁_prime, hqs₁⟩ := leaf_k_800_824
  obtain ⟨qs₂, hqs₂_prime, hqs₂⟩ := leaf_k_825_849
  obtain ⟨qs₃, hqs₃_prime, hqs₃⟩ := leaf_k_850_874
  obtain ⟨qs₄, hqs₄_prime, hqs₄⟩ := leaf_k_875_899
  
  -- Combine all four lists
  let qs := qs₁ ++ qs₂ ++ qs₃ ++ qs₄
  
  have hqs_prime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp only [qs, List.mem_append, List.mem_append, List.mem_append] at hq
    -- q is in one of the four lists, each of which contains only primes
    rcases hq with (hq | hq | hq | hq)
    · exact hqs₁_prime q hq
    · exact hqs₂_prime q hq
    · exact hqs₃_prime q hq
    · exact hqs₄_prime q hq
  
  have hqs_main : ∀ k : ℕ, 800 ≤ k → k < 900 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
    intro k hk₁ hk₂
    have h_part : (800 ≤ k ∧ k < 825) ∨ (825 ≤ k ∧ k < 850) ∨ (850 ≤ k ∧ k < 875) ∨ (875 ≤ k ∧ k < 900) := k_partition_800_899 k hk₁ hk₂
    rcases h_part with (⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩)
    · -- Case 800 ≤ k < 825
      have h₂₅ := hqs₁ k hk₁' hk₂'
      -- Since qs₁ ⊆ qs, any witness in qs₁ is also in qs
      have h₂₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr rfl
        intro j hj
        have h₂₇ := h₂₅ hj
        simp only [qs, List.any_append, List.any_append, List.any_append] at h₂₇ ⊢
        -- If qs₁ has a witness, then qs has a witness (in the first part)
        tauto
      exact h₂₆
    · -- Case 825 ≤ k < 850
      have h₂₅ := hqs₂ k hk₁' hk₂'
      have h₂₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr rfl
        intro j hj
        have h₂₇ := h₂₅ hj
        simp only [qs, List.any_append, List.any_append, List.any_append] at h₂₇ ⊢
        tauto
      exact h₂₆
    · -- Case 850 ≤ k < 875
      have h₂₅ := hqs₃ k hk₁' hk₂'
      have h₂₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr rfl
        intro j hj
        have h₂₇ := h₂₅ hj
        simp only [qs, List.any_append, List.any_append, List.any_append] at h₂₇ ⊢
        tauto
      exact h₂₆
    · -- Case 875 ≤ k < 900
      have h₂₅ := hqs₄ k hk₁' hk₂'
      have h₂₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr rfl
        intro j hj
        have h₂₇ := h₂₅ hj
        simp only [qs, List.any_append, List.any_append, List.any_append] at h₂₇ ⊢
        tauto
      exact h₂₆
  
  exact ⟨qs, hqs_prime, hqs_main⟩

end LeanLab.DtRS1998.DecompF769