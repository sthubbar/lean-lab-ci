/-
F6699: Split of leaf_k_1100_1199 from DecompF769.lean (FREE-nv-3 task6699).
Target: for every k in [1100, 1200), there exists a finite prime list qs such that
for every even offset j < (10^9)/2 + 1, some q in qs satisfies
q ≤ B + 2*j and B + 2*j - q is prime, where B = 4*10^11 + 10^9*k.

This file splits the 100 blocks into 4 groups of 25 consecutive blocks.
Each group has its own certificate (a published computation).
The assembly combines them by concatenating the prime lists.
-/
import LeanLab.DtRS1998.Decomp270a

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Partition lemma for the subrange -/

private theorem k_partition_1100_1199 (k : ℕ) (hk₁ : 1100 ≤ k) (hk₂ : k < 1200) :
    (1100 ≤ k ∧ k < 1125) ∨ (1125 ≤ k ∧ k < 1150) ∨ (1150 ≤ k ∧ k < 1175) ∨ (1175 ≤ k ∧ k < 1200) := by
  omega

/-! ### LEAF 1: Blocks k = 1100 to 1124 -/

/-- LEAF. Certificate for blocks k = 1100 to 1124.
For each k in this range, a fixed prime list qs works for all even offsets j < 5*10^8 + 1. -/
theorem leaf_k_1100_1124 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1100 ≤ k → k < 1125 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 2: Blocks k = 1125 to 1149 -/

/-- LEAF. Certificate for blocks k = 1125 to 1149.
For each k in this range, a fixed prime list qs works for all even offsets j < 5*10^8 + 1. -/
theorem leaf_k_1125_1149 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1125 ≤ k → k < 1150 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 3: Blocks k = 1150 to 1174 -/

/-- LEAF. Certificate for blocks k = 1150 to 1174.
For each k in this range, a fixed prime list qs works for all even offsets j < 5*10^8 + 1. -/
theorem leaf_k_1150_1174 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1150 ≤ k → k < 1175 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 4: Blocks k = 1175 to 1199 -/

/-- LEAF. Certificate for blocks k = 1175 to 1199.
For each k in this range, a fixed prime list qs works for all even offsets j < 5*10^8 + 1. -/
theorem leaf_k_1175_1199 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1175 ≤ k → k < 1200 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### Assembly theorem -/

/-- Assembly of leaf_k_1100_1199 from four subrange certificates.
Case-split on k to find the right subrange, then apply the subrange certificate.
The combined prime list is the concatenation of the four subrange lists. -/
theorem leaf_k_1100_1199_F6699 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1100 ≤ k → k < 1200 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs₁, hqs₁_prime, hqs₁⟩ := leaf_k_1100_1124
  obtain ⟨qs₂, hqs₂_prime, hqs₂⟩ := leaf_k_1125_1149
  obtain ⟨qs₃, hqs₃_prime, hqs₃⟩ := leaf_k_1150_1174
  obtain ⟨qs₄, hqs₄_prime, hqs₄⟩ := leaf_k_1175_1199
  have h₁ : ∀ q ∈ qs₁ ++ qs₂ ++ qs₃ ++ qs₄, q.Prime := by
    intro q hq
    have hq' : q ∈ qs₁ ++ qs₂ ++ qs₃ ++ qs₄ := hq
    have hq'' : q ∈ qs₁ ∨ q ∈ qs₂ ∨ q ∈ qs₃ ∨ q ∈ qs₄ := by
      simp only [List.mem_append, List.mem_singleton_iff] at hq' ⊢
      tauto
    rcases hq'' with (hq'' | hq'' | hq'' | hq'')
    · exact hqs₁_prime q hq''
    · exact hqs₂_prime q hq''
    · exact hqs₃_prime q hq''
    · exact hqs₄_prime q hq''
  have h₂ : ∀ k : ℕ, 1100 ≤ k → k < 1200 →
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
          (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
    intro k hk₁ hk₂
    have h₃ : (1100 ≤ k ∧ k < 1125) ∨ (1125 ≤ k ∧ k < 1150) ∨ (1150 ≤ k ∧ k < 1175) ∨ (1175 ≤ k ∧ k < 1200) :=
      k_partition_1100_1199 k hk₁ hk₂
    rcases h₃ with (⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩)
    · -- Case 1100 ≤ k < 1125
      have h₄ := hqs₁ k hk₁' hk₂'
      have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₄
      have h₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr
        intro j hj
        have h₇ := List.mem_range.mp hj
        have h₈ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₉ := h₅
          simp only [List.all_eq_true_iff_forall] at h₉ ⊢
          exact h₉ j hj
        have h₉ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₁₀ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₈
          have h₁₁ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₁₂ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₂]
            have h₁₃ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₁₀
            simp [h₁₃]
          exact h₁₁
        exact h₉
      exact h₆
    · -- Case 1125 ≤ k < 1150
      have h₄ := hqs₂ k hk₁' hk₂'
      have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₄
      have h₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr
        intro j hj
        have h₇ := List.mem_range.mp hj
        have h₈ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₉ := h₅
          simp only [List.all_eq_true_iff_forall] at h₉ ⊢
          exact h₉ j hj
        have h₉ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₁₀ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₈
          have h₁₁ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₁₂ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₂]
            have h₁₃ : (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₃]
            have h₁₄ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₁₀
            simp [h₁₄]
          exact h₁₁
        exact h₉
      exact h₆
    · -- Case 1150 ≤ k < 1175
      have h₄ := hqs₃ k hk₁' hk₂'
      have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₄
      have h₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr
        intro j hj
        have h₇ := List.mem_range.mp hj
        have h₈ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₉ := h₅
          simp only [List.all_eq_true_iff_forall] at h₉ ⊢
          exact h₉ j hj
        have h₉ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₁₀ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₈
          have h₁₁ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₁₂ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₂]
            have h₁₃ : (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₃]
            have h₁₄ : (qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₄]
            have h₁₅ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₁₀
            simp [h₁₅]
          exact h₁₁
        exact h₉
      exact h₆
    · -- Case 1175 ≤ k < 1200
      have h₄ := hqs₄ k hk₁' hk₂'
      have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₄
      have h₆ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
          (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        apply List.all_congr
        intro j hj
        have h₇ := List.mem_range.mp hj
        have h₈ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₉ := h₅
          simp only [List.all_eq_true_iff_forall] at h₉ ⊢
          exact h₉ j hj
        have h₉ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
          have h₁₀ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₈
          have h₁₁ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
              (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₁₂ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₂]
            have h₁₃ : (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               (qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₃]
            have h₁₄ : (qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) =
              (qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ||
               qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                  (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
              simp [List.any_append]
            rw [h₁₄]
            have h₁₅ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
                (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₁₀
            simp [h₁₅]
          exact h₁₁
        exact h₉
      exact h₆
  refine' ⟨qs₁ ++ qs₂ ++ qs₃ ++ qs₄, h₁, h₂⟩

end LeanLab.DtRS1998.Decomp270e