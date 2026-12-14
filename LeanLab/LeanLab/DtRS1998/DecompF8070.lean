/-
F8070: Split of leaf_k_700_799 from DecompF769.lean (CITED class).
P0037 Section 4.1 pages 209 and 210, Cray low blocks k ∈ [700, 800).

This file splits the 100 blocks (k = 700 to 799) into 5 sub-groups of 20 blocks each.
Each sub-group has its own certificate (OPEN, a published computation).
The assembly combines them by taking the union of prime lists.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF8070

open LeanLab Task71.Paper DecompF769

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Partition lemma for k ∈ [700, 800) -/

private theorem k_partition_700_799 (k : ℕ) (hk₁ : 700 ≤ k) (hk₂ : k < 800) :
    (700 ≤ k ∧ k < 720) ∨ (720 ≤ k ∧ k < 740) ∨ (740 ≤ k ∧ k < 760) ∨
      (760 ≤ k ∧ k < 780) ∨ (780 ≤ k ∧ k < 800) := by
  omega

/-! ### Helper: convert bounded ∀ k to finite List.range check -/

private theorem bounded_forall_to_range {a b : ℕ} (hab : a ≤ b) (P : ℕ → Bool) :
    ((∀ k : ℕ, a ≤ k → k < b → P k = true) ↔
      (List.range (b - a)).all (fun d => P (a + d)) = true) := by
  constructor
  · intro h
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hk : a + d < b := by omega
    exact h (a + d) (by omega) hk
  · intro h k hk₁ hk₂
    have hd : k - a ∈ List.range (b - a) := by
      rw [List.mem_range]; omega
    rw [List.all_eq_true] at h
    have hx := h (k - a) hd
    have heq : a + (k - a) = k := by omega
    simpa [heq] using hx

/-! ### LEAF 1: Sub-group k = 700 to 719 -/

/-- LEAF. Blocks k = 700 to 719. Certificate works for all k in this range. -/
theorem leaf_k_700_719 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 700 ≤ k → k < 720 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 2: Sub-group k = 720 to 739 -/

/-- LEAF. Blocks k = 720 to 739. Certificate works for all k in this range. -/
theorem leaf_k_720_739 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 720 ≤ k → k < 740 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 3: Sub-group k = 740 to 759 -/

/-- LEAF. Blocks k = 740 to 759. Certificate works for all k in this range. -/
theorem leaf_k_740_759 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 740 ≤ k → k < 760 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 4: Sub-group k = 760 to 779 -/

/-- LEAF. Blocks k = 760 to 779. Certificate works for all k in this range. -/
theorem leaf_k_760_779 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 760 ≤ k → k < 780 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 5: Sub-group k = 780 to 799 -/

/-- LEAF. Blocks k = 780 to 799. Certificate works for all k in this range. -/
theorem leaf_k_780_799 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 780 ≤ k → k < 800 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### Assembly: combines the 5 sub-group certificates -/

/-- Assembly of leaf_k_700_799 from 5 sub-group certificates.
Case-split on k to find the right sub-group, then apply the sub-group certificate.
The combined prime list is the concatenation of all 5 sub-group prime lists. -/
theorem leaf_k_700_799_F8070 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 700 ≤ k → k < 800 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs₁, hq₁, hc₁⟩ := leaf_k_700_719
  obtain ⟨qs₂, hq₂, hc₂⟩ := leaf_k_720_739
  obtain ⟨qs₃, hq₃, hc₃⟩ := leaf_k_740_759
  obtain ⟨qs₄, hq₄, hc₄⟩ := leaf_k_760_779
  obtain ⟨qs₅, hq₅, hc₅⟩ := leaf_k_780_799
  -- Combine all prime lists
  use qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅
  constructor
  · -- Prove all primes in the combined list are prime
    intro q hq
    have h₁ : q ∈ qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅ := hq
    have h₂ : q ∈ qs₁ ∨ q ∈ qs₂ ∨ q ∈ qs₃ ∨ q ∈ qs₄ ∨ q ∈ qs₅ := by
      simp only [List.mem_append, List.mem_append, List.mem_append, List.mem_append] at h₁ ⊢
      tauto
    rcases h₂ with (h₂ | h₂ | h₂ | h₂ | h₂) <;>
      (try { exact hq₁ q h₂ }) <;>
      (try { exact hq₂ q h₂ }) <;>
      (try { exact hq₃ q h₂ }) <;>
      (try { exact hq₄ q h₂ }) <;>
      (try { exact hq₅ q h₂ })
  · -- Prove the covering property for all k ∈ [700, 800)
    intro k hk₁ hk₂
    have h_part : (700 ≤ k ∧ k < 720) ∨ (720 ≤ k ∧ k < 740) ∨ (740 ≤ k ∧ k < 760) ∨ (760 ≤ k ∧ k < 780) ∨ (780 ≤ k ∧ k < 800) := k_partition_700_799 k hk₁ hk₂
    rcases h_part with (⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩ | ⟨hk₁', hk₂'⟩)
    · -- Case 700 ≤ k < 720
      have h₁ := hc₁ k hk₁' hk₂'
      have h₂ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₁
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply List.all_congr rfl
          intro j hj
          have h₅ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            rw [List.all_eq_true] at h₃
            exact h₃ j hj
          have h₆ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₇ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₅
            have h₈ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
              -- If qs₁ has a witness, then the concatenated list also has it
              have h₉ : qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₇
              have h₁₀ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
                rw [List.any_append] at h₉ ⊢
                simp [h₉]
                <;> aesop
              exact h₁₀
            exact h₈
          rw [h₆]
        exact h₄
      exact h₂
    · -- Case 720 ≤ k < 740
      have h₁ := hc₂ k hk₁' hk₂'
      have h₂ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₁
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply List.all_congr rfl
          intro j hj
          have h₅ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            rw [List.all_eq_true] at h₃
            exact h₃ j hj
          have h₆ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₇ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₅
            have h₈ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
              have h₉ : qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₇
              have h₁₀ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
                rw [List.any_append] at *
                simp [List.any_append] at h₉ ⊢
                <;> aesop
              exact h₁₀
            exact h₈
          rw [h₆]
        exact h₄
      exact h₂
    · -- Case 740 ≤ k < 760
      have h₁ := hc₃ k hk₁' hk₂'
      have h₂ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₁
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply List.all_congr rfl
          intro j hj
          have h₅ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            rw [List.all_eq_true] at h₃
            exact h₃ j hj
          have h₆ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₇ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₅
            have h₈ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
              have h₉ : qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₇
              have h₁₀ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
                rw [List.any_append] at *
                simp [List.any_append] at h₉ ⊢
                <;> aesop
              exact h₁₀
            exact h₈
          rw [h₆]
        exact h₄
      exact h₂
    · -- Case 760 ≤ k < 780
      have h₁ := hc₄ k hk₁' hk₂'
      have h₂ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₁
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply List.all_congr rfl
          intro j hj
          have h₅ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            rw [List.all_eq_true] at h₃
            exact h₃ j hj
          have h₆ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₇ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₅
            have h₈ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
              have h₉ : qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₇
              have h₁₀ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
                rw [List.any_append] at *
                simp [List.any_append] at h₉ ⊢
                <;> aesop
              exact h₁₀
            exact h₈
          rw [h₆]
        exact h₄
      exact h₂
    · -- Case 780 ≤ k < 800
      have h₁ := hc₅ k hk₁' hk₂'
      have h₂ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₅.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₁
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply List.all_congr rfl
          intro j hj
          have h₅ : qs₅.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            rw [List.all_eq_true] at h₃
            exact h₃ j hj
          have h₆ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
            have h₇ : qs₅.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₅
            have h₈ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
              have h₉ : qs₅.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := h₇
              have h₁₀ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true := by
                rw [List.any_append] at *
                simp [List.any_append] at h₉ ⊢
                <;> aesop
              exact h₁₀
            exact h₈
          rw [h₆]
        exact h₄
      exact h₂

end LeanLab.DtRS1998.DecompF8070