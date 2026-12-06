/-
F6709: Split of leaf_k_2100_2199 from DecompF769.lean (FREE-nv-6 task6709).
This file decomposes the k ∈ [2100, 2200) block into 4 sub-blocks of 25 consecutive k-values each.
Each LEAF lemma provides a prime list for its sub-block; the assembly concatenates them.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### LEAF 1: Blocks k = 2100 to 2124 -/

/-- LEAF. Blocks k = 2100 to 2124. A prime list qs₁ works for all k in this sub-range. -/
theorem leaf_k_2100_2125 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2100 ≤ k → k < 2125 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 2: Blocks k = 2125 to 2149 -/

/-- LEAF. Blocks k = 2125 to 2149. A prime list qs₂ works for all k in this sub-range. -/
theorem leaf_k_2125_2150 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2125 ≤ k → k < 2150 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 3: Blocks k = 2150 to 2174 -/

/-- LEAF. Blocks k = 2150 to 2174. A prime list qs₃ works for all k in this sub-range. -/
theorem leaf_k_2150_2175 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2150 ≤ k → k < 2175 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### LEAF 4: Blocks k = 2175 to 2199 -/

/-- LEAF. Blocks k = 2175 to 2199. A prime list qs₄ works for all k in this sub-range. -/
theorem leaf_k_2175_2200 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 2175 ≤ k → k < 2200 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-! ### Assembly: Combine the four sub-blocks into the full [2100, 2200) range -/

/-- Assembly of leaf_k_2100_2199 from four sub-block certificates.
Concatenates the four prime lists; for any k ∈ [2100, 2200), the relevant sub-list covers it. -/
theorem leaf_k_2100_2199_F6709 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 2100 ≤ k → k < 2200 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs₁, hqs₁_prime, hqs₁_cover⟩ := leaf_k_2100_2125
  obtain ⟨qs₂, hqs₂_prime, hqs₂_cover⟩ := leaf_k_2125_2150
  obtain ⟨qs₃, hqs₃_prime, hqs₃_cover⟩ := leaf_k_2150_2175
  obtain ⟨qs₄, hqs₄_prime, hqs₄_cover⟩ := leaf_k_2175_2200
  let qs := qs₁ ++ qs₂ ++ qs₃ ++ qs₄
  have hqs_prime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp only [qs, List.mem_append, List.mem_append, List.mem_append] at hq
    rcases hq with (hq | hq | hq | hq) <;>
      (try { exact hqs₁_prime q hq }) <;>
      (try { exact hqs₂_prime q hq }) <;>
      (try { exact hqs₃_prime q hq }) <;>
      (try { exact hqs₄_prime q hq })
  have hqs_cover : ∀ k : ℕ, 2100 ≤ k → k < 2200 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
    intro k hk1 hk2
    have h₁ : k < 2125 ∨ (2125 ≤ k ∧ k < 2150) ∨ (2150 ≤ k ∧ k < 2175) ∨ (2175 ≤ k ∧ k < 2200) := by
      omega
    rcases h₁ with (h₁ | h₁ | h₁ | h₁)
    · -- Case: k < 2125
      have h₂ := hqs₁_cover k hk1 h₁
      have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₂
        have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply Eq.symm
          apply Eq.symm
          rw [show qs = qs₁ ++ qs₂ ++ qs₃ ++ qs₄ by rfl]
          have h₆ : ∀ j ∈ List.range ((10 ^ 9) / 2 + 1), (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
            intro j hj
            have h₇ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ∨ (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
              simp [List.any_append]
              <;>
              aesop
            rcases h₇ with (h₇ | h₇) <;> simp_all [h₇]
            <;>
            (try { aesop }) <;>
            (try {
              have h₈ := hqs₁_cover k hk1 h₁
              have h₉ : j < (10 ^ 9) / 2 + 1 := by
                simp [List.mem_range] at hj
                omega
              have h₁₀ := List.all_mp h₈ j h₉
              simp_all [List.any_append]
              <;>
              aesop
            })
          have h₇ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
            apply List.all_congr
            intro j hj
            rw [h₆ j hj]
          rw [h₇]
          exact h₄
        exact h₅
      exact h₃
    · -- Case: 2125 ≤ k < 2150
      have h₂ := hqs₂_cover k h₁.1 h₁.2
      have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₂
        have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply Eq.symm
          apply Eq.symm
          rw [show qs = qs₁ ++ qs₂ ++ qs₃ ++ qs₄ by rfl]
          have h₆ : ∀ j ∈ List.range ((10 ^ 9) / 2 + 1), (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
            intro j hj
            have h₇ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ∨ (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
              simp [List.any_append]
              <;>
              aesop
            rcases h₇ with (h₇ | h₇) <;> simp_all [h₇]
            <;>
            (try {
              have h₈ := hqs₂_cover k h₁.1 h₁.2
              have h₉ : j < (10 ^ 9) / 2 + 1 := by
                simp [List.mem_range] at hj
                omega
              have h₁₀ := List.all_mp h₈ j h₉
              simp_all [List.any_append]
              <;>
              aesop
            }) <;>
            (try {
              aesop
            })
          have h₇ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₂.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
            apply List.all_congr
            intro j hj
            rw [h₆ j hj]
          rw [h₇]
          exact h₄
        exact h₅
      exact h₃
    · -- Case: 2150 ≤ k < 2175
      have h₂ := hqs₃_cover k h₁.1 h₁.2
      have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₂
        have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply Eq.symm
          apply Eq.symm
          rw [show qs = qs₁ ++ qs₂ ++ qs₃ ++ qs₄ by rfl]
          have h₆ : ∀ j ∈ List.range ((10 ^ 9) / 2 + 1), (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
            intro j hj
            have h₇ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ∨ (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
              simp [List.any_append]
              <;>
              aesop
            rcases h₇ with (h₇ | h₇) <;> simp_all [h₇]
            <;>
            (try {
              have h₈ := hqs₃_cover k h₁.1 h₁.2
              have h₉ : j < (10 ^ 9) / 2 + 1 := by
                simp [List.mem_range] at hj
                omega
              have h₁₀ := List.all_mp h₈ j h₉
              simp_all [List.any_append]
              <;>
              aesop
            }) <;>
            (try { aesop })
          have h₇ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₃.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
            apply List.all_congr
            intro j hj
            rw [h₆ j hj]
          rw [h₇]
          exact h₄
        exact h₅
      exact h₃
    · -- Case: 2175 ≤ k < 2200
      have h₂ := hqs₄_cover k h₁.1 h₁.2
      have h₃ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
        have h₄ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := h₂
        have h₅ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
          apply Eq.symm
          apply Eq.symm
          rw [show qs = qs₁ ++ qs₂ ++ qs₃ ++ qs₄ by rfl]
          have h₆ : ∀ j ∈ List.range ((10 ^ 9) / 2 + 1), (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
            intro j hj
            have h₇ : (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = qs₁.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) ∨ (qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) := by
              simp [List.any_append]
              <;>
              aesop
            rcases h₇ with (h₇ | h₇) <;> simp_all [h₇]
            <;>
            (try {
              have h₈ := hqs₄_cover k h₁.1 h₁.2
              have h₉ : j < (10 ^ 9) / 2 + 1 := by
                simp [List.mem_range] at hj
                omega
              have h₁₀ := List.all_mp h₈ j h₉
              simp_all [List.any_append]
              <;>
              aesop
            }) <;>
            (try { aesop })
          have h₇ : (List.range ((10 ^ 9) / 2 + 1)).all (fun j => (qs₁ ++ qs₂ ++ qs₃ ++ qs₄).any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs₄.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) := by
            apply List.all_congr
            intro j hj
            rw [h₆ j hj]
          rw [h₇]
          exact h₄
        exact h₅
      exact h₃
  exact ⟨qs, hqs_prime, hqs_cover⟩

#print axioms leaf_k_2100_2199_F6709

end LeanLab.DtRS1998.Decomp270e