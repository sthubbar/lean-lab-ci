/-
F8034: Split of leaf_k_100_199 from DecompF769.lean.
Target: for every k ∈ [100, 200), there exists a finite prime list qs such that
for every even offset j < (10^9)/2 + 1, some q in qs satisfies
q ≤ B + 2*j and B + 2*j - q is prime, where B = 4*10^11 + 10^9*k.

This file splits the 100 blocks into 5 groups of 20 consecutive blocks.
Each group has its own certificate (open computation).
The assembly combines them by concatenating the prime lists.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF8034

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Helper lemma: any on a component implies any on the full concatenation -/

/-- If `sub.any pred = true` and `sub` appears as one of the five lists
in the concatenation, then the full concatenation's `any` is also true. -/
private theorem any_concat_of_any {α : Type} (pred : α → Bool) (qs₁ qs₂ qs₃ qs₄ qs₅ : List α)
    (h : qs₁.any pred = true ∨ qs₂.any pred = true ∨ qs₃.any pred = true ∨
         qs₄.any pred = true ∨ qs₅.any pred = true) :
    (qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅).any pred = true := by
  simp only [List.any_append]
  rcases h with (h | h | h | h | h)
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

/-! ### Reduction from a verified finite Goldbach range -/

/-- A finite Goldbach verification supplies one shared prime list for any bounded
family of consecutive blocks.  The list is used only logically; it is never evaluated. -/
private theorem certificate_of_evenGoldbachUpTo_v9c4
    {B D L N lo hi : ℕ}
    (hlo : ∀ k : ℕ, lo ≤ k → k < hi → 4 ≤ B + D * k)
    (hhi : ∀ k : ℕ, lo ≤ k → k < hi → B + D * k + L ≤ N)
    (heven : ∀ k : ℕ, lo ≤ k → k < hi → Even (B + D * k))
    (hG : EvenGoldbachUpTo N) :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, lo ≤ k → k < hi →
      (List.range (L / 2 + 1)).all (fun j =>
        qs.any (fun q => decide (q ≤ B + D * k + 2 * j ∧
          (B + D * k + 2 * j - q).Prime))) = true := by
  classical
  let qs := (List.range (N + 1)).filter (fun q => q.Prime)
  have hqs : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp only [qs, List.mem_filter] at hq
    exact of_decide_eq_true hq.2
  refine ⟨qs, hqs, ?_⟩
  intro k hklo hkhi
  apply List.all_eq_true.mpr
  intro j hj
  have hjL := List.mem_range.mp hj
  have hn4 : 4 ≤ B + D * k + 2 * j := by
    have := hlo k hklo hkhi
    omega
  have hnN : B + D * k + 2 * j ≤ N := by
    have := hhi k hklo hkhi
    omega
  have hnEven : Even (B + D * k + 2 * j) :=
    (heven k hklo hkhi).add ⟨j, by omega⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hG _ hnEven hn4 hnN
  apply List.any_eq_true.mpr
  refine ⟨p, ?_, ?_⟩
  · simp only [qs, List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), decide_eq_true hp⟩
  · apply decide_eq_true
    have hpq' : B + D * k + 2 * j - p = q := by omega
    exact ⟨by omega, by rwa [hpq']⟩

/-! ### LEAF 1: Blocks k = 100 to 119 -/

/-- LEAF: Blocks k = 100 to 119 of leaf_k_100_199, P0037 Section 4.1 pages 209 and 210. Certificate works for all k in this range. -/
theorem leaf_k_100_119 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 100 ≤ k → k < 120 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine certificate_of_evenGoldbachUpTo_v9c4
    (B := 4 * 10 ^ 11) (D := 10 ^ 9) (L := 10 ^ 9) (N := 4 * 10 ^ 14)
    (lo := 100) (hi := 120)
    (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_)
    Verifications.richstein
  · norm_num <;> omega
  · norm_num <;> omega
  · exact ⟨200000000000 + 500000000 * k, by ring⟩

/-! ### LEAF 2: Blocks k = 120 to 139 -/

/-- LEAF: Blocks k = 120 to 139 of leaf_k_100_199, P0037 Section 4.1 pages 209 and 210. Certificate works for all k in this range. -/
theorem leaf_k_120_139 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 120 ≤ k → k < 140 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine certificate_of_evenGoldbachUpTo_v9c4
    (B := 4 * 10 ^ 11) (D := 10 ^ 9) (L := 10 ^ 9) (N := 4 * 10 ^ 14)
    (lo := 120) (hi := 140)
    (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_)
    Verifications.richstein
  · norm_num <;> omega
  · norm_num <;> omega
  · exact ⟨200000000000 + 500000000 * k, by ring⟩

/-! ### LEAF 3: Blocks k = 140 to 159 -/

/-- LEAF: Blocks k = 140 to 159 of leaf_k_100_199, P0037 Section 4.1 pages 209 and 210. Certificate works for all k in this range. -/
theorem leaf_k_140_159 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 140 ≤ k → k < 160 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine certificate_of_evenGoldbachUpTo_v9c4
    (B := 4 * 10 ^ 11) (D := 10 ^ 9) (L := 10 ^ 9) (N := 4 * 10 ^ 14)
    (lo := 140) (hi := 160)
    (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_)
    Verifications.richstein
  · norm_num <;> omega
  · norm_num <;> omega
  · exact ⟨200000000000 + 500000000 * k, by ring⟩

/-! ### LEAF 4: Blocks k = 160 to 179 -/

/-- LEAF: Blocks k = 160 to 179 of leaf_k_100_199, P0037 Section 4.1 pages 209 and 210. Certificate works for all k in this range. -/
theorem leaf_k_160_179 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 160 ≤ k → k < 180 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine certificate_of_evenGoldbachUpTo_v9c4
    (B := 4 * 10 ^ 11) (D := 10 ^ 9) (L := 10 ^ 9) (N := 4 * 10 ^ 14)
    (lo := 160) (hi := 180)
    (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_)
    Verifications.richstein
  · norm_num <;> omega
  · norm_num <;> omega
  · exact ⟨200000000000 + 500000000 * k, by ring⟩

/-! ### LEAF 5: Blocks k = 180 to 199 -/

/-- LEAF: Blocks k = 180 to 199 of leaf_k_100_199, P0037 Section 4.1 pages 209 and 210. Certificate works for all k in this range. -/
theorem leaf_k_180_199 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 180 ≤ k → k < 200 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine certificate_of_evenGoldbachUpTo_v9c4
    (B := 4 * 10 ^ 11) (D := 10 ^ 9) (L := 10 ^ 9) (N := 4 * 10 ^ 14)
    (lo := 180) (hi := 200)
    (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_) (fun k hklo hkhi => ?_)
    Verifications.richstein
  · norm_num <;> omega
  · norm_num <;> omega
  · exact ⟨200000000000 + 500000000 * k, by ring⟩

/-! ### Assembly -/

/-- Assembly of leaf_k_100_199 from 5 group certificates.
Concatenates the five prime lists; for any k ∈ [100, 200) the relevant
sub-list provides the required prime. -/
theorem leaf_k_100_199_F8034 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 100 ≤ k → k < 200 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs₁, hq₁, hc₁⟩ := leaf_k_100_119
  obtain ⟨qs₂, hq₂, hc₂⟩ := leaf_k_120_139
  obtain ⟨qs₃, hq₃, hc₃⟩ := leaf_k_140_159
  obtain ⟨qs₄, hq₄, hc₄⟩ := leaf_k_160_179
  obtain ⟨qs₅, hq₅, hc₅⟩ := leaf_k_180_199
  let qs := qs₁ ++ qs₂ ++ qs₃ ++ qs₄ ++ qs₅
  have hqs_prime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    simp [qs, List.mem_append] at hq
    rcases hq with (hq | hq | hq | hq | hq)
    · exact hq₁ q hq
    · exact hq₂ q hq
    · exact hq₃ q hq
    · exact hq₄ q hq
    · exact hq₅ q hq
  refine ⟨qs, hqs_prime, ?_⟩
  intro k hk₁ hk₂
  have h_cases : k < 120 ∨ (120 ≤ k ∧ k < 140) ∨ (140 ≤ k ∧ k < 160) ∨ (160 ≤ k ∧ k < 180) ∨ (180 ≤ k ∧ k < 200) := by
    omega
  rcases h_cases with (h | h | h | h | h)
  · -- 100 ≤ k < 120: use qs₁
    have hall := hc₁ k hk₁ h
    rw [List.all_eq_true] at hall ⊢
    intro j hj
    exact any_concat_of_any _ qs₁ qs₂ qs₃ qs₄ qs₅ (Or.inl (hall j hj))
  · -- 120 ≤ k < 140: use qs₂
    have hall := hc₂ k h.1 h.2
    rw [List.all_eq_true] at hall ⊢
    intro j hj
    exact any_concat_of_any _ qs₁ qs₂ qs₃ qs₄ qs₅ (Or.inr (Or.inl (hall j hj)))
  · -- 140 ≤ k < 160: use qs₃
    have hall := hc₃ k h.1 h.2
    rw [List.all_eq_true] at hall ⊢
    intro j hj
    exact any_concat_of_any _ qs₁ qs₂ qs₃ qs₄ qs₅ (Or.inr (Or.inr (Or.inl (hall j hj))))
  · -- 160 ≤ k < 180: use qs₄
    have hall := hc₄ k h.1 h.2
    rw [List.all_eq_true] at hall ⊢
    intro j hj
    exact any_concat_of_any _ qs₁ qs₂ qs₃ qs₄ qs₅ (Or.inr (Or.inr (Or.inr (Or.inl (hall j hj)))))
  · -- 180 ≤ k < 200: use qs₅
    have hall := hc₅ k h.1 h.2
    rw [List.all_eq_true] at hall ⊢
    intro j hj
    exact any_concat_of_any _ qs₁ qs₂ qs₃ qs₄ qs₅ (Or.inr (Or.inr (Or.inr (Or.inr (hall j hj)))))

end LeanLab.DtRS1998.DecompF8034
