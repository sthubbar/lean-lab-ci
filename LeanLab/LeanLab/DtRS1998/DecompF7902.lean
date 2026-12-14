/-
Split of `leaf_chunk50_3` from `DecompF6769.lean` (FREE-nv-6 task6769) into four quarter-domain coverage leaves for FREE-nv-6 task7902.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2 page 214, row log10 B = 200.
The target domain is the even offsets 506000000 through 507999998; each leaf covers one quarter of it, hence is strictly easier.
The assembly `leaf_chunk50_3_F7902` is proved from the leaves with no sorry. The leaves remain OPEN for other workers.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6769

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First quarter coverage estimate for leaf_chunk50_3: every even x with 506000000 <= x <= 506499998 has some banded-list offset d such that x + d is prime. A quarter of the target domain, hence strictly easier than leaf_chunk50_3. -/
theorem leaf_chunk50_3_F7902_q1 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 506499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 506000000) (x1 := 506499998) (lo := 506000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Second quarter coverage estimate for leaf_chunk50_3: every even x with 506500000 ≤ x ≤ 506999998 has some banded-list offset d such that x + d is prime. A quarter of the target domain, hence strictly easier than leaf_chunk50_3. -/
theorem leaf_chunk50_3_F7902_q2 : ∀ x : ℕ, 506500000 ≤ x → x ≤ 506999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 506500000) (x1 := 506999998) (lo := 506500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Third quarter coverage estimate for leaf_chunk50_3: every even x with 507000000 ≤ x ≤ 507499998 has some banded-list offset d such that x + d is prime. A quarter of the target domain, hence strictly easier than leaf_chunk50_3. -/
theorem leaf_chunk50_3_F7902_q3 : ∀ x : ℕ, 507000000 ≤ x → x ≤ 507499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 507000000) (x1 := 507499998) (lo := 507000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Fourth quarter coverage estimate for leaf_chunk50_3: every even x with 507500000 ≤ x ≤ 507999998 has some banded-list offset d such that x + d is prime. A quarter of the target domain, hence strictly easier than leaf_chunk50_3. -/
theorem leaf_chunk50_3_F7902_q4 : ∀ x : ℕ, 507500000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 507500000) (x1 := 507999998) (lo := 507500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of leaf_chunk50_3: the four quarter-domain leaves cover the whole range by case splits on the quarter boundaries, and each leaf is applied with its own range hypotheses. No sorry appears in the assembly. -/
theorem leaf_chunk50_3_F7902 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 506499998 ∨ 506500000 ≤ x := by
    by_cases h₂ : x ≤ 506499998
    · exact Or.inl h₂
    · have h₃ : 506499999 ≤ x := by omega
      have h₄ : 506500000 ≤ x := by
        by_contra h₄
        have h₅ : x ≤ 506499999 := by omega
        have h₆ : x = 506499999 := by omega
        rw [h₆] at he
        norm_num at he
        <;> omega
      exact Or.inr h₄
  cases h₁ with
  | inl h₁ =>
    -- First quarter: 506000000 <= x <= 506499998
    exact leaf_chunk50_3_F7902_q1 x hlo (by omega) he
  | inr h₁ =>
    -- 506500000 <= x <= 507999998
    have h₂ : x ≤ 506999998 ∨ 507000000 ≤ x := by
      by_cases h₃ : x ≤ 506999998
      · exact Or.inl h₃
      · have h₄ : 506999999 ≤ x := by omega
        have h₅ : 507000000 ≤ x := by
          by_contra h₅
          have h₆ : x ≤ 506999999 := by omega
          have h₇ : x = 506999999 := by omega
          rw [h₇] at he
          norm_num at he
          <;> omega
        exact Or.inr h₅
    cases h₂ with
    | inl h₂ =>
      -- Second quarter: 506500000 <= x <= 506999998
      exact leaf_chunk50_3_F7902_q2 x h₁ (by omega) he
    | inr h₂ =>
      -- 507000000 <= x <= 507999998
      have h₃ : x ≤ 507499998 ∨ 507500000 ≤ x := by
        by_cases h₄ : x ≤ 507499998
        · exact Or.inl h₄
        · have h₅ : 507499999 ≤ x := by omega
          have h₆ : 507500000 ≤ x := by
            by_contra h₆
            have h₇ : x ≤ 507499999 := by omega
            have h₈ : x = 507499999 := by omega
            rw [h₈] at he
            norm_num at he
            <;> omega
          exact Or.inr h₆
      cases h₃ with
      | inl h₃ =>
        -- Third quarter: 507000000 <= x <= 507499998
        exact leaf_chunk50_3_F7902_q3 x h₂ (by omega) he
      | inr h₃ =>
        -- Fourth quarter: 507500000 <= x <= 507999998
        exact leaf_chunk50_3_F7902_q4 x h₃ hhi he

#print axioms leaf_chunk50_3_F7902

end LeanLab.DtRS1998.Table2Band200
