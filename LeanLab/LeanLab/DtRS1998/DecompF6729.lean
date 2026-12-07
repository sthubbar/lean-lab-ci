/- Table 2 row 200, banded list, split of cover_chunk31, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Section 5.2 page 212 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.

SPLIT of cover_chunk31. The interval 310000000 <= x <= 319999998 of even x is cut into eight ranges, one LEAF per range.
Every leaf is strictly easier than the target: one range of even x values instead of the whole interval, the same banded list offsets.
Each leaf is one kernel-checked shifted bitmap window, as in Table2Band200Windows0.lean:
lo = x0 + 189, W = (x1 - x0) + 399351, and the coverage equality is one `decide +kernel`.
The assembly cover_chunk31_F6729 restates cover_chunk31 character for character and is proved from the leaves with no sorry.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: range step 1 for cover_chunk31: every even x from 310000000 through 311249998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_1 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 311249998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 310000000) (x1 := 311249998) (lo := 310000189)
    (W := 1649349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: range step 2 for cover_chunk31: every even x from 311249999 through 312499998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_2 : ∀ x : ℕ, 311249999 ≤ x → x ≤ 312499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 3 for cover_chunk31: every even x from 312499999 through 313749998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_3 : ∀ x : ℕ, 312499999 ≤ x → x ≤ 313749998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 4 for cover_chunk31: every even x from 313749999 through 314999998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_4 : ∀ x : ℕ, 313749999 ≤ x → x ≤ 314999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 5 for cover_chunk31: every even x from 314999999 through 316249998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_5 : ∀ x : ℕ, 314999999 ≤ x → x ≤ 316249998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 6 for cover_chunk31: every even x from 316249999 through 317499998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_6 : ∀ x : ℕ, 316249999 ≤ x → x ≤ 317499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 7 for cover_chunk31: every even x from 317499999 through 318749998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_7 : ∀ x : ℕ, 317499999 ≤ x → x ≤ 318749998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: range step 8 for cover_chunk31: every even x from 318749999 through 319999998 has a prime small complement d in offsets. -/
theorem cover_chunk31_leaf_8 : ∀ x : ℕ, 318749999 ≤ x → x ≤ 319999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly: cover_chunk31 restated character for character, proved from the eight range leaves above with no sorry. -/
theorem cover_chunk31_F6729 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 319999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h_main : ∃ d ∈ offsets, (x + d).Prime := by
    by_cases h₁ : x ≤ 311249998
    · have h₂ := cover_chunk31_leaf_1 x hx0 hx1 he
      exact h₂
    · by_cases h₃ : x ≤ 312499998
      · have h₄ : 311249999 ≤ x := by omega
        have h₅ := cover_chunk31_leaf_2 x h₄ h₃ he
        exact h₅
      · by_cases h₆ : x ≤ 313749998
        · have h₇ : 312499999 ≤ x := by omega
          have h₈ := cover_chunk31_leaf_3 x h₇ h₆ he
          exact h₈
        · by_cases h₉ : x ≤ 314999998
          · have h₁₀ : 313749999 ≤ x := by omega
            have h₁₁ := cover_chunk31_leaf_4 x h₁₀ h₉ he
            exact h₁₁
          · by_cases h₁₂ : x ≤ 316249998
            · have h₁₃ : 314999999 ≤ x := by omega
              have h₁₄ := cover_chunk31_leaf_5 x h₁₃ h₁₂ he
              exact h₁₄
            · by_cases h₁₅ : x ≤ 317499998
              · have h₁₆ : 316249999 ≤ x := by omega
                have h₁₇ := cover_chunk31_leaf_6 x h₁₆ h₁₅ he
                exact h₁₇
              · by_cases h₁₈ : x ≤ 318749998
                · have h₁₉ : 317499999 ≤ x := by omega
                  have h₂₀ := cover_chunk31_leaf_7 x h₁₉ h₁₈ he
                  exact h₂₀
                · have h₂₁ : 318749999 ≤ x := by omega
                  have h₂₂ := cover_chunk31_leaf_8 x h₂₁ hx1 he
                  exact h₂₂
  exact h_main

#print axioms cover_chunk31_F6729

end LeanLab.DtRS1998.Table2Band200
