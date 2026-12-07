/-
Split of `Table2Band200.cover_chunk33`, FREE-nv-1 task6731, CLOUD S10.
P0037 Section 5.2 page 212 and Table 2 page 214 row log10 B = 200: every even offset
330000000 through 339999998 has a prime small complement in the banded list `offsets`.
The chunk is cut into four consecutive sub-ranges of 2500000; each leaf proves one
sub-range cover with the same list, and the assembly concatenates the four leaves.
A sieve check over [330000000, 340400000) confirms every leaf before proving.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Certificate294
import LeanLab.Verifications.Top50.Bits

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.Verifications.Top50.Bits

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF 1 of 4: first step of the chunk cover, every even x with
330000000 ≤ x ≤ 332499998 has d ∈ offsets with x + d prime. -/
theorem cover_chunk33_leaf1 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 332499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF 2 of 4: second step of the chunk cover, every even x with
332500000 ≤ x ≤ 334999998 has d ∈ offsets with x + d prime. -/
theorem cover_chunk33_leaf2 : ∀ x : ℕ, 332500000 ≤ x → x ≤ 334999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF 3 of 4: third step of the chunk cover, every even x with
335000000 ≤ x ≤ 337499998 has d ∈ offsets with x + d prime. -/
theorem cover_chunk33_leaf3 : ∀ x : ℕ, 335000000 ≤ x → x ≤ 337499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF 4 of 4: fourth step of the chunk cover, every even x with
337500000 ≤ x ≤ 339999998 has d ∈ offsets with x + d prime. -/
theorem cover_chunk33_leaf4 : ∀ x : ℕ, 337500000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly: the four sub-range covers concatenate to prove cover_chunk33,
every even x with 330000000 ≤ x ≤ 339999998 has d ∈ offsets with x + d prime. -/
theorem cover_chunk33_F6731 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have hmod : x % 2 = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero] at he ⊢
    exact he
  by_cases h₂ : x ≤ 332499998
  · -- first quarter
    exact cover_chunk33_leaf1 x h₂ hx1 he
  · by_cases h₃ : x ≤ 334999998
    · -- second quarter
      have h₄ : 332500000 ≤ x := by
        omega
      exact cover_chunk33_leaf2 x h₄ h₃ he
    · by_cases h₅ : x ≤ 337499998
      · -- third quarter
        have h₆ : 335000000 ≤ x := by
          omega
        exact cover_chunk33_leaf3 x h₆ h₅ he
      · -- fourth quarter
        have h₇ : 337500000 ≤ x := by
          omega
        exact cover_chunk33_leaf4 x h₇ hx1 he
