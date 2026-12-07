/-
Split of `cover_chunk25` from `Table2Band200Leaves.lean` into two half-domain coverage leaves for FREE-nv-4 task6723.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First half of chunk 25: every even offset from 250000000 through 254999998 has a prime small complement in the banded list. This is half of the cover_chunk25 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk25_first_half : ∀ x : ℕ, 250000000 ≤ x → x ≤ 254999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 500 ≤ k := by omega
  have h1 : k ≤ 509 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 250000000) (x1 := 250499998)
      (lo := 250000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 250500000) (x1 := 250999998)
      (lo := 250500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 251000000) (x1 := 251499998)
      (lo := 251000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 251500000) (x1 := 251999998)
      (lo := 251500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 252000000) (x1 := 252499998)
      (lo := 252000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 252500000) (x1 := 252999998)
      (lo := 252500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 253000000) (x1 := 253499998)
      (lo := 253000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 253500000) (x1 := 253999998)
      (lo := 253500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 254000000) (x1 := 254499998)
      (lo := 254000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 254500000) (x1 := 254999998)
      (lo := 254500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk25_first_half

/-- LEAF: Second half of chunk 25: every even offset from 255000000 through 259999998 has a prime small complement in the banded list. This is half of the cover_chunk25 domain, hence strictly easier than the full statement. -/
theorem leaf_chunk25_second_half : ∀ x : ℕ, 255000000 ≤ x → x ≤ 259999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 510 ≤ k := by omega
  have h1 : k ≤ 519 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 255000000) (x1 := 255499998)
      (lo := 255000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 255500000) (x1 := 255999998)
      (lo := 255500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 256000000) (x1 := 256499998)
      (lo := 256000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 256500000) (x1 := 256999998)
      (lo := 256500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 257000000) (x1 := 257499998)
      (lo := 257000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 257500000) (x1 := 257999998)
      (lo := 257500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 258000000) (x1 := 258499998)
      (lo := 258000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 258500000) (x1 := 258999998)
      (lo := 258500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 259000000) (x1 := 259499998)
      (lo := 259000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 259500000) (x1 := 259999998)
      (lo := 259500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk25_second_half

/-- Assembly of the split of cover_chunk25: the two half-domain leaves cover the whole range by a single case split on whether x is below the midpoint, and each leaf is applied with its own range hypotheses. No sorry appears in the assembly. -/
theorem cover_chunk25_F6723 : ∀ x : ℕ, 250000000 ≤ x → x ≤ 259999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 254999998 ∨ 255000000 ≤ x := by
    by_cases h₂ : x ≤ 254999998
    · exact Or.inl h₂
    · have h₃ : 254999999 ≤ x := by omega
      have h₄ : 255000000 ≤ x := by
        by_contra h₄
        have h₅ : x ≤ 254999999 := by omega
        have h₆ : x = 254999999 := by omega
        rw [h₆] at he
        norm_num at he
        <;> omega
      exact Or.inr h₄
  cases h with
  | inl h =>
    exact leaf_chunk25_first_half x hx0 (by omega) he
  | inr h =>
    exact leaf_chunk25_second_half x h hx1 he

#print axioms cover_chunk25_F6723

end LeanLab.DtRS1998.Table2Band200
