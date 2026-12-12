/-
SPLIT of cover_chunk91 from Table2Band200Leaves.lean, FREE-nv-13 task8198.
The interval from 910000000 through 919999998 is divided into five consecutive
blocks of 2000000 offsets. Each block is a finite coverage check on one fifth
of the original domain. The assembly selects the block containing x.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: the first fifth of the chunk, namely every even offset from
910000000 through 911999998, has a prime small complement in the banded list.
This is one fifth of the original coverage domain. -/
theorem cover_chunk91_leaf0 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 911999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1820 ≤ k := by omega
  have h2 : k ≤ 1823 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 910000000) (x1 := 910499998) (lo := 910000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 910500000) (x1 := 910999998) (lo := 910500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 911000000) (x1 := 911499998) (lo := 911000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 911500000) (x1 := 911999998) (lo := 911500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: the second fifth of the chunk, namely every even offset from
912000000 through 913999998, has a prime small complement in the banded list.
This is one fifth of the original coverage domain. -/
theorem cover_chunk91_leaf1 : ∀ x : ℕ, 912000000 ≤ x → x ≤ 913999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: the third fifth of the chunk, namely every even offset from
914000000 through 915999998, has a prime small complement in the banded list.
This is one fifth of the original coverage domain. -/
theorem cover_chunk91_leaf2 : ∀ x : ℕ, 914000000 ≤ x → x ≤ 915999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: the fourth fifth of the chunk, namely every even offset from
916000000 through 917999998, has a prime small complement in the banded list.
This is one fifth of the original coverage domain. -/
theorem cover_chunk91_leaf3 : ∀ x : ℕ, 916000000 ≤ x → x ≤ 917999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: the last fifth of the chunk, namely every even offset from
918000000 through 919999998, has a prime small complement in the banded list.
This is one fifth of the original coverage domain. -/
theorem cover_chunk91_leaf4 : ∀ x : ℕ, 918000000 ≤ x → x ≤ 919999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the five block leaves. A bound case split selects the unique
block containing x. No sorry occurs in this proof. -/
theorem cover_chunk91_F8198 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 919999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit : x ≤ 911999998 ∨
      (912000000 ≤ x ∧ x ≤ 913999998) ∨
      (914000000 ≤ x ∧ x ≤ 915999998) ∨
      (916000000 ≤ x ∧ x ≤ 917999998) ∨
      (918000000 ≤ x ∧ x ≤ 919999998) := by
    omega
  rcases hsplit with h | h | h | h | h
  · exact cover_chunk91_leaf0 x hlo h he
  · exact cover_chunk91_leaf1 x h.1 h.2 he
  · exact cover_chunk91_leaf2 x h.1 h.2 he
  · exact cover_chunk91_leaf3 x h.1 h.2 he
  · exact cover_chunk91_leaf4 x h.1 h.2 he

#eval decide (910000000 ≤ 910000000 ∧ 910000000 ≤ 911999998 ∧ 2 ∣ 910000000)
#eval decide (912000000 ≤ 912000000 ∧ 912000000 ≤ 913999998 ∧ 2 ∣ 912000000)
#eval decide (914000000 ≤ 914000000 ∧ 914000000 ≤ 915999998 ∧ 2 ∣ 914000000)
#eval decide (916000000 ≤ 916000000 ∧ 916000000 ≤ 917999998 ∧ 2 ∣ 916000000)
#eval decide (918000000 ≤ 918000000 ∧ 918000000 ≤ 919999998 ∧ 2 ∣ 918000000)

#print axioms cover_chunk91_F8198

end LeanLab.DtRS1998.Table2Band200
