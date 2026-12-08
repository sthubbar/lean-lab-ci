/-
AI wrote this Lean code for FREE-nv-10 task6734.
This file SPLITS the open claim `cover_chunk36` of Table2Band200Leaves.lean:
every even offset from 360000000 through 369999998 has a prime small complement
in the banded list of Table 2 page 214 row 200.
The chunk divides into four strict sub-ranges of 2500000; each leaf is assembled
from the five kernel checked windows of 500000 that tile it, in the style of
Table2Band200Chunk1.lean. The assembly is proved from the leaves with no admitted step.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6734

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF 1 of 4. The F recurrence for the banded list of Table 2
page 214 row 200: every even offset from 360000000 through 362499998 has a prime small
complement in the list. This is one quarter of the chunk, a strict sub-range of
the target, assembled from the 5 kernel checked windows of 500000 that
tile it. -/
theorem decompF6734_leaf_720_724 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 362499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 720 ≤ k := by omega
  have h2 : k ≤ 724 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 360000000) (x1 := 360499998) (lo := 360000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 360500000) (x1 := 360999998) (lo := 360500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 361000000) (x1 := 361499998) (lo := 361000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 361500000) (x1 := 361999998) (lo := 361500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 362000000) (x1 := 362499998) (lo := 362000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))

/-- LEAF 2 of 4. The F recurrence for the banded list of Table 2
page 214 row 200: every even offset from 362500000 through 364999998 has a prime small
complement in the list. This is one quarter of the chunk, a strict sub-range of
the target, assembled from the 5 kernel checked windows of 500000 that
tile it. -/
theorem decompF6734_leaf_725_729 : ∀ x : ℕ, 362500000 ≤ x → x ≤ 364999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 725 ≤ k := by omega
  have h2 : k ≤ 729 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 362500000) (x1 := 362999998) (lo := 362500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 363000000) (x1 := 363499998) (lo := 363000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 363500000) (x1 := 363999998) (lo := 363500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 364000000) (x1 := 364499998) (lo := 364000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 364500000) (x1 := 364999998) (lo := 364500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))

/-- LEAF 3 of 4. The F recurrence for the banded list of Table 2
page 214 row 200: every even offset from 365000000 through 367499998 has a prime small
complement in the list. This is one quarter of the chunk, a strict sub-range of
the target, assembled from the 5 kernel checked windows of 500000 that
tile it. -/
theorem decompF6734_leaf_730_734 : ∀ x : ℕ, 365000000 ≤ x → x ≤ 367499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 730 ≤ k := by omega
  have h2 : k ≤ 734 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 365000000) (x1 := 365499998) (lo := 365000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 365500000) (x1 := 365999998) (lo := 365500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 366000000) (x1 := 366499998) (lo := 366000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 366500000) (x1 := 366999998) (lo := 366500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 367000000) (x1 := 367499998) (lo := 367000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))

/-- LEAF 4 of 4. The F recurrence for the banded list of Table 2
page 214 row 200: every even offset from 367500000 through 369999998 has a prime small
complement in the list. This is one quarter of the chunk, a strict sub-range of
the target, assembled from the 5 kernel checked windows of 500000 that
tile it. -/
theorem decompF6734_leaf_735_739 : ∀ x : ℕ, 367500000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 735 ≤ k := by omega
  have h2 : k ≤ 739 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 367500000) (x1 := 367999998) (lo := 367500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 368000000) (x1 := 368499998) (lo := 368000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 368500000) (x1 := 368999998) (lo := 368500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 369000000) (x1 := 369499998) (lo := 369000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 369500000) (x1 := 369999998) (lo := 369500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))

/-- ASSEMBLY. The full statement of `cover_chunk36` from Table2Band200Leaves.lean,
proved from the four LEAF statements above with no admitted step: every even offset from
360000000 through 369999998 has a prime small complement in the banded list of
Table 2 page 214 row 200. -/
theorem cover_chunk36_F6734 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 144 ≤ k := by omega
  have h2 : k ≤ 147 := by omega
  interval_cases k
  · exact decompF6734_leaf_720_724 x (by omega) (by omega) he
  · exact decompF6734_leaf_725_729 x (by omega) (by omega) he
  · exact decompF6734_leaf_730_734 x (by omega) (by omega) he
  · exact decompF6734_leaf_735_739 x (by omega) (by omega) he

#print axioms decompF6734_leaf_720_724
#print axioms decompF6734_leaf_725_729
#print axioms decompF6734_leaf_730_734
#print axioms decompF6734_leaf_735_739
#print axioms cover_chunk36_F6734

end LeanLab.DtRS1998.DecompF6734
