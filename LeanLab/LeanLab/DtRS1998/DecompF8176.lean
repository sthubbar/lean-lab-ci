/-
SPLIT of cover_chunk76 from Table2Band200Leaves.lean, FREE-nv-2 task8176.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The five leaves partition the target interval into
consecutive blocks of width 2000000.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: Step 1 of 5. Every even offset from 760000000 through 761999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_0 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 761999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1520 ≤ k := by omega
  have h2 : k ≤ 1523 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 760000000) (x1 := 760499998) (lo := 760000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 760500000) (x1 := 760999998) (lo := 760500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 761000000) (x1 := 761499998) (lo := 761000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 761500000) (x1 := 761999998) (lo := 761500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 2 of 5. Every even offset from 762000000 through 763999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_1 : ∀ x : ℕ, 762000000 ≤ x → x ≤ 763999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1524 ≤ k := by omega
  have h2 : k ≤ 1527 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 762000000) (x1 := 762499998) (lo := 762000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 762500000) (x1 := 762999998) (lo := 762500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 763000000) (x1 := 763499998) (lo := 763000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 763500000) (x1 := 763999998) (lo := 763500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 3 of 5. Every even offset from 764000000 through 765999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_2 : ∀ x : ℕ, 764000000 ≤ x → x ≤ 765999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1528 ≤ k := by omega
  have h2 : k ≤ 1531 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 764000000) (x1 := 764499998) (lo := 764000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 764500000) (x1 := 764999998) (lo := 764500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 765000000) (x1 := 765499998) (lo := 765000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 765500000) (x1 := 765999998) (lo := 765500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 4 of 5. Every even offset from 766000000 through 767999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_3 : ∀ x : ℕ, 766000000 ≤ x → x ≤ 767999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1532 ≤ k := by omega
  have h2 : k ≤ 1535 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 766000000) (x1 := 766499998) (lo := 766000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 766500000) (x1 := 766999998) (lo := 766500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 767000000) (x1 := 767499998) (lo := 767000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 767500000) (x1 := 767999998) (lo := 767500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 5 of 5. Every even offset from 768000000 through 769999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_4 : ∀ x : ℕ, 768000000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1536 ≤ k := by omega
  have h2 : k ≤ 1539 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 768000000) (x1 := 768499998) (lo := 768000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 768500000) (x1 := 768999998) (lo := 768500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 769000000) (x1 := 769499998) (lo := 769000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 769500000) (x1 := 769999998) (lo := 769500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the five consecutive leaves. Their ranges cover every even
offset from 760000000 through 769999998. -/
theorem cover_chunk76_F8176 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 769999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 761999998
  · exact leaf_chunk76_0 x hlo h1 he
  · by_cases h2 : x ≤ 763999998
    · exact leaf_chunk76_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 765999998
      · exact leaf_chunk76_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 767999998
        · exact leaf_chunk76_3 x (by omega) h4 he
        · exact leaf_chunk76_4 x (by omega) hhi he

#print axioms cover_chunk76_F8176

end LeanLab.DtRS1998.Table2Band200
