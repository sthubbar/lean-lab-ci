/-
SPLIT of cover_chunk98 for FREE-nv-2 task8225.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The five consecutive leaves each cover one fifth
of the target interval. The assembly is only a range split.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8225

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: First fifth of the interval. Every even offset from 980000000 through 981999998 has a prime small complement in the banded list. -/
theorem leaf_chunk98_0 : ∀ x : ℕ, 980000000 ≤ x → x ≤ 981999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1960 ≤ k := by omega
  have h1 : k ≤ 1963 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 980000000) (x1 := 980499998)
      (lo := 980000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 980500000) (x1 := 980999998)
      (lo := 980500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 981000000) (x1 := 981499998)
      (lo := 981000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 981500000) (x1 := 981999998)
      (lo := 981500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk98_0

/-- LEAF: Second fifth of the interval. Every even offset from 982000000 through 983999998 has a prime small complement in the banded list. -/
theorem leaf_chunk98_1 : ∀ x : ℕ, 982000000 ≤ x → x ≤ 983999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1964 ≤ k := by omega
  have h1 : k ≤ 1967 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 982000000) (x1 := 982499998)
      (lo := 982000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 982500000) (x1 := 982999998)
      (lo := 982500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 983000000) (x1 := 983499998)
      (lo := 983000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 983500000) (x1 := 983999998)
      (lo := 983500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk98_1

/-- LEAF: Third fifth of the interval. Every even offset from 984000000 through 985999998 has a prime small complement in the banded list. -/
theorem leaf_chunk98_2 : ∀ x : ℕ, 984000000 ≤ x → x ≤ 985999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1968 ≤ k := by omega
  have h1 : k ≤ 1971 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 984000000) (x1 := 984499998)
      (lo := 984000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 984500000) (x1 := 984999998)
      (lo := 984500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 985000000) (x1 := 985499998)
      (lo := 985000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 985500000) (x1 := 985999998)
      (lo := 985500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk98_2

/-- LEAF: Fourth fifth of the interval. Every even offset from 986000000 through 987999998 has a prime small complement in the banded list. -/
theorem leaf_chunk98_3 : ∀ x : ℕ, 986000000 ≤ x → x ≤ 987999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1972 ≤ k := by omega
  have h1 : k ≤ 1975 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 986000000) (x1 := 986499998)
      (lo := 986000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 986500000) (x1 := 986999998)
      (lo := 986500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 987000000) (x1 := 987499998)
      (lo := 987000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 987500000) (x1 := 987999998)
      (lo := 987500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk98_3

/-- LEAF: Fifth fifth of the interval. Every even offset from 988000000 through 989999998 has a prime small complement in the banded list. -/
theorem leaf_chunk98_4 : ∀ x : ℕ, 988000000 ≤ x → x ≤ 989999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 1976 ≤ k := by omega
  have h1 : k ≤ 1979 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 988000000) (x1 := 988499998)
      (lo := 988000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 988500000) (x1 := 988999998)
      (lo := 988500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 989000000) (x1 := 989499998)
      (lo := 989000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 989500000) (x1 := 989999998)
      (lo := 989500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk98_4

/-- Assembly of the five consecutive fifth-interval leaves. -/
theorem cover_chunk98_F8225 : ∀ x : ℕ, 980000000 ≤ x → x ≤ 989999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 981999998
  · exact leaf_chunk98_0 x hlo h1 he
  · by_cases h2 : x ≤ 983999998
    · exact leaf_chunk98_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 985999998
      · exact leaf_chunk98_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 987999998
        · exact leaf_chunk98_3 x (by omega) h4 he
        · exact leaf_chunk98_4 x (by omega) hhi he

#print axioms cover_chunk98_F8225

end LeanLab.DtRS1998.DecompF8225
