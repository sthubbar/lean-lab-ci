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

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 760000000 through 760499998. It proves primality
of small complements only. -/
private theorem win8176_760000000 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 760499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 760000000) (x1 := 760499998) (lo := 760000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 760500000 through 760999998. It proves primality
of small complements only. -/
private theorem win8176_760500000 : ∀ x : ℕ, 760500000 ≤ x → x ≤ 760999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 760500000) (x1 := 760999998) (lo := 760500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 761000000 through 761499998. It proves primality
of small complements only. -/
private theorem win8176_761000000 : ∀ x : ℕ, 761000000 ≤ x → x ≤ 761499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 761000000) (x1 := 761499998) (lo := 761000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 761500000 through 761999998. It proves primality
of small complements only. -/
private theorem win8176_761500000 : ∀ x : ℕ, 761500000 ≤ x → x ≤ 761999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 761500000) (x1 := 761999998) (lo := 761500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 1 of 5. Every even offset from 760000000 through 761999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_0 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 761999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 760499998
  · exact win8176_760000000 x hlo h1 he
  · by_cases h2 : x ≤ 760999998
    · exact win8176_760500000 x (by omega) h2 he
    · by_cases h3 : x ≤ 761499998
      · exact win8176_761000000 x (by omega) h3 he
      · exact win8176_761500000 x (by omega) hhi he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 762000000 through 762499998. It proves primality
of small complements only. -/
private theorem win8176_762000000 : ∀ x : ℕ, 762000000 ≤ x → x ≤ 762499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 762000000) (x1 := 762499998) (lo := 762000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 762500000 through 762999998. It proves primality
of small complements only. -/
private theorem win8176_762500000 : ∀ x : ℕ, 762500000 ≤ x → x ≤ 762999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 762500000) (x1 := 762999998) (lo := 762500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 763000000 through 763499998. It proves primality
of small complements only. -/
private theorem win8176_763000000 : ∀ x : ℕ, 763000000 ≤ x → x ≤ 763499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 763000000) (x1 := 763499998) (lo := 763000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 763500000 through 763999998. It proves primality
of small complements only. -/
private theorem win8176_763500000 : ∀ x : ℕ, 763500000 ≤ x → x ≤ 763999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 763500000) (x1 := 763999998) (lo := 763500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 2 of 5. Every even offset from 762000000 through 763999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_1 : ∀ x : ℕ, 762000000 ≤ x → x ≤ 763999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 762499998
  · exact win8176_762000000 x hlo h1 he
  · by_cases h2 : x ≤ 762999998
    · exact win8176_762500000 x (by omega) h2 he
    · by_cases h3 : x ≤ 763499998
      · exact win8176_763000000 x (by omega) h3 he
      · exact win8176_763500000 x (by omega) hhi he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 764000000 through 764499998. It proves primality
of small complements only. -/
private theorem win8176_764000000 : ∀ x : ℕ, 764000000 ≤ x → x ≤ 764499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 764000000) (x1 := 764499998) (lo := 764000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 764500000 through 764999998. It proves primality
of small complements only. -/
private theorem win8176_764500000 : ∀ x : ℕ, 764500000 ≤ x → x ≤ 764999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 764500000) (x1 := 764999998) (lo := 764500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 765000000 through 765499998. It proves primality
of small complements only. -/
private theorem win8176_765000000 : ∀ x : ℕ, 765000000 ≤ x → x ≤ 765499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 765000000) (x1 := 765499998) (lo := 765000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 765500000 through 765999998. It proves primality
of small complements only. -/
private theorem win8176_765500000 : ∀ x : ℕ, 765500000 ≤ x → x ≤ 765999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 765500000) (x1 := 765999998) (lo := 765500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 3 of 5. Every even offset from 764000000 through 765999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_2 : ∀ x : ℕ, 764000000 ≤ x → x ≤ 765999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 764499998
  · exact win8176_764000000 x hlo h1 he
  · by_cases h2 : x ≤ 764999998
    · exact win8176_764500000 x (by omega) h2 he
    · by_cases h3 : x ≤ 765499998
      · exact win8176_765000000 x (by omega) h3 he
      · exact win8176_765500000 x (by omega) hhi he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 766000000 through 766499998. It proves primality
of small complements only. -/
private theorem win8176_766000000 : ∀ x : ℕ, 766000000 ≤ x → x ≤ 766499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 766000000) (x1 := 766499998) (lo := 766000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 766500000 through 766999998. It proves primality
of small complements only. -/
private theorem win8176_766500000 : ∀ x : ℕ, 766500000 ≤ x → x ≤ 766999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 766500000) (x1 := 766999998) (lo := 766500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 767000000 through 767499998. It proves primality
of small complements only. -/
private theorem win8176_767000000 : ∀ x : ℕ, 767000000 ≤ x → x ≤ 767499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 767000000) (x1 := 767499998) (lo := 767000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 767500000 through 767999998. It proves primality
of small complements only. -/
private theorem win8176_767500000 : ∀ x : ℕ, 767500000 ≤ x → x ≤ 767999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 767500000) (x1 := 767999998) (lo := 767500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 4 of 5. Every even offset from 766000000 through 767999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_3 : ∀ x : ℕ, 766000000 ≤ x → x ≤ 767999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 766499998
  · exact win8176_766000000 x hlo h1 he
  · by_cases h2 : x ≤ 766999998
    · exact win8176_766500000 x (by omega) h2 he
    · by_cases h3 : x ≤ 767499998
      · exact win8176_767000000 x (by omega) h3 he
      · exact win8176_767500000 x (by omega) hhi he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 768000000 through 768499998. It proves primality
of small complements only. -/
private theorem win8176_768000000 : ∀ x : ℕ, 768000000 ≤ x → x ≤ 768499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 768000000) (x1 := 768499998) (lo := 768000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 768500000 through 768999998. It proves primality
of small complements only. -/
private theorem win8176_768500000 : ∀ x : ℕ, 768500000 ≤ x → x ≤ 768999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 768500000) (x1 := 768999998) (lo := 768500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 769000000 through 769499998. It proves primality
of small complements only. -/
private theorem win8176_769000000 : ∀ x : ℕ, 769000000 ≤ x → x ≤ 769499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 769000000) (x1 := 769499998) (lo := 769000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 769500000 through 769999998. It proves primality
of small complements only. -/
private theorem win8176_769500000 : ∀ x : ℕ, 769500000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 769500000) (x1 := 769999998) (lo := 769500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 5 of 5. Every even offset from 768000000 through 769999998 has a prime small complement in the banded list. This is the union of four consecutive half-million windows. -/
theorem leaf_chunk76_4 : ∀ x : ℕ, 768000000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 768499998
  · exact win8176_768000000 x hlo h1 he
  · by_cases h2 : x ≤ 768999998
    · exact win8176_768500000 x (by omega) h2 he
    · by_cases h3 : x ≤ 769499998
      · exact win8176_769000000 x (by omega) h3 he
      · exact win8176_769500000 x (by omega) hhi he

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

#print axioms leaf_chunk76_0
#print axioms leaf_chunk76_1
#print axioms leaf_chunk76_2
#print axioms leaf_chunk76_3
#print axioms leaf_chunk76_4
#print axioms cover_chunk76_F8176

end LeanLab.DtRS1998.Table2Band200
