/-
Table 2 row 200, banded list, leaves and assembly, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Section 5.2
page 212 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.

The row statement Decomp500a.table2_row_20, here in the form
DQ3.Table2RowCert (10 ^ (10 * 20)) (nqTable2 20), is reduced to 101 leaves on the
banded list of Table2Band200Data.lean: one primality leaf and 100 coverage
leaves. Each coverage leaf is 20 windows of the kind proved in
Table2Band200Windows0.lean; a window is one kernel check, so these leaves
are mechanical. Never run norm_num or decide on the primality goal.
-/
import LeanLab.DtRS1998.Task933Band200
import LeanLab.DtRS1998.Table2Band200Windows0
import LeanLab.DtRS1998.Table2Band200Chunk21
import LeanLab.DtRS1998.Table2Band200Chunk20
import LeanLab.DtRS1998.Table2Band200Chunk19
import LeanLab.DtRS1998.Table2Band200Chunk18
import LeanLab.DtRS1998.Table2Band200Chunk17
import LeanLab.DtRS1998.Table2Band200Chunk16
import LeanLab.DtRS1998.Table2Band200Chunk15
import LeanLab.DtRS1998.Table2Band200Chunk14
import LeanLab.DtRS1998.Table2Band200Chunk13
import LeanLab.DtRS1998.Table2Band200Chunk12
import LeanLab.DtRS1998.Table2Band200Chunk11
import LeanLab.DtRS1998.Table2Band200Chunk10
import LeanLab.DtRS1998.Table2Band200Chunk9
import LeanLab.DtRS1998.Table2Band200Chunk8
import LeanLab.DtRS1998.Table2Band200Chunk7
import LeanLab.DtRS1998.Table2Band200Chunk6
import LeanLab.DtRS1998.Table2Band200Chunk5
import LeanLab.DtRS1998.Table2Band200Chunk4
import LeanLab.DtRS1998.Table2Band200Chunk3
import LeanLab.DtRS1998.Table2Band200Chunk2
import LeanLab.DtRS1998.Table2Band200Chunk1
import LeanLab.DtRS1998.Table2Band200Chunk0
import LeanLab.task6881.Chunk64Windows
import LeanLab.task7974.WindowsF6817
import LeanLab.DtRS1998.DecompF6723
import LeanLab.DtRS1998.DecompF6728
import LeanLab.DtRS1998.DecompF8100
import LeanLab.DtRS1998.DecompF6770
import LeanLab.DtRS1998.DecompF6812
import LeanLab.DtRS1998.DecompF6730
import LeanLab.DtRS1998.DecompF8145
import LeanLab.DtRS1998.DecompF6807
import LeanLab.DtRS1998.DecompF6819

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: P0037 Section 5.2 page 212, phase two, primality certification, for the banded list of Table 2 page 214 row 200: each entry is prime.
Lean checks ECPP certificates for these 185 numbers. -/
theorem candidate_primes : ∀ q ∈ qs, q.Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.band200_candidate_primes

/-- PROVED 2026-11-29 from Table2Band200Chunk0.chunk0_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 2000000 through 9999998 has a prime small complement in the banded list. -/
theorem cover_chunk0 : ∀ x : ℕ, 2000000 ≤ x → x ≤ 9999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk0_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk1.chunk1_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 10000000 through 19999998 has a prime small complement in the banded list. -/
theorem cover_chunk1 : ∀ x : ℕ, 10000000 ≤ x → x ≤ 19999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk1_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk2.chunk2_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 20000000 through 29999998 has a prime small complement in the banded list. -/
theorem cover_chunk2 : ∀ x : ℕ, 20000000 ≤ x → x ≤ 29999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk2_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk3.chunk3_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 30000000 through 39999998 has a prime small complement in the banded list. -/
theorem cover_chunk3 : ∀ x : ℕ, 30000000 ≤ x → x ≤ 39999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk3_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk4.chunk4_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 40000000 through 49999998 has a prime small complement in the banded list. -/
theorem cover_chunk4 : ∀ x : ℕ, 40000000 ≤ x → x ≤ 49999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk4_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk5.chunk5_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 50000000 through 59999998 has a prime small complement in the banded list. -/
theorem cover_chunk5 : ∀ x : ℕ, 50000000 ≤ x → x ≤ 59999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk5_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk6.chunk6_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 60000000 through 69999998 has a prime small complement in the banded list. -/
theorem cover_chunk6 : ∀ x : ℕ, 60000000 ≤ x → x ≤ 69999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk6_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk7.chunk7_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 70000000 through 79999998 has a prime small complement in the banded list. -/
theorem cover_chunk7 : ∀ x : ℕ, 70000000 ≤ x → x ≤ 79999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk7_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk8.chunk8_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 80000000 through 89999998 has a prime small complement in the banded list. -/
theorem cover_chunk8 : ∀ x : ℕ, 80000000 ≤ x → x ≤ 89999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk8_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk9.chunk9_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 90000000 through 99999998 has a prime small complement in the banded list. -/
theorem cover_chunk9 : ∀ x : ℕ, 90000000 ≤ x → x ≤ 99999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk9_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk10.chunk10_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 100000000 through 109999998 has a prime small complement in the banded list. -/
theorem cover_chunk10 : ∀ x : ℕ, 100000000 ≤ x → x ≤ 109999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk10_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk11.chunk11_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 110000000 through 119999998 has a prime small complement in the banded list. -/
theorem cover_chunk11 : ∀ x : ℕ, 110000000 ≤ x → x ≤ 119999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk11_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk12.chunk12_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 120000000 through 129999998 has a prime small complement in the banded list. -/
theorem cover_chunk12 : ∀ x : ℕ, 120000000 ≤ x → x ≤ 129999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk12_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk13.chunk13_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 130000000 through 139999998 has a prime small complement in the banded list. -/
theorem cover_chunk13 : ∀ x : ℕ, 130000000 ≤ x → x ≤ 139999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk13_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk14.chunk14_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 140000000 through 149999998 has a prime small complement in the banded list. -/
theorem cover_chunk14 : ∀ x : ℕ, 140000000 ≤ x → x ≤ 149999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk14_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk15.chunk15_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 150000000 through 159999998 has a prime small complement in the banded list. -/
theorem cover_chunk15 : ∀ x : ℕ, 150000000 ≤ x → x ≤ 159999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk15_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk16.chunk16_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 160000000 through 169999998 has a prime small complement in the banded list. -/
theorem cover_chunk16 : ∀ x : ℕ, 160000000 ≤ x → x ≤ 169999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk16_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk17.chunk17_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 170000000 through 179999998 has a prime small complement in the banded list. -/
theorem cover_chunk17 : ∀ x : ℕ, 170000000 ≤ x → x ≤ 179999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk17_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk18.chunk18_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 180000000 through 189999998 has a prime small complement in the banded list. -/
theorem cover_chunk18 : ∀ x : ℕ, 180000000 ≤ x → x ≤ 189999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk18_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk19.chunk19_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 190000000 through 199999998 has a prime small complement in the banded list. -/
theorem cover_chunk19 : ∀ x : ℕ, 190000000 ≤ x → x ≤ 199999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk19_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk20.chunk20_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 200000000 through 209999998 has a prime small complement in the banded list. -/
theorem cover_chunk20 : ∀ x : ℕ, 200000000 ≤ x → x ≤ 209999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk20_windows

/-- PROVED 2026-11-29 from Table2Band200Chunk21.chunk21_windows, formerly a LEAF. P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 210000000 through 219999998 has a prime small complement in the banded list. -/
theorem cover_chunk21 : ∀ x : ℕ, 210000000 ≤ x → x ≤ 219999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := chunk21_windows

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 220000000 through 229999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk22 : ∀ x : ℕ, 220000000 ≤ x → x ≤ 229999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hlo hhi he
      generalize hk : x / 500000 = k
      have h1 : 440 ≤ k := by omega
      have h2 : k ≤ 459 := by omega
      interval_cases k
      · exact Certificate294.offset_window (x0 := 220000000) (x1 := 220499998) (lo := 220000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 220500000) (x1 := 220999998) (lo := 220500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 221000000) (x1 := 221499998) (lo := 221000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 221500000) (x1 := 221999998) (lo := 221500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 222000000) (x1 := 222499998) (lo := 222000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 222500000) (x1 := 222999998) (lo := 222500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 223000000) (x1 := 223499998) (lo := 223000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 223500000) (x1 := 223999998) (lo := 223500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 224000000) (x1 := 224499998) (lo := 224000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 224500000) (x1 := 224999998) (lo := 224500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 225000000) (x1 := 225499998) (lo := 225000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 225500000) (x1 := 225999998) (lo := 225500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 226000000) (x1 := 226499998) (lo := 226000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 226500000) (x1 := 226999998) (lo := 226500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 227000000) (x1 := 227499998) (lo := 227000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 227500000) (x1 := 227999998) (lo := 227500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 228000000) (x1 := 228499998) (lo := 228000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 228500000) (x1 := 228999998) (lo := 228500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 229000000) (x1 := 229499998) (lo := 229000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 229500000) (x1 := 229999998) (lo := 229500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 230000000 through 239999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk23 : ∀ x : ℕ, 230000000 ≤ x → x ≤ 239999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hlo hhi he
      generalize hk : x / 500000 = k
      have h1 : 460 ≤ k := by omega
      have h2 : k ≤ 479 := by omega
      interval_cases k
      · exact Certificate294.offset_window (x0 := 230000000) (x1 := 230499998) (lo := 230000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 230500000) (x1 := 230999998) (lo := 230500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 231000000) (x1 := 231499998) (lo := 231000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 231500000) (x1 := 231999998) (lo := 231500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 232000000) (x1 := 232499998) (lo := 232000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 232500000) (x1 := 232999998) (lo := 232500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 233000000) (x1 := 233499998) (lo := 233000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 233500000) (x1 := 233999998) (lo := 233500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 234000000) (x1 := 234499998) (lo := 234000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 234500000) (x1 := 234999998) (lo := 234500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 235000000) (x1 := 235499998) (lo := 235000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 235500000) (x1 := 235999998) (lo := 235500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 236000000) (x1 := 236499998) (lo := 236000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 236500000) (x1 := 236999998) (lo := 236500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 237000000) (x1 := 237499998) (lo := 237000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 237500000) (x1 := 237999998) (lo := 237500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 238000000) (x1 := 238499998) (lo := 238000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 238500000) (x1 := 238999998) (lo := 238500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 239000000) (x1 := 239499998) (lo := 239000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 239500000) (x1 := 239999998) (lo := 239500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 240000000 through 249999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk24 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 249999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 250000000 through 259999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk25 : ∀ x : ℕ, 250000000 ≤ x → x ≤ 259999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk25_F6723

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 260000000 through 269999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk26 : ∀ x : ℕ, 260000000 ≤ x → x ≤ 269999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 270000000 through 279999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk27 : ∀ x : ℕ, 270000000 ≤ x → x ≤ 279999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 280000000 through 289999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk28 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 289999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 290000000 through 299999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk29 : ∀ x : ℕ, 290000000 ≤ x → x ≤ 299999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 300000000 through 309999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk30 : ∀ x : ℕ, 300000000 ≤ x → x ≤ 309999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk30_F6728

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 310000000 through 319999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk31 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 320000000 through 329999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk32 : ∀ x : ℕ, 320000000 ≤ x → x ≤ 329999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := DecompF6730.cover_chunk32_F6730

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 330000000 through 339999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk33 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 340000000 through 349999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk34 : ∀ x : ℕ, 340000000 ≤ x → x ≤ 349999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk34_F8100

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 350000000 through 359999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk35 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 360000000 through 369999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk36 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 369999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 370000000 through 379999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk37 : ∀ x : ℕ, 370000000 ≤ x → x ≤ 379999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 380000000 through 389999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk38 : ∀ x : ℕ, 380000000 ≤ x → x ≤ 389999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 390000000 through 399999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk39 : ∀ x : ℕ, 390000000 ≤ x → x ≤ 399999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 400000000 through 409999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk40 : ∀ x : ℕ, 400000000 ≤ x → x ≤ 409999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 410000000 through 419999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk41 : ∀ x : ℕ, 410000000 ≤ x → x ≤ 419999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 420000000 through 429999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk42 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 430000000 through 439999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk43 : ∀ x : ℕ, 430000000 ≤ x → x ≤ 439999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 440000000 through 449999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk44 : ∀ x : ℕ, 440000000 ≤ x → x ≤ 449999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 450000000 through 459999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk45 : ∀ x : ℕ, 450000000 ≤ x → x ≤ 459999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 460000000 through 469999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk46 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 470000000 through 479999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk47 : ∀ x : ℕ, 470000000 ≤ x → x ≤ 479999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 480000000 through 489999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk48 : ∀ x : ℕ, 480000000 ≤ x → x ≤ 489999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 490000000 through 499999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk49 : ∀ x : ℕ, 490000000 ≤ x → x ≤ 499999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 500000000 through 509999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk50 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 509999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 510000000 through 519999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk51 : ∀ x : ℕ, 510000000 ≤ x → x ≤ 519999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk51_F6770

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 520000000 through 529999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk52 : ∀ x : ℕ, 520000000 ≤ x → x ≤ 529999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 530000000 through 539999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk53 : ∀ x : ℕ, 530000000 ≤ x → x ≤ 539999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 540000000 through 549999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk54 : ∀ x : ℕ, 540000000 ≤ x → x ≤ 549999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 550000000 through 559999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk55 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 559999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := DecompF8145.cover_chunk55_F8145

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 560000000 through 569999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk56 : ∀ x : ℕ, 560000000 ≤ x → x ≤ 569999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 570000000 through 579999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk57 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 579999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 580000000 through 589999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk58 : ∀ x : ℕ, 580000000 ≤ x → x ≤ 589999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 590000000 through 599999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk59 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 600000000 through 609999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk60 : ∀ x : ℕ, 600000000 ≤ x → x ≤ 609999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 610000000 through 619999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk61 : ∀ x : ℕ, 610000000 ≤ x → x ≤ 619999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 620000000 through 629999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk62 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 630000000 through 639999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk63 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 640000000 through 649999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk64 : ∀ x : ℕ, 640000000 ≤ x → x ≤ 649999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.Table2Band200.chunk64_windows

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 650000000 through 659999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk65 : ∀ x : ℕ, 650000000 ≤ x → x ≤ 659999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 660000000 through 669999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk66 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 670000000 through 679999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk67 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 680000000 through 689999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk68 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 689999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 690000000 through 699999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk69 : ∀ x : ℕ, 690000000 ≤ x → x ≤ 699999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk69_F6807

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 700000000 through 709999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk70 : ∀ x : ℕ, 700000000 ≤ x → x ≤ 709999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

section

open LeanLab.Verifications.Top50.Bits

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 710000000 through 719999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk71 : ∀ x : ℕ, 710000000 ≤ x → x ≤ 719999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have window (a : ℕ) (ha : 2 ∣ a) (h₀ : a ≤ x) (h₁ : x ≤ a + 1249998)
      (hW : a + 189 + 1649349 ≤ B2)
      (hcheck : wem 0 0 (a + 1249998 - a) &&&
        gmR (wpm2 (a + 189) 1649349) (offsets.map (fun d => a + d - (a + 189))) =
        wem 0 0 (a + 1249998 - a)) :
      ∃ d ∈ offsets, (x + d).Prime :=
    Certificate294.offset_window (x0 := a) (x1 := a + 1249998) (lo := a + 189) (W := 1649349)
      (by omega) hW (fun d hd => Nat.add_le_add_left (offset_bounds d hd).1 a)
      hcheck h₀ h₁ (Nat.dvd_sub he ha)
  have hkU : (x - 710000000) / 1250000 ≤ 7 := by omega
  generalize hk : (x - 710000000) / 1250000 = k at hkU
  interval_cases k
  · exact window 710000000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 711250000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 712500000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 713750000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 715000000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 716250000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 717500000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)
  · exact window 718750000 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)

end

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 720000000 through 729999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk72 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 730000000 through 739999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk73 : ∀ x : ℕ, 730000000 ≤ x → x ≤ 739999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk73_F6812

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 740000000 through 749999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk74 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 749999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 750000000 through 759999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk75 : ∀ x : ℕ, 750000000 ≤ x → x ≤ 759999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 760000000 through 769999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk76 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 769999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 770000000 through 779999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk77 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 780000000 through 789999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk78 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 789999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := DecompF6817Windows7974.cover_chunk78_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 790000000 through 799999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk79 : ∀ x : ℕ, 790000000 ≤ x → x ≤ 799999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 800000000 through 809999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk80 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := cover_chunk80_F6819

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 810000000 through 819999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk81 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 820000000 through 829999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk82 : ∀ x : ℕ, 820000000 ≤ x → x ≤ 829999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 830000000 through 839999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk83 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 839999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 840000000 through 849999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk84 : ∀ x : ℕ, 840000000 ≤ x → x ≤ 849999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 850000000 through 859999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk85 : ∀ x : ℕ, 850000000 ≤ x → x ≤ 859999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 860000000 through 869999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk86 : ∀ x : ℕ, 860000000 ≤ x → x ≤ 869999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 870000000 through 879999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk87 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 879999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 880000000 through 889999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk88 : ∀ x : ℕ, 880000000 ≤ x → x ≤ 889999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 890000000 through 899999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk89 : ∀ x : ℕ, 890000000 ≤ x → x ≤ 899999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 900000000 through 909999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk90 : ∀ x : ℕ, 900000000 ≤ x → x ≤ 909999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 910000000 through 919999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk91 : ∀ x : ℕ, 910000000 ≤ x → x ≤ 919999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 920000000 through 929999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk92 : ∀ x : ℕ, 920000000 ≤ x → x ≤ 929999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 930000000 through 939999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk93 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 940000000 through 949999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk94 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 949999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 950000000 through 959999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk95 : ∀ x : ℕ, 950000000 ≤ x → x ≤ 959999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 960000000 through 969999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk96 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 969999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 970000000 through 979999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk97 : ∀ x : ℕ, 970000000 ≤ x → x ≤ 979999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 980000000 through 989999998 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk98 : ∀ x : ℕ, 980000000 ≤ x → x ≤ 989999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 990000000 through 1000000000 has a prime small complement in the banded list.
EASY. 20 windows as in Table2Band200Windows0.lean, each one kernel check. -/
theorem cover_chunk99 : ∀ x : ℕ, 990000000 ≤ x → x ≤ 1000000000 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- P0037 page 207 and Section 5.2 page 212: every even offset through 10 ^ 9 has a
prime small complement in the banded list. CONDITIONAL ON the 100 coverage
leaves; the pilot windows are proved. No sorry of its own. -/
theorem offset_cover : ∀ x : ℕ, x ≤ 10 ^ 9 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx he
  by_cases h0 : x < 2000000
  · generalize hk : x / 500000 = k
    have hkle : k ≤ 3 := by omega
    interval_cases k
    · exact window0 x (by omega) (by omega) he
    · exact window1 x (by omega) (by omega) he
    · exact window2 x (by omega) (by omega) he
    · exact window3 x (by omega) (by omega) he
  · generalize hc : x / 10000000 = c
    have hcle : c ≤ 100 := by omega
    interval_cases c
    · exact cover_chunk0 x (by omega) (by omega) he
    · exact cover_chunk1 x (by omega) (by omega) he
    · exact cover_chunk2 x (by omega) (by omega) he
    · exact cover_chunk3 x (by omega) (by omega) he
    · exact cover_chunk4 x (by omega) (by omega) he
    · exact cover_chunk5 x (by omega) (by omega) he
    · exact cover_chunk6 x (by omega) (by omega) he
    · exact cover_chunk7 x (by omega) (by omega) he
    · exact cover_chunk8 x (by omega) (by omega) he
    · exact cover_chunk9 x (by omega) (by omega) he
    · exact cover_chunk10 x (by omega) (by omega) he
    · exact cover_chunk11 x (by omega) (by omega) he
    · exact cover_chunk12 x (by omega) (by omega) he
    · exact cover_chunk13 x (by omega) (by omega) he
    · exact cover_chunk14 x (by omega) (by omega) he
    · exact cover_chunk15 x (by omega) (by omega) he
    · exact cover_chunk16 x (by omega) (by omega) he
    · exact cover_chunk17 x (by omega) (by omega) he
    · exact cover_chunk18 x (by omega) (by omega) he
    · exact cover_chunk19 x (by omega) (by omega) he
    · exact cover_chunk20 x (by omega) (by omega) he
    · exact cover_chunk21 x (by omega) (by omega) he
    · exact cover_chunk22 x (by omega) (by omega) he
    · exact cover_chunk23 x (by omega) (by omega) he
    · exact cover_chunk24 x (by omega) (by omega) he
    · exact cover_chunk25 x (by omega) (by omega) he
    · exact cover_chunk26 x (by omega) (by omega) he
    · exact cover_chunk27 x (by omega) (by omega) he
    · exact cover_chunk28 x (by omega) (by omega) he
    · exact cover_chunk29 x (by omega) (by omega) he
    · exact cover_chunk30 x (by omega) (by omega) he
    · exact cover_chunk31 x (by omega) (by omega) he
    · exact cover_chunk32 x (by omega) (by omega) he
    · exact cover_chunk33 x (by omega) (by omega) he
    · exact cover_chunk34 x (by omega) (by omega) he
    · exact cover_chunk35 x (by omega) (by omega) he
    · exact cover_chunk36 x (by omega) (by omega) he
    · exact cover_chunk37 x (by omega) (by omega) he
    · exact cover_chunk38 x (by omega) (by omega) he
    · exact cover_chunk39 x (by omega) (by omega) he
    · exact cover_chunk40 x (by omega) (by omega) he
    · exact cover_chunk41 x (by omega) (by omega) he
    · exact cover_chunk42 x (by omega) (by omega) he
    · exact cover_chunk43 x (by omega) (by omega) he
    · exact cover_chunk44 x (by omega) (by omega) he
    · exact cover_chunk45 x (by omega) (by omega) he
    · exact cover_chunk46 x (by omega) (by omega) he
    · exact cover_chunk47 x (by omega) (by omega) he
    · exact cover_chunk48 x (by omega) (by omega) he
    · exact cover_chunk49 x (by omega) (by omega) he
    · exact cover_chunk50 x (by omega) (by omega) he
    · exact cover_chunk51 x (by omega) (by omega) he
    · exact cover_chunk52 x (by omega) (by omega) he
    · exact cover_chunk53 x (by omega) (by omega) he
    · exact cover_chunk54 x (by omega) (by omega) he
    · exact cover_chunk55 x (by omega) (by omega) he
    · exact cover_chunk56 x (by omega) (by omega) he
    · exact cover_chunk57 x (by omega) (by omega) he
    · exact cover_chunk58 x (by omega) (by omega) he
    · exact cover_chunk59 x (by omega) (by omega) he
    · exact cover_chunk60 x (by omega) (by omega) he
    · exact cover_chunk61 x (by omega) (by omega) he
    · exact cover_chunk62 x (by omega) (by omega) he
    · exact cover_chunk63 x (by omega) (by omega) he
    · exact cover_chunk64 x (by omega) (by omega) he
    · exact cover_chunk65 x (by omega) (by omega) he
    · exact cover_chunk66 x (by omega) (by omega) he
    · exact cover_chunk67 x (by omega) (by omega) he
    · exact cover_chunk68 x (by omega) (by omega) he
    · exact cover_chunk69 x (by omega) (by omega) he
    · exact cover_chunk70 x (by omega) (by omega) he
    · exact cover_chunk71 x (by omega) (by omega) he
    · exact cover_chunk72 x (by omega) (by omega) he
    · exact cover_chunk73 x (by omega) (by omega) he
    · exact cover_chunk74 x (by omega) (by omega) he
    · exact cover_chunk75 x (by omega) (by omega) he
    · exact cover_chunk76 x (by omega) (by omega) he
    · exact cover_chunk77 x (by omega) (by omega) he
    · exact cover_chunk78 x (by omega) (by omega) he
    · exact cover_chunk79 x (by omega) (by omega) he
    · exact cover_chunk80 x (by omega) (by omega) he
    · exact cover_chunk81 x (by omega) (by omega) he
    · exact cover_chunk82 x (by omega) (by omega) he
    · exact cover_chunk83 x (by omega) (by omega) he
    · exact cover_chunk84 x (by omega) (by omega) he
    · exact cover_chunk85 x (by omega) (by omega) he
    · exact cover_chunk86 x (by omega) (by omega) he
    · exact cover_chunk87 x (by omega) (by omega) he
    · exact cover_chunk88 x (by omega) (by omega) he
    · exact cover_chunk89 x (by omega) (by omega) he
    · exact cover_chunk90 x (by omega) (by omega) he
    · exact cover_chunk91 x (by omega) (by omega) he
    · exact cover_chunk92 x (by omega) (by omega) he
    · exact cover_chunk93 x (by omega) (by omega) he
    · exact cover_chunk94 x (by omega) (by omega) he
    · exact cover_chunk95 x (by omega) (by omega) he
    · exact cover_chunk96 x (by omega) (by omega) he
    · exact cover_chunk97 x (by omega) (by omega) he
    · exact cover_chunk98 x (by omega) (by omega) he
    · exact cover_chunk99 x (by omega) (by omega) he
    · exact cover_chunk99 x (by omega) (by omega) he

/-- P0037 Table 2 page 214 row 200, in the exact form of the named hypothesis row
DQ3.Table2RowCert (10 ^ (10 * 20)) (nqTable2 20), which is word for word the
statement of Decomp500a.table2_row_20. CONDITIONAL ON the 101 leaves above. -/
theorem table2_row_20_banded : Table2RowCert (10 ^ (10 * 20)) (nqTable2 20) := by
  refine ⟨qs, length_le, candidate_primes, ?_⟩
  exact Certificate294.offsets_certificate (B := 10 ^ 200) (L := 10 ^ 9)
    (fun d hd => le_trans (offset_bounds d hd).2 (by norm_num)) offset_cover

#print axioms offset_cover
#print axioms table2_row_20_banded

end LeanLab.DtRS1998.Table2Band200

#print axioms LeanLab.DtRS1998.Table2Band200.candidate_primes
