/-
SPLIT of Table2Band200.cover_chunk59 for FREE-nv-9 task6792.

The ten million offset range is divided into four consecutive blocks of
2500000 integers. Each block contains five of the 500000 integer windows
used by the shifted prime sieve. The assembly selects a block by comparing
the input with the three internal endpoints.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 590000000 through 590499998. It proves primality
of small complements only. -/
private theorem window1180 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 590499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 590000000) (x1 := 590499998)
    (lo := 590000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 590500000 through 590999998. It proves primality
of small complements only. -/
private theorem window1181 : ∀ x : ℕ, 590500000 ≤ x → x ≤ 590999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 590500000) (x1 := 590999998)
    (lo := 590500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 591000000 through 591499998. It proves primality
of small complements only. -/
private theorem window1182 : ∀ x : ℕ, 591000000 ≤ x → x ≤ 591499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 591000000) (x1 := 591499998)
    (lo := 591000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 591500000 through 591999998. It proves primality
of small complements only. -/
private theorem window1183 : ∀ x : ℕ, 591500000 ≤ x → x ≤ 591999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 591500000) (x1 := 591999998)
    (lo := 591500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 592000000 through 592499998. It proves primality
of small complements only. -/
private theorem window1184 : ∀ x : ℕ, 592000000 ≤ x → x ≤ 592499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 592000000) (x1 := 592499998)
    (lo := 592000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 592500000 through 592999998. It proves primality
of small complements only. -/
private theorem window1185 : ∀ x : ℕ, 592500000 ≤ x → x ≤ 592999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 592500000) (x1 := 592999998)
    (lo := 592500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 593000000 through 593499998. It proves primality
of small complements only. -/
private theorem window1186 : ∀ x : ℕ, 593000000 ≤ x → x ≤ 593499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 593000000) (x1 := 593499998)
    (lo := 593000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 593500000 through 593999998. It proves primality
of small complements only. -/
private theorem window1187 : ∀ x : ℕ, 593500000 ≤ x → x ≤ 593999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 593500000) (x1 := 593999998)
    (lo := 593500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 594000000 through 594499998. It proves primality
of small complements only. -/
private theorem window1188 : ∀ x : ℕ, 594000000 ≤ x → x ≤ 594499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 594000000) (x1 := 594499998)
    (lo := 594000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 594500000 through 594999998. It proves primality
of small complements only. -/
private theorem window1189 : ∀ x : ℕ, 594500000 ≤ x → x ≤ 594999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 594500000) (x1 := 594999998)
    (lo := 594500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 595000000 through 595499998. It proves primality
of small complements only. -/
private theorem window1190 : ∀ x : ℕ, 595000000 ≤ x → x ≤ 595499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 595000000) (x1 := 595499998)
    (lo := 595000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 595500000 through 595999998. It proves primality
of small complements only. -/
private theorem window1191 : ∀ x : ℕ, 595500000 ≤ x → x ≤ 595999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 595500000) (x1 := 595999998)
    (lo := 595500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 596000000 through 596499998. It proves primality
of small complements only. -/
private theorem window1192 : ∀ x : ℕ, 596000000 ≤ x → x ≤ 596499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 596000000) (x1 := 596499998)
    (lo := 596000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 596500000 through 596999998. It proves primality
of small complements only. -/
private theorem window1193 : ∀ x : ℕ, 596500000 ≤ x → x ≤ 596999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 596500000) (x1 := 596999998)
    (lo := 596500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 597000000 through 597499998. It proves primality
of small complements only. -/
private theorem window1194 : ∀ x : ℕ, 597000000 ≤ x → x ≤ 597499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 597000000) (x1 := 597499998)
    (lo := 597000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 597500000 through 597999998. It proves primality
of small complements only. -/
private theorem window1195 : ∀ x : ℕ, 597500000 ≤ x → x ≤ 597999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 597500000) (x1 := 597999998)
    (lo := 597500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 598000000 through 598499998. It proves primality
of small complements only. -/
private theorem window1196 : ∀ x : ℕ, 598000000 ≤ x → x ≤ 598499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 598000000) (x1 := 598499998)
    (lo := 598000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 598500000 through 598999998. It proves primality
of small complements only. -/
private theorem window1197 : ∀ x : ℕ, 598500000 ≤ x → x ≤ 598999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 598500000) (x1 := 598999998)
    (lo := 598500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 599000000 through 599499998. It proves primality
of small complements only. -/
private theorem window1198 : ∀ x : ℕ, 599000000 ≤ x → x ≤ 599499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 599000000) (x1 := 599499998)
    (lo := 599000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 599500000 through 599999998. It proves primality
of small complements only. -/
private theorem window1199 : ∀ x : ℕ, 599500000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 599500000) (x1 := 599999998)
    (lo := 599500189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- PROVED. First five sieve windows: every even x from 590000000 through
592499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_0 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 592499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 590500000 with h1 | h1
  · exact window1180 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 591000000 with h2 | h2
    · exact window1181 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 591500000 with h3 | h3
      · exact window1182 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 592000000 with h4 | h4
        · exact window1183 x h3 (by omega) he
        · exact window1184 x h4 hx1 he

/-- PROVED. Second five sieve windows: every even x from 592500000 through
594999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_1 : ∀ x : ℕ, 592500000 ≤ x → x ≤ 594999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 593000000 with h1 | h1
  · exact window1185 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 593500000 with h2 | h2
    · exact window1186 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 594000000 with h3 | h3
      · exact window1187 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 594500000 with h4 | h4
        · exact window1188 x h3 (by omega) he
        · exact window1189 x h4 hx1 he

/-- PROVED. Third five sieve windows: every even x from 595000000 through
597499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_2 : ∀ x : ℕ, 595000000 ≤ x → x ≤ 597499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 595500000 with h1 | h1
  · exact window1190 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 596000000 with h2 | h2
    · exact window1191 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 596500000 with h3 | h3
      · exact window1192 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 597000000 with h4 | h4
        · exact window1193 x h3 (by omega) he
        · exact window1194 x h4 hx1 he

/-- PROVED. Last five sieve windows: every even x from 597500000 through
599999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk59_3 : ∀ x : ℕ, 597500000 ≤ x → x ≤ 599999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 598000000 with h1 | h1
  · exact window1195 x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 598500000 with h2 | h2
    · exact window1196 x h1 (by omega) he
    · rcases Nat.lt_or_ge x 599000000 with h3 | h3
      · exact window1197 x h2 (by omega) he
      · rcases Nat.lt_or_ge x 599500000 with h4 | h4
        · exact window1198 x h3 (by omega) he
        · exact window1199 x h4 hx1 he

/-- The four consecutive blocks cover the original ten million offset range. -/
theorem cover_chunk59_F6792 : ∀ x : ℕ, 590000000 ≤ x → x ≤ 599999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 592499998
  · exact leaf_chunk59_0 x hlo h0 he
  by_cases h1 : x ≤ 594999998
  · exact leaf_chunk59_1 x (by omega) h1 he
  by_cases h2 : x ≤ 597499998
  · exact leaf_chunk59_2 x (by omega) h2 he
  exact leaf_chunk59_3 x (by omega) hhi he

#print axioms cover_chunk59_F6792

end LeanLab.DtRS1998.Table2Band200
