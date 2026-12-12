/-
Table 2 row 200, banded list, split of the coverage chunk 31, FREE-nv-1 task8095.
Target: cover_chunk31 in Table2Band200Leaves.lean.
The chunk covers the even offsets 310000000 through 319999998. It splits into
eight leaf coverage lemmas on consecutive subranges, each leaf a union of two or
three 500000 shifted-bitmap windows of the kind kernel checked in
Table2Band200Windows0.lean, and one assembly theorem proved from the leaves.
Every leaf is proved from its kernel checked windows and the assembly from the leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 310000000 through 310499998 has a prime small complement. -/
theorem leaf31_window620 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 310499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 310000000) (x1 := 310499998) (lo := 310000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 310500000 through 310999998 has a prime small complement. -/
theorem leaf31_window621 : ∀ x : ℕ, 310500000 ≤ x → x ≤ 310999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 310500000) (x1 := 310999998) (lo := 310500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 311000000 through 311499998 has a prime small complement. -/
theorem leaf31_window622 : ∀ x : ℕ, 311000000 ≤ x → x ≤ 311499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 311000000) (x1 := 311499998) (lo := 311000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 311500000 through 311999998 has a prime small complement. -/
theorem leaf31_window623 : ∀ x : ℕ, 311500000 ≤ x → x ≤ 311999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 311500000) (x1 := 311999998) (lo := 311500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 312000000 through 312499998 has a prime small complement. -/
theorem leaf31_window624 : ∀ x : ℕ, 312000000 ≤ x → x ≤ 312499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 312000000) (x1 := 312499998) (lo := 312000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 312500000 through 312999998 has a prime small complement. -/
theorem leaf31_window625 : ∀ x : ℕ, 312500000 ≤ x → x ≤ 312999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 312500000) (x1 := 312999998) (lo := 312500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 313000000 through 313499998 has a prime small complement. -/
theorem leaf31_window626 : ∀ x : ℕ, 313000000 ≤ x → x ≤ 313499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 313000000) (x1 := 313499998) (lo := 313000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 313500000 through 313999998 has a prime small complement. -/
theorem leaf31_window627 : ∀ x : ℕ, 313500000 ≤ x → x ≤ 313999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 313500000) (x1 := 313999998) (lo := 313500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 314000000 through 314499998 has a prime small complement. -/
theorem leaf31_window628 : ∀ x : ℕ, 314000000 ≤ x → x ≤ 314499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 314000000) (x1 := 314499998) (lo := 314000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 314500000 through 314999998 has a prime small complement. -/
theorem leaf31_window629 : ∀ x : ℕ, 314500000 ≤ x → x ≤ 314999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 314500000) (x1 := 314999998) (lo := 314500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 315000000 through 315499998 has a prime small complement. -/
theorem leaf31_window630 : ∀ x : ℕ, 315000000 ≤ x → x ≤ 315499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 315000000) (x1 := 315499998) (lo := 315000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 315500000 through 315999998 has a prime small complement. -/
theorem leaf31_window631 : ∀ x : ℕ, 315500000 ≤ x → x ≤ 315999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 315500000) (x1 := 315999998) (lo := 315500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 316000000 through 316499998 has a prime small complement. -/
theorem leaf31_window632 : ∀ x : ℕ, 316000000 ≤ x → x ≤ 316499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 316000000) (x1 := 316499998) (lo := 316000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 316500000 through 316999998 has a prime small complement. -/
theorem leaf31_window633 : ∀ x : ℕ, 316500000 ≤ x → x ≤ 316999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 316500000) (x1 := 316999998) (lo := 316500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 317000000 through 317499998 has a prime small complement. -/
theorem leaf31_window634 : ∀ x : ℕ, 317000000 ≤ x → x ≤ 317499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 317000000) (x1 := 317499998) (lo := 317000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 317500000 through 317999998 has a prime small complement. -/
theorem leaf31_window635 : ∀ x : ℕ, 317500000 ≤ x → x ≤ 317999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 317500000) (x1 := 317999998) (lo := 317500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 318000000 through 318499998 has a prime small complement. -/
theorem leaf31_window636 : ∀ x : ℕ, 318000000 ≤ x → x ≤ 318499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 318000000) (x1 := 318499998) (lo := 318000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 318500000 through 318999998 has a prime small complement. -/
theorem leaf31_window637 : ∀ x : ℕ, 318500000 ≤ x → x ≤ 318999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 318500000) (x1 := 318999998) (lo := 318500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 319000000 through 319499998 has a prime small complement. -/
theorem leaf31_window638 : ∀ x : ℕ, 319000000 ≤ x → x ≤ 319499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 319000000) (x1 := 319499998) (lo := 319000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- One 500000 shifted-bitmap window of the banded list, kernel checked:
every even offset from 319500000 through 319999998 has a prime small complement. -/
theorem leaf31_window639 : ∀ x : ℕ, 319500000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 319500000) (x1 := 319999998) (lo := 319500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: coverage of the even offsets 310000000 through 311499998 by the banded
list, the first quarter of the chunk. Union of the 3 kernel checked
500000 shifted-bitmap windows leaf31_window620 through leaf31_window622,
so it is strictly easier than the whole chunk. -/
theorem leaf31_a : ∀ x : ℕ, 310000000 ≤ x → x ≤ 311499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 620 ≤ k := by omega
  have h2 : k ≤ 622 := by omega
  interval_cases k
  · exact leaf31_window620 x (by omega) (by omega) he
  · exact leaf31_window621 x (by omega) (by omega) he
  · exact leaf31_window622 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 311500000 through 312999998 by the banded
list, the second quarter of the chunk. Union of the 3 kernel checked
500000 shifted-bitmap windows leaf31_window623 through leaf31_window625,
so it is strictly easier than the whole chunk. -/
theorem leaf31_b : ∀ x : ℕ, 311500000 ≤ x → x ≤ 312999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 623 ≤ k := by omega
  have h2 : k ≤ 625 := by omega
  interval_cases k
  · exact leaf31_window623 x (by omega) (by omega) he
  · exact leaf31_window624 x (by omega) (by omega) he
  · exact leaf31_window625 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 313000000 through 314499998 by the banded
list, the third quarter of the chunk. Union of the 3 kernel checked
500000 shifted-bitmap windows leaf31_window626 through leaf31_window628,
so it is strictly easier than the whole chunk. -/
theorem leaf31_c : ∀ x : ℕ, 313000000 ≤ x → x ≤ 314499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 626 ≤ k := by omega
  have h2 : k ≤ 628 := by omega
  interval_cases k
  · exact leaf31_window626 x (by omega) (by omega) he
  · exact leaf31_window627 x (by omega) (by omega) he
  · exact leaf31_window628 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 314500000 through 315999998 by the banded
list, the fourth quarter of the chunk. Union of the 3 kernel checked
500000 shifted-bitmap windows leaf31_window629 through leaf31_window631,
so it is strictly easier than the whole chunk. -/
theorem leaf31_d : ∀ x : ℕ, 314500000 ≤ x → x ≤ 315999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 629 ≤ k := by omega
  have h2 : k ≤ 631 := by omega
  interval_cases k
  · exact leaf31_window629 x (by omega) (by omega) he
  · exact leaf31_window630 x (by omega) (by omega) he
  · exact leaf31_window631 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 316000000 through 316999998 by the banded
list, the first half of the upper half of the chunk. Union of the 2 kernel checked
500000 shifted-bitmap windows leaf31_window632 through leaf31_window633,
so it is strictly easier than the whole chunk. -/
theorem leaf31_e : ∀ x : ℕ, 316000000 ≤ x → x ≤ 316999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 632 ≤ k := by omega
  have h2 : k ≤ 633 := by omega
  interval_cases k
  · exact leaf31_window632 x (by omega) (by omega) he
  · exact leaf31_window633 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 317000000 through 317999998 by the banded
list, the second half of the upper half of the chunk. Union of the 2 kernel checked
500000 shifted-bitmap windows leaf31_window634 through leaf31_window635,
so it is strictly easier than the whole chunk. -/
theorem leaf31_f : ∀ x : ℕ, 317000000 ≤ x → x ≤ 317999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 634 ≤ k := by omega
  have h2 : k ≤ 635 := by omega
  interval_cases k
  · exact leaf31_window634 x (by omega) (by omega) he
  · exact leaf31_window635 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 318000000 through 318999998 by the banded
list, the third half of the upper half of the chunk. Union of the 2 kernel checked
500000 shifted-bitmap windows leaf31_window636 through leaf31_window637,
so it is strictly easier than the whole chunk. -/
theorem leaf31_g : ∀ x : ℕ, 318000000 ≤ x → x ≤ 318999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 636 ≤ k := by omega
  have h2 : k ≤ 637 := by omega
  interval_cases k
  · exact leaf31_window636 x (by omega) (by omega) he
  · exact leaf31_window637 x (by omega) (by omega) he

/-- LEAF: coverage of the even offsets 319000000 through 319999998 by the banded
list, the last half of the upper half of the chunk. Union of the 2 kernel checked
500000 shifted-bitmap windows leaf31_window638 through leaf31_window639,
so it is strictly easier than the whole chunk. -/
theorem leaf31_h : ∀ x : ℕ, 319000000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 638 ≤ k := by omega
  have h2 : k ≤ 639 := by omega
  interval_cases k
  · exact leaf31_window638 x (by omega) (by omega) he
  · exact leaf31_window639 x (by omega) (by omega) he

/-- Assembly of the split: the eight leaf coverage lemmas on consecutive
subranges of 310000000 through 319999998 give the full chunk, by the 500000
window index of x. Proved from the leaves. -/
theorem cover_chunk31_F8095 : ∀ x : ℕ, 310000000 ≤ x → x ≤ 319999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 620 ≤ k := by omega
  have h2 : k ≤ 639 := by omega
  interval_cases k
  · exact leaf31_a x (by omega) (by omega) he
  · exact leaf31_a x (by omega) (by omega) he
  · exact leaf31_a x (by omega) (by omega) he
  · exact leaf31_b x (by omega) (by omega) he
  · exact leaf31_b x (by omega) (by omega) he
  · exact leaf31_b x (by omega) (by omega) he
  · exact leaf31_c x (by omega) (by omega) he
  · exact leaf31_c x (by omega) (by omega) he
  · exact leaf31_c x (by omega) (by omega) he
  · exact leaf31_d x (by omega) (by omega) he
  · exact leaf31_d x (by omega) (by omega) he
  · exact leaf31_d x (by omega) (by omega) he
  · exact leaf31_e x (by omega) (by omega) he
  · exact leaf31_e x (by omega) (by omega) he
  · exact leaf31_f x (by omega) (by omega) he
  · exact leaf31_f x (by omega) (by omega) he
  · exact leaf31_g x (by omega) (by omega) he
  · exact leaf31_g x (by omega) (by omega) he
  · exact leaf31_h x (by omega) (by omega) he
  · exact leaf31_h x (by omega) (by omega) he

end LeanLab.DtRS1998.Table2Band200
