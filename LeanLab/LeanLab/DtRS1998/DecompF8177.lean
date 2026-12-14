/-
SPLIT of cover_chunk83 for FREE-nv-4 task8177.

The finite shifted-sieve argument divides the target range into four consecutive
blocks. Each block is a separate coverage leaf. The assembly is proved from the
four leaves and contains no sorry.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8177

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option Elab.async false

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 830000000 through 830499998. -/
private theorem win0 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 830499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 830000000) (x1 := 830499998) (lo := 830000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 830500000 through 830999998. -/
private theorem win1 : ∀ x : ℕ, 830500000 ≤ x → x ≤ 830999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 830500000) (x1 := 830999998) (lo := 830500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 831000000 through 831499998. -/
private theorem win2 : ∀ x : ℕ, 831000000 ≤ x → x ≤ 831499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 831000000) (x1 := 831499998) (lo := 831000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 831500000 through 831999998. -/
private theorem win3 : ∀ x : ℕ, 831500000 ≤ x → x ≤ 831999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 831500000) (x1 := 831999998) (lo := 831500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 832000000 through 832499998. -/
private theorem win4 : ∀ x : ℕ, 832000000 ≤ x → x ≤ 832499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 832000000) (x1 := 832499998) (lo := 832000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 832500000 through 832999998. -/
private theorem win5 : ∀ x : ℕ, 832500000 ≤ x → x ≤ 832999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 832500000) (x1 := 832999998) (lo := 832500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 833000000 through 833499998. -/
private theorem win6 : ∀ x : ℕ, 833000000 ≤ x → x ≤ 833499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 833000000) (x1 := 833499998) (lo := 833000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 833500000 through 833999998. -/
private theorem win7 : ∀ x : ℕ, 833500000 ≤ x → x ≤ 833999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 833500000) (x1 := 833999998) (lo := 833500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 834000000 through 834499998. -/
private theorem win8 : ∀ x : ℕ, 834000000 ≤ x → x ≤ 834499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 834000000) (x1 := 834499998) (lo := 834000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 834500000 through 834999998. -/
private theorem win9 : ∀ x : ℕ, 834500000 ≤ x → x ≤ 834999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 834500000) (x1 := 834999998) (lo := 834500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 835000000 through 835499998. -/
private theorem win10 : ∀ x : ℕ, 835000000 ≤ x → x ≤ 835499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 835000000) (x1 := 835499998) (lo := 835000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 835500000 through 835999998. -/
private theorem win11 : ∀ x : ℕ, 835500000 ≤ x → x ≤ 835999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 835500000) (x1 := 835999998) (lo := 835500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 836000000 through 836499998. -/
private theorem win12 : ∀ x : ℕ, 836000000 ≤ x → x ≤ 836499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 836000000) (x1 := 836499998) (lo := 836000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 836500000 through 836999998. -/
private theorem win13 : ∀ x : ℕ, 836500000 ≤ x → x ≤ 836999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 836500000) (x1 := 836999998) (lo := 836500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 837000000 through 837499998. -/
private theorem win14 : ∀ x : ℕ, 837000000 ≤ x → x ≤ 837499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 837000000) (x1 := 837499998) (lo := 837000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 837500000 through 837999998. -/
private theorem win15 : ∀ x : ℕ, 837500000 ≤ x → x ≤ 837999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 837500000) (x1 := 837999998) (lo := 837500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 838000000 through 838499998. -/
private theorem win16 : ∀ x : ℕ, 838000000 ≤ x → x ≤ 838499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 838000000) (x1 := 838499998) (lo := 838000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 838500000 through 838999998. -/
private theorem win17 : ∀ x : ℕ, 838500000 ≤ x → x ≤ 838999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 838500000) (x1 := 838999998) (lo := 838500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 839000000 through 839499998. -/
private theorem win18 : ∀ x : ℕ, 839000000 ≤ x → x ≤ 839499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 839000000) (x1 := 839499998) (lo := 839000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted-bitmap window, kernel checked: the even offsets 839500000 through 839999998. -/
private theorem win19 : ∀ x : ℕ, 839500000 ≤ x → x ≤ 839999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 839500000) (x1 := 839999998) (lo := 839500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF The first quarter of the target range checks prime small complements for every even integer from 830000000 through 832499998. -/
theorem leaf_cover_chunk83_first_quarter : ∀ x : ℕ, 830000000 ≤ x → x ≤ 832499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1660 ≤ k := by omega
  have h2 : k ≤ 1664 := by omega
  interval_cases k
  · exact win0 x (by omega) (by omega) he
  · exact win1 x (by omega) (by omega) he
  · exact win2 x (by omega) (by omega) he
  · exact win3 x (by omega) (by omega) he
  · exact win4 x (by omega) (by omega) he

/-- LEAF The second quarter of the target range checks prime small complements for every even integer from 832500000 through 834999998. -/
theorem leaf_cover_chunk83_second_quarter : ∀ x : ℕ, 832500000 ≤ x → x ≤ 834999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1665 ≤ k := by omega
  have h2 : k ≤ 1669 := by omega
  interval_cases k
  · exact win5 x (by omega) (by omega) he
  · exact win6 x (by omega) (by omega) he
  · exact win7 x (by omega) (by omega) he
  · exact win8 x (by omega) (by omega) he
  · exact win9 x (by omega) (by omega) he

/-- LEAF The third quarter of the target range checks prime small complements for every even integer from 835000000 through 837499998. -/
theorem leaf_cover_chunk83_third_quarter : ∀ x : ℕ, 835000000 ≤ x → x ≤ 837499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1670 ≤ k := by omega
  have h2 : k ≤ 1674 := by omega
  interval_cases k
  · exact win10 x (by omega) (by omega) he
  · exact win11 x (by omega) (by omega) he
  · exact win12 x (by omega) (by omega) he
  · exact win13 x (by omega) (by omega) he
  · exact win14 x (by omega) (by omega) he

/-- LEAF The fourth quarter of the target range checks prime small complements for every even integer from 837500000 through 839999998. -/
theorem leaf_cover_chunk83_fourth_quarter : ∀ x : ℕ, 837500000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1675 ≤ k := by omega
  have h2 : k ≤ 1679 := by omega
  interval_cases k
  · exact win15 x (by omega) (by omega) he
  · exact win16 x (by omega) (by omega) he
  · exact win17 x (by omega) (by omega) he
  · exact win18 x (by omega) (by omega) he
  · exact win19 x (by omega) (by omega) he

/-- The four quarter leaves partition the full target interval and supply the prime complement witness. -/
theorem cover_chunk83_F8177 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  rcases Nat.lt_or_ge x 832500000 with h1 | h1
  · exact leaf_cover_chunk83_first_quarter x hx0 (by omega) he
  · rcases Nat.lt_or_ge x 835000000 with h2 | h2
    · exact leaf_cover_chunk83_second_quarter x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 837500000 with h3 | h3
      · exact leaf_cover_chunk83_third_quarter x (by omega) (by omega) he
      · exact leaf_cover_chunk83_fourth_quarter x (by omega) hx1 he

#print axioms cover_chunk83_F8177

end LeanLab.DtRS1998.DecompF8177
