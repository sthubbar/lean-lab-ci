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

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 830500000 through 830999998. -/
private theorem win830500000 : ∀ x : ℕ, 830500000 ≤ x → x ≤ 830999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 830500000) (x1 := 830999998) (lo := 830500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 831000000 through 831499998. -/
private theorem win831000000 : ∀ x : ℕ, 831000000 ≤ x → x ≤ 831499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 831000000) (x1 := 831499998) (lo := 831000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 831500000 through 831999998. -/
private theorem win831500000 : ∀ x : ℕ, 831500000 ≤ x → x ≤ 831999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 831500000) (x1 := 831999998) (lo := 831500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 832000000 through 832499998. -/
private theorem win832000000 : ∀ x : ℕ, 832000000 ≤ x → x ≤ 832499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 832000000) (x1 := 832499998) (lo := 832000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 832500000 through 832999998. -/
private theorem win832500000 : ∀ x : ℕ, 832500000 ≤ x → x ≤ 832999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 832500000) (x1 := 832999998) (lo := 832500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 833000000 through 833499998. -/
private theorem win833000000 : ∀ x : ℕ, 833000000 ≤ x → x ≤ 833499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 833000000) (x1 := 833499998) (lo := 833000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 833500000 through 833999998. -/
private theorem win833500000 : ∀ x : ℕ, 833500000 ≤ x → x ≤ 833999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 833500000) (x1 := 833999998) (lo := 833500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 834000000 through 834499998. -/
private theorem win834000000 : ∀ x : ℕ, 834000000 ≤ x → x ≤ 834499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 834000000) (x1 := 834499998) (lo := 834000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 834500000 through 834999998. -/
private theorem win834500000 : ∀ x : ℕ, 834500000 ≤ x → x ≤ 834999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 834500000) (x1 := 834999998) (lo := 834500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 837500000 through 837999998. -/
private theorem win837500000 : ∀ x : ℕ, 837500000 ≤ x → x ≤ 837999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 837500000) (x1 := 837999998) (lo := 837500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 838000000 through 838499998. -/
private theorem win838000000 : ∀ x : ℕ, 838000000 ≤ x → x ≤ 838499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 838000000) (x1 := 838499998) (lo := 838000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 838500000 through 838999998. -/
private theorem win838500000 : ∀ x : ℕ, 838500000 ≤ x → x ≤ 838999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 838500000) (x1 := 838999998) (lo := 838500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 839000000 through 839499998. -/
private theorem win839000000 : ∀ x : ℕ, 839000000 ≤ x → x ≤ 839499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 839000000) (x1 := 839499998) (lo := 839000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207 shifted bitmap window, kernel checked: the even offsets 839500000 through 839999998. -/
private theorem win839500000 : ∀ x : ℕ, 839500000 ≤ x → x ≤ 839999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 839500000) (x1 := 839999998) (lo := 839500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window for the first half million of the target range. -/
theorem chunk83_window0 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 830499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 830000000) (x1 := 830499998) (lo := 830000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF The first quarter of the target range checks prime small complements for every even integer from 830000000 through 832499998. -/
theorem leaf_cover_chunk83_first_quarter : ∀ x : ℕ, 830000000 ≤ x → x ≤ 832499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1660 ≤ k := by omega
  have h2 : k ≤ 1664 := by omega
  interval_cases k
  · exact chunk83_window0 x (by omega) (by omega) he
  · exact win830500000 x (by omega) (by omega) he
  · exact win831000000 x (by omega) (by omega) he
  · exact win831500000 x (by omega) (by omega) he
  · exact win832000000 x (by omega) (by omega) he

/-- LEAF The second quarter of the target range checks prime small complements for every even integer from 832500000 through 834999998. -/
theorem leaf_cover_chunk83_second_quarter : ∀ x : ℕ, 832500000 ≤ x → x ≤ 834999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1665 ≤ k := by omega
  have h2 : k ≤ 1669 := by omega
  interval_cases k
  · exact win832500000 x (by omega) (by omega) he
  · exact win833000000 x (by omega) (by omega) he
  · exact win833500000 x (by omega) (by omega) he
  · exact win834000000 x (by omega) (by omega) he
  · exact win834500000 x (by omega) (by omega) he

/-- LEAF The third quarter of the target range checks prime small complements for every even integer from 835000000 through 837499998. -/
theorem leaf_cover_chunk83_third_quarter : ∀ x : ℕ, 835000000 ≤ x → x ≤ 837499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 835000000) (x1 := 837499998) (lo := 835000189) (W := 2899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF The fourth quarter of the target range checks prime small complements for every even integer from 837500000 through 839999998. -/
theorem leaf_cover_chunk83_fourth_quarter : ∀ x : ℕ, 837500000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1675 ≤ k := by omega
  have h2 : k ≤ 1679 := by omega
  interval_cases k
  · exact win837500000 x (by omega) (by omega) he
  · exact win838000000 x (by omega) (by omega) he
  · exact win838500000 x (by omega) (by omega) he
  · exact win839000000 x (by omega) (by omega) he
  · exact win839500000 x (by omega) (by omega) he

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
