/-
SPLIT of `cover_chunk72` from `Table2Band200Leaves.lean`.

The interval from 720000000 through 729999998 is divided into four consecutive
blocks of 2500000 even offsets each. Each block is a separate coverage leaf.
The assembly selects the block containing x after division by 2500000.

The underlying method is the shifted prime sieve on page 207 of P0037. The
banded offsets are the Table 2 row 200 data. A later worker can close each
block with five 500000-wide kernel-checked sieve windows.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 720000000 through 720499998. -/
private theorem windowF6811_720000000 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 720499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 720000000) (x1 := 720499998) (lo := 720000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 720500000 through 720999998. -/
private theorem windowF6811_720500000 : ∀ x : ℕ, 720500000 ≤ x → x ≤ 720999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 720500000) (x1 := 720999998) (lo := 720500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 721000000 through 721499998. -/
private theorem windowF6811_721000000 : ∀ x : ℕ, 721000000 ≤ x → x ≤ 721499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 721000000) (x1 := 721499998) (lo := 721000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 721500000 through 721999998. -/
private theorem windowF6811_721500000 : ∀ x : ℕ, 721500000 ≤ x → x ≤ 721999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 721500000) (x1 := 721999998) (lo := 721500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 722000000 through 722499998. -/
private theorem windowF6811_722000000 : ∀ x : ℕ, 722000000 ≤ x → x ≤ 722499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 722000000) (x1 := 722499998) (lo := 722000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 722500000 through 722999998. -/
private theorem windowF6811_722500000 : ∀ x : ℕ, 722500000 ≤ x → x ≤ 722999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 722500000) (x1 := 722999998) (lo := 722500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 723000000 through 723499998. -/
private theorem windowF6811_723000000 : ∀ x : ℕ, 723000000 ≤ x → x ≤ 723499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 723000000) (x1 := 723499998) (lo := 723000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 723500000 through 723999998. -/
private theorem windowF6811_723500000 : ∀ x : ℕ, 723500000 ≤ x → x ≤ 723999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 723500000) (x1 := 723999998) (lo := 723500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 724000000 through 724499998. -/
private theorem windowF6811_724000000 : ∀ x : ℕ, 724000000 ≤ x → x ≤ 724499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 724000000) (x1 := 724499998) (lo := 724000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 724500000 through 724999998. -/
private theorem windowF6811_724500000 : ∀ x : ℕ, 724500000 ≤ x → x ≤ 724999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 724500000) (x1 := 724999998) (lo := 724500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 725000000 through 725499998. -/
private theorem windowF6811_725000000 : ∀ x : ℕ, 725000000 ≤ x → x ≤ 725499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 725000000) (x1 := 725499998) (lo := 725000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 725500000 through 725999998. -/
private theorem windowF6811_725500000 : ∀ x : ℕ, 725500000 ≤ x → x ≤ 725999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 725500000) (x1 := 725999998) (lo := 725500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 726000000 through 726499998. -/
private theorem windowF6811_726000000 : ∀ x : ℕ, 726000000 ≤ x → x ≤ 726499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 726000000) (x1 := 726499998) (lo := 726000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 726500000 through 726999998. -/
private theorem windowF6811_726500000 : ∀ x : ℕ, 726500000 ≤ x → x ≤ 726999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 726500000) (x1 := 726999998) (lo := 726500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 727000000 through 727499998. -/
private theorem windowF6811_727000000 : ∀ x : ℕ, 727000000 ≤ x → x ≤ 727499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 727000000) (x1 := 727499998) (lo := 727000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 727500000 through 727999998. -/
private theorem windowF6811_727500000 : ∀ x : ℕ, 727500000 ≤ x → x ≤ 727999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 727500000) (x1 := 727999998) (lo := 727500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 728000000 through 728499998. -/
private theorem windowF6811_728000000 : ∀ x : ℕ, 728000000 ≤ x → x ≤ 728499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 728000000) (x1 := 728499998) (lo := 728000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 728500000 through 728999998. -/
private theorem windowF6811_728500000 : ∀ x : ℕ, 728500000 ≤ x → x ≤ 728999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 728500000) (x1 := 728999998) (lo := 728500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 729000000 through 729499998. -/
private theorem windowF6811_729000000 : ∀ x : ℕ, 729000000 ≤ x → x ≤ 729499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 729000000) (x1 := 729499998) (lo := 729000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 729500000 through 729999998. -/
private theorem windowF6811_729500000 : ∀ x : ℕ, 729500000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 729500000) (x1 := 729999998) (lo := 729500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: The first quarter of the coverage interval. Every even offset from
720000000 through 722499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_first : ∀ x : ℕ, 720000000 ≤ x → x ≤ 722499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1440 ≤ k := by omega
  have h2 : k ≤ 1444 := by omega
  interval_cases k
  · exact windowF6811_720000000 x (by omega) (by omega) he
  · exact windowF6811_720500000 x (by omega) (by omega) he
  · exact windowF6811_721000000 x (by omega) (by omega) he
  · exact windowF6811_721500000 x (by omega) (by omega) he
  · exact windowF6811_722000000 x (by omega) (by omega) he


/-- LEAF: The second quarter of the coverage interval. Every even offset from
722500000 through 724999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_second : ∀ x : ℕ, 722500000 ≤ x → x ≤ 724999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1445 ≤ k := by omega
  have h2 : k ≤ 1449 := by omega
  interval_cases k
  · exact windowF6811_722500000 x (by omega) (by omega) he
  · exact windowF6811_723000000 x (by omega) (by omega) he
  · exact windowF6811_723500000 x (by omega) (by omega) he
  · exact windowF6811_724000000 x (by omega) (by omega) he
  · exact windowF6811_724500000 x (by omega) (by omega) he


/-- LEAF: The third quarter of the coverage interval. Every even offset from
725000000 through 727499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_third : ∀ x : ℕ, 725000000 ≤ x → x ≤ 727499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1450 ≤ k := by omega
  have h2 : k ≤ 1454 := by omega
  interval_cases k
  · exact windowF6811_725000000 x (by omega) (by omega) he
  · exact windowF6811_725500000 x (by omega) (by omega) he
  · exact windowF6811_726000000 x (by omega) (by omega) he
  · exact windowF6811_726500000 x (by omega) (by omega) he
  · exact windowF6811_727000000 x (by omega) (by omega) he


/-- LEAF: The fourth quarter of the coverage interval. Every even offset from
727500000 through 729999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk72_fourth : ∀ x : ℕ, 727500000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1455 ≤ k := by omega
  have h2 : k ≤ 1459 := by omega
  interval_cases k
  · exact windowF6811_727500000 x (by omega) (by omega) he
  · exact windowF6811_728000000 x (by omega) (by omega) he
  · exact windowF6811_728500000 x (by omega) (by omega) he
  · exact windowF6811_729000000 x (by omega) (by omega) he
  · exact windowF6811_729500000 x (by omega) (by omega) he


/-- The four quarter leaves cover the whole interval. Division by 2500000
identifies the quarter containing x, and each case uses the corresponding leaf. -/
theorem cover_chunk72_F6811 : ∀ x : ℕ, 720000000 ≤ x → x ≤ 729999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 288 ≤ k := by omega
  have h2 : k ≤ 291 := by omega
  interval_cases k
  · exact leaf_cover_chunk72_first x (by omega) (by omega) he
  · exact leaf_cover_chunk72_second x (by omega) (by omega) he
  · exact leaf_cover_chunk72_third x (by omega) (by omega) he
  · exact leaf_cover_chunk72_fourth x (by omega) (by omega) he

#print axioms cover_chunk72_F6811

end LeanLab.DtRS1998.Table2Band200
