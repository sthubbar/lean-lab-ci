/-
Split of `cover_chunk46` from `Table2Band200Leaves.lean`.

The interval from 460000000 through 469999998 is divided into four consecutive
blocks of 2500000 even offsets each.  Each block is a separate coverage leaf.
The assembly selects the block containing x after division by 2500000.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 460000000 through 460499998. It proves primality
of small complements only. -/
private theorem window920 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 460499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 460000000) (x1 := 460499998) (lo := 460000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 460500000 through 460999998. It proves primality
of small complements only. -/
private theorem window921 : ∀ x : ℕ, 460500000 ≤ x → x ≤ 460999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 460500000) (x1 := 460999998) (lo := 460500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 461000000 through 461499998. It proves primality
of small complements only. -/
private theorem window922 : ∀ x : ℕ, 461000000 ≤ x → x ≤ 461499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 461000000) (x1 := 461499998) (lo := 461000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 461500000 through 461999998. It proves primality
of small complements only. -/
private theorem window923 : ∀ x : ℕ, 461500000 ≤ x → x ≤ 461999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 461500000) (x1 := 461999998) (lo := 461500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 462000000 through 462499998. It proves primality
of small complements only. -/
private theorem window924 : ∀ x : ℕ, 462000000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 462000000) (x1 := 462499998) (lo := 462000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 462500000 through 462999998. It proves primality
of small complements only. -/
private theorem window925 : ∀ x : ℕ, 462500000 ≤ x → x ≤ 462999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 462500000) (x1 := 462999998) (lo := 462500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 463000000 through 463499998. It proves primality
of small complements only. -/
private theorem window926 : ∀ x : ℕ, 463000000 ≤ x → x ≤ 463499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 463000000) (x1 := 463499998) (lo := 463000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 463500000 through 463999998. It proves primality
of small complements only. -/
private theorem window927 : ∀ x : ℕ, 463500000 ≤ x → x ≤ 463999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 463500000) (x1 := 463999998) (lo := 463500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 464000000 through 464499998. It proves primality
of small complements only. -/
private theorem window928 : ∀ x : ℕ, 464000000 ≤ x → x ≤ 464499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 464000000) (x1 := 464499998) (lo := 464000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 464500000 through 464999998. It proves primality
of small complements only. -/
private theorem window929 : ∀ x : ℕ, 464500000 ≤ x → x ≤ 464999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 464500000) (x1 := 464999998) (lo := 464500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 465000000 through 465499998. It proves primality
of small complements only. -/
private theorem window930 : ∀ x : ℕ, 465000000 ≤ x → x ≤ 465499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 465000000) (x1 := 465499998) (lo := 465000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 465500000 through 465999998. It proves primality
of small complements only. -/
private theorem window931 : ∀ x : ℕ, 465500000 ≤ x → x ≤ 465999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 465500000) (x1 := 465999998) (lo := 465500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 466000000 through 466499998. It proves primality
of small complements only. -/
private theorem window932 : ∀ x : ℕ, 466000000 ≤ x → x ≤ 466499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 466000000) (x1 := 466499998) (lo := 466000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 466500000 through 466999998. It proves primality
of small complements only. -/
private theorem window933 : ∀ x : ℕ, 466500000 ≤ x → x ≤ 466999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 466500000) (x1 := 466999998) (lo := 466500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 467000000 through 467499998. It proves primality
of small complements only. -/
private theorem window934 : ∀ x : ℕ, 467000000 ≤ x → x ≤ 467499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 467000000) (x1 := 467499998) (lo := 467000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 467500000 through 467999998. It proves primality
of small complements only. -/
private theorem window935 : ∀ x : ℕ, 467500000 ≤ x → x ≤ 467999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 467500000) (x1 := 467999998) (lo := 467500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 468000000 through 468499998. It proves primality
of small complements only. -/
private theorem window936 : ∀ x : ℕ, 468000000 ≤ x → x ≤ 468499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 468000000) (x1 := 468499998) (lo := 468000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 468500000 through 468999998. It proves primality
of small complements only. -/
private theorem window937 : ∀ x : ℕ, 468500000 ≤ x → x ≤ 468999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 468500000) (x1 := 468999998) (lo := 468500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 469000000 through 469499998. It proves primality
of small complements only. -/
private theorem window938 : ∀ x : ℕ, 469000000 ≤ x → x ≤ 469499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 469000000) (x1 := 469499998) (lo := 469000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 469500000 through 469999998. It proves primality
of small complements only. -/
private theorem window939 : ∀ x : ℕ, 469500000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 469500000) (x1 := 469999998) (lo := 469500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Two adjacent covered windows cover their union. -/
private theorem cover_glue {a b c : ℕ} (hb : 2 ∣ b)
    (h1 : ∀ x : ℕ, a ≤ x → x ≤ b → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime)
    (h2 : ∀ x : ℕ, b + 2 ≤ x → x ≤ c → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime) :
    ∀ x : ℕ, a ≤ x → x ≤ c → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x ha hc he
  by_cases h : x ≤ b
  · exact h1 x ha h he
  · exact h2 x (by omega) hc he

/-- PROVED 2026-12-08 from window920 through window924, formerly a LEAF. The first quarter of the coverage interval. Every even offset from
460000000 through 462499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_first : ∀ x : ℕ, 460000000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue (by norm_num)
    (cover_glue (by norm_num) (cover_glue (by norm_num) (cover_glue (by norm_num)
      window920 window921) window922) window923) window924 x hx0 hx1 he

/-- PROVED 2026-12-08 from window925 through window929, formerly a LEAF. The second quarter of the coverage interval. Every even offset from
462500000 through 464999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_second : ∀ x : ℕ, 462500000 ≤ x → x ≤ 464999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue (by norm_num)
    (cover_glue (by norm_num) (cover_glue (by norm_num) (cover_glue (by norm_num)
      window925 window926) window927) window928) window929 x hx0 hx1 he

/-- PROVED 2026-12-08 from window930 through window934, formerly a LEAF. The third quarter of the coverage interval. Every even offset from
465000000 through 467499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_third : ∀ x : ℕ, 465000000 ≤ x → x ≤ 467499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue (by norm_num)
    (cover_glue (by norm_num) (cover_glue (by norm_num) (cover_glue (by norm_num)
      window930 window931) window932) window933) window934 x hx0 hx1 he

/-- PROVED 2026-12-08 from window935 through window939, formerly a LEAF. The fourth quarter of the coverage interval. Every even offset from
467500000 through 469999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_fourth : ∀ x : ℕ, 467500000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact cover_glue (by norm_num)
    (cover_glue (by norm_num) (cover_glue (by norm_num) (cover_glue (by norm_num)
      window935 window936) window937) window938) window939 x hx0 hx1 he

/-- The four quarter leaves cover the whole interval. Division by 2500000
identifies the quarter containing x, and each case uses the corresponding leaf. -/
theorem cover_chunk46_F6765 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 184 ≤ k := by omega
  have h2 : k ≤ 187 := by omega
  interval_cases k
  · exact leaf_cover_chunk46_first x (by omega) (by omega) he
  · exact leaf_cover_chunk46_second x (by omega) (by omega) he
  · exact leaf_cover_chunk46_third x (by omega) (by omega) he
  · exact leaf_cover_chunk46_fourth x (by omega) (by omega) he
#print axioms leaf_cover_chunk46_first
#print axioms leaf_cover_chunk46_second
#print axioms leaf_cover_chunk46_third
#print axioms leaf_cover_chunk46_fourth
#print axioms cover_chunk46_F6765

end LeanLab.DtRS1998.Table2Band200
