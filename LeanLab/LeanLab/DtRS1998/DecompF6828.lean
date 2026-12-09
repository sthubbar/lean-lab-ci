/-
SPLIT of `cover_chunk89` from `Table2Band200Leaves.lean` for FREE-nv-5 task6828.
The argument is the finite shifted-sieve check for Table 2 row 200.  Two
half-domain coverage estimates replace the single full-domain estimate.
AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[890000000, 890499998]`; the window ends at
`890000189 + 899349 = 890899538 ≤ B2`, so each complement `x + d ≤ 890499998 + 399539` is inside the
certified sieve range. -/
private theorem win_a0 :
    ∀ x : ℕ, 890000000 ≤ x → x ≤ 890499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 890000000) (x1 := 890499998)
    (lo := 890000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[890500000, 890999998]`; the window ends at
`890500189 + 899349 = 891399538 ≤ B2`, so each complement `x + d ≤ 890999998 + 399539` is inside the
certified sieve range. -/
private theorem win_a1 :
    ∀ x : ℕ, 890500000 ≤ x → x ≤ 890999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 890500000) (x1 := 890999998)
    (lo := 890500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[891000000, 891499998]`; the window ends at
`891000189 + 899349 = 891899538 ≤ B2`, so each complement `x + d ≤ 891499998 + 399539` is inside the
certified sieve range. -/
private theorem win_a2 :
    ∀ x : ℕ, 891000000 ≤ x → x ≤ 891499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 891000000) (x1 := 891499998)
    (lo := 891000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[891500000, 891999998]`; the window ends at
`891500189 + 899349 = 892399538 ≤ B2`, so each complement `x + d ≤ 891999998 + 399539` is inside the
certified sieve range. -/
private theorem win_a3 :
    ∀ x : ℕ, 891500000 ≤ x → x ≤ 891999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 891500000) (x1 := 891999998)
    (lo := 891500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[892000000, 892499998]`; the window ends at
`892000189 + 899349 = 892899538 ≤ B2`, so each complement `x + d ≤ 892499998 + 399539` is inside the
certified sieve range. -/
private theorem win_a4 :
    ∀ x : ℕ, 892000000 ≤ x → x ≤ 892499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 892000000) (x1 := 892499998)
    (lo := 892000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[892500000, 892999998]`; the window ends at
`892500189 + 899349 = 893399538 ≤ B2`, so each complement `x + d ≤ 892999998 + 399539` is inside the
certified sieve range. -/
private theorem win_a5 :
    ∀ x : ℕ, 892500000 ≤ x → x ≤ 892999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 892500000) (x1 := 892999998)
    (lo := 892500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[893000000, 893499998]`; the window ends at
`893000189 + 899349 = 893899538 ≤ B2`, so each complement `x + d ≤ 893499998 + 399539` is inside the
certified sieve range. -/
private theorem win_a6 :
    ∀ x : ℕ, 893000000 ≤ x → x ≤ 893499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 893000000) (x1 := 893499998)
    (lo := 893000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[893500000, 893999998]`; the window ends at
`893500189 + 899349 = 894399538 ≤ B2`, so each complement `x + d ≤ 893999998 + 399539` is inside the
certified sieve range. -/
private theorem win_a7 :
    ∀ x : ℕ, 893500000 ≤ x → x ≤ 893999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 893500000) (x1 := 893999998)
    (lo := 893500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[894000000, 894499998]`; the window ends at
`894000189 + 899349 = 894899538 ≤ B2`, so each complement `x + d ≤ 894499998 + 399539` is inside the
certified sieve range. -/
private theorem win_a8 :
    ∀ x : ℕ, 894000000 ≤ x → x ≤ 894499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 894000000) (x1 := 894499998)
    (lo := 894000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[894500000, 894999998]`; the window ends at
`894500189 + 899349 = 895399538 ≤ B2`, so each complement `x + d ≤ 894999998 + 399539` is inside the
certified sieve range. -/
private theorem win_a9 :
    ∀ x : ℕ, 894500000 ≤ x → x ≤ 894999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 894500000) (x1 := 894999998)
    (lo := 894500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: First half of chunk 89.  Every even integer from 890000000 up to
but excluding 895000000 has a prime small complement in the banded list.
This finite coverage estimate uses only half of the original domain. -/
theorem leaf_chunk89_first_half : ∀ x : ℕ, 890000000 ≤ x → x < 895000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  have he' : 2 ∣ x := ⟨k, hk⟩
  rcases Nat.lt_or_ge x 890500000 with h | h
  · exact win_a0 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 891000000 with h | h
  · exact win_a1 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 891500000 with h | h
  · exact win_a2 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 892000000 with h | h
  · exact win_a3 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 892500000 with h | h
  · exact win_a4 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 893000000 with h | h
  · exact win_a5 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 893500000 with h | h
  · exact win_a6 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 894000000 with h | h
  · exact win_a7 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 894500000 with h | h
  · exact win_a8 x (by omega) (by omega) he'
  · exact win_a9 x (by omega) (by omega) he'

/-- The lower endpoint satisfies the first-half hypotheses. -/
example : 890000000 ≤ 890000000 ∧ 890000000 < 895000000 ∧ 2 ∣ 890000000 := by
  norm_num

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[895000000, 895499998]`; the window ends at
`895000189 + 899349 = 895899538 ≤ B2`, so each complement `x + d ≤ 895499998 + 399539` is inside the
certified sieve range. -/
private theorem win_b0 :
    ∀ x : ℕ, 895000000 ≤ x → x ≤ 895499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 895000000) (x1 := 895499998)
    (lo := 895000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[895500000, 895999998]`; the window ends at
`895500189 + 899349 = 896399538 ≤ B2`, so each complement `x + d ≤ 895999998 + 399539` is inside the
certified sieve range. -/
private theorem win_b1 :
    ∀ x : ℕ, 895500000 ≤ x → x ≤ 895999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 895500000) (x1 := 895999998)
    (lo := 895500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[896000000, 896499998]`; the window ends at
`896000189 + 899349 = 896899538 ≤ B2`, so each complement `x + d ≤ 896499998 + 399539` is inside the
certified sieve range. -/
private theorem win_b2 :
    ∀ x : ℕ, 896000000 ≤ x → x ≤ 896499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 896000000) (x1 := 896499998)
    (lo := 896000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[896500000, 896999998]`; the window ends at
`896500189 + 899349 = 897399538 ≤ B2`, so each complement `x + d ≤ 896999998 + 399539` is inside the
certified sieve range. -/
private theorem win_b3 :
    ∀ x : ℕ, 896500000 ≤ x → x ≤ 896999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 896500000) (x1 := 896999998)
    (lo := 896500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[897000000, 897499998]`; the window ends at
`897000189 + 899349 = 897899538 ≤ B2`, so each complement `x + d ≤ 897499998 + 399539` is inside the
certified sieve range. -/
private theorem win_b4 :
    ∀ x : ℕ, 897000000 ≤ x → x ≤ 897499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 897000000) (x1 := 897499998)
    (lo := 897000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[897500000, 897999998]`; the window ends at
`897500189 + 899349 = 898399538 ≤ B2`, so each complement `x + d ≤ 897999998 + 399539` is inside the
certified sieve range. -/
private theorem win_b5 :
    ∀ x : ℕ, 897500000 ≤ x → x ≤ 897999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 897500000) (x1 := 897999998)
    (lo := 897500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[898000000, 898499998]`; the window ends at
`898000189 + 899349 = 898899538 ≤ B2`, so each complement `x + d ≤ 898499998 + 399539` is inside the
certified sieve range. -/
private theorem win_b6 :
    ∀ x : ℕ, 898000000 ≤ x → x ≤ 898499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 898000000) (x1 := 898499998)
    (lo := 898000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[898500000, 898999998]`; the window ends at
`898500189 + 899349 = 899399538 ≤ B2`, so each complement `x + d ≤ 898999998 + 399539` is inside the
certified sieve range. -/
private theorem win_b7 :
    ∀ x : ℕ, 898500000 ≤ x → x ≤ 898999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 898500000) (x1 := 898999998)
    (lo := 898500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[899000000, 899499998]`; the window ends at
`899000189 + 899349 = 899899538 ≤ B2`, so each complement `x + d ≤ 899499998 + 399539` is inside the
certified sieve range. -/
private theorem win_b8 :
    ∀ x : ℕ, 899000000 ≤ x → x ≤ 899499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 899000000) (x1 := 899499998)
    (lo := 899000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper.  One kernel-checked shifted window of the banded list
`Table2Band200Data.offsets` covers the even `x` in `[899500000, 899999998]`; the window ends at
`899500189 + 899349 = 900399538 ≤ B2`, so each complement `x + d ≤ 899999998 + 399539` is inside the
certified sieve range. -/
private theorem win_b9 :
    ∀ x : ℕ, 899500000 ≤ x → x ≤ 899999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 899500000) (x1 := 899999998)
    (lo := 899500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: Second half of chunk 89.  Every even integer from 895000000 through
899999998 has a prime small complement in the banded list.  This finite
coverage estimate uses only half of the original domain. -/
theorem leaf_chunk89_second_half : ∀ x : ℕ, 895000000 ≤ x → x ≤ 899999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  have he' : 2 ∣ x := ⟨k, hk⟩
  rcases Nat.lt_or_ge x 895500000 with h | h
  · exact win_b0 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 896000000 with h | h
  · exact win_b1 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 896500000 with h | h
  · exact win_b2 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 897000000 with h | h
  · exact win_b3 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 897500000 with h | h
  · exact win_b4 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 898000000 with h | h
  · exact win_b5 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 898500000 with h | h
  · exact win_b6 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 899000000 with h | h
  · exact win_b7 x (by omega) (by omega) he'
  rcases Nat.lt_or_ge x 899500000 with h | h
  · exact win_b8 x (by omega) (by omega) he'
  · exact win_b9 x (by omega) hx1 he'

/-- The lower endpoint satisfies the second-half hypotheses. -/
example : 895000000 ≤ 895000000 ∧ 895000000 ≤ 899999998 ∧ 2 ∣ 895000000 := by
  norm_num

/-- Assembly of the split.  A midpoint case split selects the corresponding
half-domain leaf.  No sorry appears in this assembly. -/
theorem cover_chunk89_F6828 : ∀ x : ℕ, 890000000 ≤ x → x ≤ 899999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h : x < 895000000
  · exact leaf_chunk89_first_half x hx0 h he
  · exact leaf_chunk89_second_half x (by omega) hx1 he

#print axioms cover_chunk89_F6828

end LeanLab.DtRS1998.Table2Band200
