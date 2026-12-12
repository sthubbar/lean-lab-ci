/-
SPLIT of cover_chunk63 in Table2Band200Leaves for FREE-nv-12 task6797.
AI wrote this Lean code. Binary Goldbach is open.
The target cover_chunk63 asks that every even x with 630000000 <= x <=
639999998 has some d in the banded list offsets with x + d prime.

This file splits the chunk into four consecutive sub-chunks of width
2500000 (five kernel windows of width 500000 each):

  sub-chunk A   630000000 <= x <= 632499998
  sub-chunk B   632500000 <= x <= 634999998
  sub-chunk C   635000000 <= x <= 637499998
  sub-chunk D   637500000 <= x <= 639999998

Each leaf is the same covering statement restricted to one sub-chunk, hence
strictly easier than the whole chunk. The assembly cover_chunk63_F6797
dispatches on which sub-chunk x lies in.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, kernel checked window 1260: the even offsets 630000000 through 630499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1260 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 630499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 630000000) (x1 := 630499998) (lo := 630000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1261: the even offsets 630500000 through 630999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1261 : ∀ x : ℕ, 630500000 ≤ x → x ≤ 630999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 630500000) (x1 := 630999998) (lo := 630500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1262: the even offsets 631000000 through 631499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1262 : ∀ x : ℕ, 631000000 ≤ x → x ≤ 631499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 631000000) (x1 := 631499998) (lo := 631000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1263: the even offsets 631500000 through 631999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1263 : ∀ x : ℕ, 631500000 ≤ x → x ≤ 631999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 631500000) (x1 := 631999998) (lo := 631500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1264: the even offsets 632000000 through 632499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1264 : ∀ x : ℕ, 632000000 ≤ x → x ≤ 632499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 632000000) (x1 := 632499998) (lo := 632000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1265: the even offsets 632500000 through 632999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1265 : ∀ x : ℕ, 632500000 ≤ x → x ≤ 632999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 632500000) (x1 := 632999998) (lo := 632500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1266: the even offsets 633000000 through 633499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1266 : ∀ x : ℕ, 633000000 ≤ x → x ≤ 633499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 633000000) (x1 := 633499998) (lo := 633000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1267: the even offsets 633500000 through 633999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1267 : ∀ x : ℕ, 633500000 ≤ x → x ≤ 633999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 633500000) (x1 := 633999998) (lo := 633500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1268: the even offsets 634000000 through 634499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1268 : ∀ x : ℕ, 634000000 ≤ x → x ≤ 634499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 634000000) (x1 := 634499998) (lo := 634000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1269: the even offsets 634500000 through 634999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1269 : ∀ x : ℕ, 634500000 ≤ x → x ≤ 634999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 634500000) (x1 := 634999998) (lo := 634500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1270: the even offsets 635000000 through 635499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1270 : ∀ x : ℕ, 635000000 ≤ x → x ≤ 635499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 635000000) (x1 := 635499998) (lo := 635000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1271: the even offsets 635500000 through 635999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1271 : ∀ x : ℕ, 635500000 ≤ x → x ≤ 635999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 635500000) (x1 := 635999998) (lo := 635500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1272: the even offsets 636000000 through 636499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1272 : ∀ x : ℕ, 636000000 ≤ x → x ≤ 636499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 636000000) (x1 := 636499998) (lo := 636000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1273: the even offsets 636500000 through 636999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1273 : ∀ x : ℕ, 636500000 ≤ x → x ≤ 636999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 636500000) (x1 := 636999998) (lo := 636500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1274: the even offsets 637000000 through 637499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1274 : ∀ x : ℕ, 637000000 ≤ x → x ≤ 637499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 637000000) (x1 := 637499998) (lo := 637000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1275: the even offsets 637500000 through 637999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1275 : ∀ x : ℕ, 637500000 ≤ x → x ≤ 637999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 637500000) (x1 := 637999998) (lo := 637500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1276: the even offsets 638000000 through 638499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1276 : ∀ x : ℕ, 638000000 ≤ x → x ≤ 638499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 638000000) (x1 := 638499998) (lo := 638000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1277: the even offsets 638500000 through 638999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1277 : ∀ x : ℕ, 638500000 ≤ x → x ≤ 638999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 638500000) (x1 := 638999998) (lo := 638500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1278: the even offsets 639000000 through 639499998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1278 : ∀ x : ℕ, 639000000 ≤ x → x ≤ 639499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 639000000) (x1 := 639499998) (lo := 639000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, kernel checked window 1279: the even offsets 639500000 through 639999998.
This is one kernel check, a sub-window of a leaf below; it proves primality of the
small complements in the banded list `offsets` only. -/
private theorem win63_1279 : ∀ x : ℕ, 639500000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 639500000) (x1 := 639999998) (lo := 639500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-chunk A of the split: every even x with 630000000 <= x <=
632499998 has some d in offsets with x + d prime. This is the first quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_a : ∀ x : ℕ, 630000000 ≤ x → x ≤ 632499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 630500000 with h | h
  · exact win63_1260 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 631000000 with h2 | h2
    · exact win63_1261 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 631500000 with h3 | h3
      · exact win63_1262 x (by omega) (by omega) he
      · rcases Nat.lt_or_ge x 632000000 with h4 | h4
        · exact win63_1263 x (by omega) (by omega) he
        · exact win63_1264 x (by omega) hhi he

/-- LEAF. Sub-chunk B of the split: every even x with 632500000 <= x <=
634999998 has some d in offsets with x + d prime. This is the second quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_b : ∀ x : ℕ, 632500000 ≤ x → x ≤ 634999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 633000000 with h | h
  · exact win63_1265 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 633500000 with h2 | h2
    · exact win63_1266 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 634000000 with h3 | h3
      · exact win63_1267 x (by omega) (by omega) he
      · rcases Nat.lt_or_ge x 634500000 with h4 | h4
        · exact win63_1268 x (by omega) (by omega) he
        · exact win63_1269 x (by omega) hhi he

/-- LEAF. Sub-chunk C of the split: every even x with 635000000 <= x <=
637499998 has some d in offsets with x + d prime. This is the third quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_c : ∀ x : ℕ, 635000000 ≤ x → x ≤ 637499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 635500000 with h | h
  · exact win63_1270 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 636000000 with h2 | h2
    · exact win63_1271 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 636500000 with h3 | h3
      · exact win63_1272 x (by omega) (by omega) he
      · rcases Nat.lt_or_ge x 637000000 with h4 | h4
        · exact win63_1273 x (by omega) (by omega) he
        · exact win63_1274 x (by omega) hhi he

/-- LEAF. Sub-chunk D of the split: every even x with 637500000 <= x <=
639999998 has some d in offsets with x + d prime. This is the last quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_d : ∀ x : ℕ, 637500000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 638000000 with h | h
  · exact win63_1275 x hlo (by omega) he
  · rcases Nat.lt_or_ge x 638500000 with h2 | h2
    · exact win63_1276 x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 639000000 with h3 | h3
      · exact win63_1277 x (by omega) (by omega) he
      · rcases Nat.lt_or_ge x 639500000 with h4 | h4
        · exact win63_1278 x (by omega) (by omega) he
        · exact win63_1279 x (by omega) hhi he

/-- The whole chunk 63, proved from the four sub-chunk leaves by dispatching
on which quarter of the range x lies in. -/
theorem cover_chunk63_F6797 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 632500000 with h | h
  · exact leaf_chunk63_a x hlo (by omega) he
  · rcases Nat.lt_or_ge x 635000000 with h2 | h2
    · exact leaf_chunk63_b x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 637500000 with h3 | h3
      · exact leaf_chunk63_c x (by omega) (by omega) he
      · exact leaf_chunk63_d x (by omega) hhi he

#print axioms cover_chunk63_F6797

end LeanLab.DtRS1998.Table2Band200
