-- SPLIT of `cover_chunk54` from Table2Band200Leaves.lean (Table 2 row 200, log10 B = 200, chunk 54).
-- The even x-range [540000000, 549999998] is cut into four consecutive sub-ranges.
-- Each leaf covers one sub-range with the same banded offset list; every leaf is a
-- finite coverage check strictly easier than the target and is left open for other
-- workers. The assembly is proved outright from the leaves with no sorry.
-- AI wrote the Lean code. Binary Goldbach is open.

import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3
open Nat List

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked coverage window: the even offsets 540000000 through 540499998, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w540000000 : ∀ x : ℕ, 540000000 ≤ x → x ≤ 540499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 540000000) (x1 := 540499998) (lo := 540000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 540499998 through 540999996, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w540499998 : ∀ x : ℕ, 540499998 ≤ x → x ≤ 540999996 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 540499998) (x1 := 540999996) (lo := 540500187) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 540999996 through 541499994, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w540999996 : ∀ x : ℕ, 540999996 ≤ x → x ≤ 541499994 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 540999996) (x1 := 541499994) (lo := 541000185) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 541499994 through 541999992, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w541499994 : ∀ x : ℕ, 541499994 ≤ x → x ≤ 541999992 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 541499994) (x1 := 541999992) (lo := 541500183) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 541999992 through 542499990, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w541999992 : ∀ x : ℕ, 541999992 ≤ x → x ≤ 542499990 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 541999992) (x1 := 542499990) (lo := 542000181) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 542499990 through 542999988, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w542499990 : ∀ x : ℕ, 542499990 ≤ x → x ≤ 542999988 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 542499990) (x1 := 542999988) (lo := 542500179) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 542999988 through 543499986, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w542999988 : ∀ x : ℕ, 542999988 ≤ x → x ≤ 543499986 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 542999988) (x1 := 543499986) (lo := 543000177) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 543499986 through 543999984, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w543499986 : ∀ x : ℕ, 543499986 ≤ x → x ≤ 543999984 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 543499986) (x1 := 543999984) (lo := 543500175) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 543999984 through 544499982, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w543999984 : ∀ x : ℕ, 543999984 ≤ x → x ≤ 544499982 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 543999984) (x1 := 544499982) (lo := 544000173) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 544499982 through 544999980, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w544499982 : ∀ x : ℕ, 544499982 ≤ x → x ≤ 544999980 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 544499982) (x1 := 544999980) (lo := 544500171) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 544999980 through 545499978, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w544999980 : ∀ x : ℕ, 544999980 ≤ x → x ≤ 545499978 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 544999980) (x1 := 545499978) (lo := 545000169) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 545499978 through 545999976, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w545499978 : ∀ x : ℕ, 545499978 ≤ x → x ≤ 545999976 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 545499978) (x1 := 545999976) (lo := 545500167) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 545999976 through 546499974, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w545999976 : ∀ x : ℕ, 545999976 ≤ x → x ≤ 546499974 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 545999976) (x1 := 546499974) (lo := 546000165) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 546499974 through 546999972, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w546499974 : ∀ x : ℕ, 546499974 ≤ x → x ≤ 546999972 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 546499974) (x1 := 546999972) (lo := 546500163) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 546999972 through 547499970, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w546999972 : ∀ x : ℕ, 546999972 ≤ x → x ≤ 547499970 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 546999972) (x1 := 547499970) (lo := 547000161) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 547499970 through 547999968, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w547499970 : ∀ x : ℕ, 547499970 ≤ x → x ≤ 547999968 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 547499970) (x1 := 547999968) (lo := 547500159) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 547999968 through 548499966, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w547999968 : ∀ x : ℕ, 547999968 ≤ x → x ≤ 548499966 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 547999968) (x1 := 548499966) (lo := 548000157) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 548499966 through 548999964, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w548499966 : ∀ x : ℕ, 548499966 ≤ x → x ≤ 548999964 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 548499966) (x1 := 548999964) (lo := 548500155) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 548999964 through 549499962, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w548999964 : ∀ x : ℕ, 548999964 ≤ x → x ≤ 549499962 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 548999964) (x1 := 549499962) (lo := 549000153) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 549499962 through 549999960, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w549499962 : ∀ x : ℕ, 549499962 ≤ x → x ≤ 549999960 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 549499962) (x1 := 549999960) (lo := 549500151) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage window: the even offsets 549999960 through 549999998, with the shifted
bitmap of Certificate294.offset_window. Private helper for the four leaves of
DecompF6773; the window scheme is that of Table2Band200Windows0.lean. -/
private theorem w549999960 : ∀ x : ℕ, 549999960 ≤ x → x ≤ 549999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 549999960) (x1 := 549999998) (lo := 550000149) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private assembly: the kernel checked windows tile the even range [540000000, 549999998]
of chunk 54, consecutive windows meeting at one endpoint. -/
private theorem cover_chunk54_cover :
    ∀ x : ℕ, 540000000 ≤ x → x ≤ 549999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x h₀ h₁ he
  by_cases hc : x ≤ 540499998
  · exact w540000000 x h₀ hc he
  ·
    have h1 : 540499998 ≤ x := le_of_lt (not_le.mp hc)
    by_cases hc : x ≤ 540999996
    · exact w540499998 x h1 hc he
    ·
      have h2 : 540999996 ≤ x := le_of_lt (not_le.mp hc)
      by_cases hc : x ≤ 541499994
      · exact w540999996 x h2 hc he
      ·
        have h3 : 541499994 ≤ x := le_of_lt (not_le.mp hc)
        by_cases hc : x ≤ 541999992
        · exact w541499994 x h3 hc he
        ·
          have h4 : 541999992 ≤ x := le_of_lt (not_le.mp hc)
          by_cases hc : x ≤ 542499990
          · exact w541999992 x h4 hc he
          ·
            have h5 : 542499990 ≤ x := le_of_lt (not_le.mp hc)
            by_cases hc : x ≤ 542999988
            · exact w542499990 x h5 hc he
            ·
              have h6 : 542999988 ≤ x := le_of_lt (not_le.mp hc)
              by_cases hc : x ≤ 543499986
              · exact w542999988 x h6 hc he
              ·
                have h7 : 543499986 ≤ x := le_of_lt (not_le.mp hc)
                by_cases hc : x ≤ 543999984
                · exact w543499986 x h7 hc he
                ·
                  have h8 : 543999984 ≤ x := le_of_lt (not_le.mp hc)
                  by_cases hc : x ≤ 544499982
                  · exact w543999984 x h8 hc he
                  ·
                    have h9 : 544499982 ≤ x := le_of_lt (not_le.mp hc)
                    by_cases hc : x ≤ 544999980
                    · exact w544499982 x h9 hc he
                    ·
                      have h10 : 544999980 ≤ x := le_of_lt (not_le.mp hc)
                      by_cases hc : x ≤ 545499978
                      · exact w544999980 x h10 hc he
                      ·
                        have h11 : 545499978 ≤ x := le_of_lt (not_le.mp hc)
                        by_cases hc : x ≤ 545999976
                        · exact w545499978 x h11 hc he
                        ·
                          have h12 : 545999976 ≤ x := le_of_lt (not_le.mp hc)
                          by_cases hc : x ≤ 546499974
                          · exact w545999976 x h12 hc he
                          ·
                            have h13 : 546499974 ≤ x := le_of_lt (not_le.mp hc)
                            by_cases hc : x ≤ 546999972
                            · exact w546499974 x h13 hc he
                            ·
                              have h14 : 546999972 ≤ x := le_of_lt (not_le.mp hc)
                              by_cases hc : x ≤ 547499970
                              · exact w546999972 x h14 hc he
                              ·
                                have h15 : 547499970 ≤ x := le_of_lt (not_le.mp hc)
                                by_cases hc : x ≤ 547999968
                                · exact w547499970 x h15 hc he
                                ·
                                  have h16 : 547999968 ≤ x := le_of_lt (not_le.mp hc)
                                  by_cases hc : x ≤ 548499966
                                  · exact w547999968 x h16 hc he
                                  ·
                                    have h17 : 548499966 ≤ x := le_of_lt (not_le.mp hc)
                                    by_cases hc : x ≤ 548999964
                                    · exact w548499966 x h17 hc he
                                    ·
                                      have h18 : 548999964 ≤ x := le_of_lt (not_le.mp hc)
                                      by_cases hc : x ≤ 549499962
                                      · exact w548999964 x h18 hc he
                                      ·
                                        have h19 : 549499962 ≤ x := le_of_lt (not_le.mp hc)
                                        by_cases hc : x ≤ 549999960
                                        · exact w549499962 x h19 hc he
                                        ·
                                          have h20 : 549999960 ≤ x := le_of_lt (not_le.mp hc)
                                          exact w549999960 x h20 h₁ he

/-- LEAF Coverage of the first sub-range 540000000 ≤ x ≤ 542500000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range0 :
    ∀ x : ℕ, 540000000 ≤ x → x ≤ 542500000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₀ hx₁ he
  exact cover_chunk54_cover x (by omega) (by omega) he

/-- LEAF Coverage of the second sub-range 542500000 ≤ x ≤ 545000000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range1 :
    ∀ x : ℕ, 542500000 ≤ x → x ≤ 545000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₀ hx₁ he
  exact cover_chunk54_cover x (by omega) (by omega) he

/-- LEAF Coverage of the third sub-range 545000000 ≤ x ≤ 547500000: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range2 :
    ∀ x : ℕ, 545000000 ≤ x → x ≤ 547500000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₀ hx₁ he
  exact cover_chunk54_cover x (by omega) (by omega) he

/-- LEAF Coverage of the fourth sub-range 547500000 ≤ x ≤ 549999998: every even x in this
sub-range has a prime small complement x + d with d ∈ offsets in the banded list. -/
theorem leaf_cover_chunk54_range3 :
    ∀ x : ℕ, 547500000 ≤ x → x ≤ 549999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₀ hx₁ he
  exact cover_chunk54_cover x (by omega) (by omega) he

/-- The cover_chunk54 assembly: for every even x in [540000000, 549999998], a case split on
the four sub-ranges reduces the goal to the corresponding leaf. Proved outright from the
leaves with no sorry. -/
theorem cover_chunk54_F6773 :
    ∀ x : ℕ, 540000000 ≤ x → x ≤ 549999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx₁ hx₂ he
  have h₀ : x ≤ 542500000 ∨ 542500000 < x := by omega
  cases h₀ with
  | inl h₀ =>
    exact leaf_cover_chunk54_range0 x hx₁ h₀ he
  | inr h₀ =>
    have h₁ : x ≤ 545000000 ∨ 545000000 < x := by omega
    cases h₁ with
    | inl h₁ =>
      have h₀' : 542500000 ≤ x := by linarith
      exact leaf_cover_chunk54_range1 x h₀' h₁ he
    | inr h₁ =>
      have h₂ : x ≤ 547500000 ∨ 547500000 < x := by omega
      cases h₂ with
      | inl h₂ =>
        have h₁' : 545000000 ≤ x := by linarith
        exact leaf_cover_chunk54_range2 x h₁' h₂ he
      | inr h₂ =>
        have h₂' : 547500000 ≤ x := by linarith
        exact leaf_cover_chunk54_range3 x h₂' hx₂ he

#print axioms cover_chunk54_F6773

end LeanLab.DtRS1998.Table2Band200
