/-
SPLIT of leaf_chunk74_3 from DecompF6813.lean into four consecutive
half-million coverage leaves for FREE-nv-1 task7948. The target covers the
even offsets 746000000 through 747999998. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6813

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: Step 1 of the split of leaf_chunk74_3. The first half-million window of the target range: every even offset from 746000000 through 746499998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_3_F7948_0 : ∀ x : ℕ, 746000000 ≤ x → x ≤ 746499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746000000) (x1 := 746499998) (lo := 746000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 2 of the split of leaf_chunk74_3. The second half-million window of the target range: every even offset from 746500000 through 746999998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_3_F7948_1 : ∀ x : ℕ, 746500000 ≤ x → x ≤ 746999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746500000) (x1 := 746999998) (lo := 746500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 3 of the split of leaf_chunk74_3. The third half-million window of the target range: every even offset from 747000000 through 747499998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_3_F7948_2 : ∀ x : ℕ, 747000000 ≤ x → x ≤ 747499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 747000000) (x1 := 747499998) (lo := 747000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: Step 4 of the split of leaf_chunk74_3. The fourth half-million window of the target range: every even offset from 747500000 through 747999998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_3_F7948_3 : ∀ x : ℕ, 747500000 ≤ x → x ≤ 747999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 747500000) (x1 := 747999998) (lo := 747500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the split of leaf_chunk74_3: the four half-million leaves cover the whole target range by four consecutive range comparisons. -/
theorem leaf_chunk74_3_F7948 : ∀ x : ℕ, 746000000 ≤ x → x ≤ 747999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 746499998
  · exact leaf_chunk74_3_F7948_0 x hx0 h1 he
  · by_cases h2 : x ≤ 746999998
    · exact leaf_chunk74_3_F7948_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 747499998
      · exact leaf_chunk74_3_F7948_2 x (by omega) h3 he
      · exact leaf_chunk74_3_F7948_3 x (by omega) hx1 he

end LeanLab.DtRS1998.Table2Band200
