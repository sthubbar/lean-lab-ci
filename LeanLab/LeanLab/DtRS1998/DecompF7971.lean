/-
SPLIT of window1569 from DecompF6817.lean, FREE-nv-3 task7971.
The half-million window 784500000 through 784999998 is split into five
consecutive hundred-thousand leaves; the assembly is a chain of four
range comparisons. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompF7971

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of window 1569, even offsets 784500000 through 784599998, each has a prime small complement in the banded list. One step of the range split, strictly smaller than the whole window. -/
theorem leaf_window1569_f0 : ∀ x : ℕ, 784500000 ≤ x → x ≤ 784599998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784500000) (x1 := 784599998)
    (lo := 784500189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The second fifth of window 1569, even offsets 784600000 through 784699998, each has a prime small complement in the banded list. One step of the range split, strictly smaller than the whole window. -/
theorem leaf_window1569_f1 : ∀ x : ℕ, 784600000 ≤ x → x ≤ 784699998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784600000) (x1 := 784699998)
    (lo := 784600189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The third fifth of window 1569, even offsets 784700000 through 784799998, each has a prime small complement in the banded list. One step of the range split, strictly smaller than the whole window. -/
theorem leaf_window1569_f2 : ∀ x : ℕ, 784700000 ≤ x → x ≤ 784799998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784700000) (x1 := 784799998)
    (lo := 784700189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The fourth fifth of window 1569, even offsets 784800000 through 784899998, each has a prime small complement in the banded list. One step of the range split, strictly smaller than the whole window. -/
theorem leaf_window1569_f3 : ∀ x : ℕ, 784800000 ≤ x → x ≤ 784899998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784800000) (x1 := 784899998)
    (lo := 784800189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The fifth fifth of window 1569, even offsets 784900000 through 784999998, each has a prime small complement in the banded list. One step of the range split, strictly smaller than the whole window. -/
theorem leaf_window1569_f4 : ∀ x : ℕ, 784900000 ≤ x → x ≤ 784999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 784900000) (x1 := 784999998)
    (lo := 784900189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of window 1569: the five hundred-thousandth-range leaves cover the whole window by four consecutive range comparisons. -/
theorem window1569_F7971 : ∀ x : ℕ, 784500000 ≤ x → x ≤ 784999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 784599998
  · exact leaf_window1569_f0 x hx0 h1 he
  · by_cases h2 : x ≤ 784699998
    · exact leaf_window1569_f1 x (by omega) h2 he
    · by_cases h3 : x ≤ 784799998
      · exact leaf_window1569_f2 x (by omega) h3 he
      · by_cases h4 : x ≤ 784899998
        · exact leaf_window1569_f3 x (by omega) h4 he
        · exact leaf_window1569_f4 x (by omega) hx1 he

#print axioms window1569_F7971

end LeanLab.DtRS1998.DecompF7971
