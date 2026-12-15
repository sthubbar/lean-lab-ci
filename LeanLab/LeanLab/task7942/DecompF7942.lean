/-
Decomposition of `leaf_chunk74_1` from `DecompF6813.lean` into four
consecutive half-million coverage leaves for FREE-nv-5 task7942.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6813

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first half-million interval of the target range uses one shifted bitmap window to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk74_1_w0 : ∀ x : ℕ, 742000000 ≤ x → x ≤ 742499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 742000000) (x1 := 742499998) (lo := 742000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The second half-million interval of the target range uses one shifted bitmap window to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk74_1_w1 : ∀ x : ℕ, 742500000 ≤ x → x ≤ 742999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 742500000) (x1 := 742999998) (lo := 742500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The third half-million interval of the target range uses one shifted bitmap window to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk74_1_w2 : ∀ x : ℕ, 743000000 ≤ x → x ≤ 743499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 743000000) (x1 := 743499998) (lo := 743000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The fourth half-million interval of the target range uses one shifted bitmap window to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk74_1_w3 : ∀ x : ℕ, 743500000 ≤ x → x ≤ 743999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 743500000) (x1 := 743999998) (lo := 743500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of `leaf_chunk74_1`: the four half-million leaves cover the whole interval by four consecutive range comparisons. -/
theorem leaf_chunk74_1_F7942 : ∀ x : ℕ, 742000000 ≤ x → x ≤ 743999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h0 : x ≤ 742499998
  · exact leaf_chunk74_1_w0 x hx0 h0 he
  · by_cases h1 : x ≤ 742999998
    · exact leaf_chunk74_1_w1 x (by omega) h1 he
    · by_cases h2 : x ≤ 743499998
      · exact leaf_chunk74_1_w2 x (by omega) h2 he
      · exact leaf_chunk74_1_w3 x (by omega) hx1 he

#print axioms leaf_chunk74_1_F7942

end LeanLab.DtRS1998.Table2Band200
