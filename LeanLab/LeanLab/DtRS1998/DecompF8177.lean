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

/-- Kernel checked window for the first half million of the target range. -/
theorem chunk83_window0 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 830499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 830000000) (x1 := 830499998) (lo := 830000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF The first quarter of the target range checks prime small complements for every even integer from 830000000 through 832499998. -/
theorem leaf_cover_chunk83_first_quarter : ∀ x : ℕ, 830000000 ≤ x → x ≤ 832499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF The second quarter of the target range checks prime small complements for every even integer from 832500000 through 834999998. -/
theorem leaf_cover_chunk83_second_quarter : ∀ x : ℕ, 832500000 ≤ x → x ≤ 834999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF The third quarter of the target range checks prime small complements for every even integer from 835000000 through 837499998. -/
theorem leaf_cover_chunk83_third_quarter : ∀ x : ℕ, 835000000 ≤ x → x ≤ 837499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 835000000) (x1 := 837499998) (lo := 835000189) (W := 2899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF The fourth quarter of the target range checks prime small complements for every even integer from 837500000 through 839999998. -/
theorem leaf_cover_chunk83_fourth_quarter : ∀ x : ℕ, 837500000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  sorry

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
