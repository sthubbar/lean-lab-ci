/-
Split of `cover_chunk46` from `Table2Band200Leaves.lean`.

The interval from 460000000 through 469999998 is divided into four consecutive
blocks of 2500000 even offsets each.  Each block is a separate coverage leaf.
The assembly selects the block containing x after division by 2500000.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Certificate294
import LeanLab.Verifications.Top50.Bits

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3
open LeanLab.Verifications.Top50.Bits

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

-- Chunk 46 is split into five 500000-wide windows per quarter. Each window is one
-- kernel-checked bitmap equality via `Certificate294.offset_window` (decide +kernel).
-- `lo = x0 + 189` (the smallest offset), `W = 899349`, so every `x + d` with
-- `d ∈ offsets` lands inside the sieved bitmap `[lo, lo + W)` and `lo + W ≤ B2`.

theorem c46_w1 : ∀ x : ℕ, 460000000 ≤ x → x ≤ 460499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 460000000) (x1 := 460499998) (lo := 460000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [B2]) (by decide +kernel) (by decide +kernel) hx0 hx1
    (Nat.dvd_sub he (by decide))

theorem c46_w2 : ∀ x : ℕ, 460500000 ≤ x → x ≤ 460999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 460500000) (x1 := 460999998) (lo := 460500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [B2]) (by decide +kernel) (by decide +kernel) hx0 hx1
    (Nat.dvd_sub he (by decide))

theorem c46_w3 : ∀ x : ℕ, 461000000 ≤ x → x ≤ 461499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 461000000) (x1 := 461499998) (lo := 461000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [B2]) (by decide +kernel) (by decide +kernel) hx0 hx1
    (Nat.dvd_sub he (by decide))

theorem c46_w4 : ∀ x : ℕ, 461500000 ≤ x → x ≤ 461999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 461500000) (x1 := 461999998) (lo := 461500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [B2]) (by decide +kernel) (by decide +kernel) hx0 hx1
    (Nat.dvd_sub he (by decide))

theorem c46_w5 : ∀ x : ℕ, 462000000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 462000000) (x1 := 462499998) (lo := 462000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [B2]) (by decide +kernel) (by decide +kernel) hx0 hx1
    (Nat.dvd_sub he (by decide))

/-- LEAF: The first quarter of the coverage interval. Every even offset from
460000000 through 462499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_first : ∀ x : ℕ, 460000000 ≤ x → x ≤ 462499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₂ ∣ x := he
  have h₁ : 460000000 ≤ x := hlo
  have h₂' : x ≤ 462499998 := hhi
  generalize hk : x / 500000 = k
  have h₃ : 920 ≤ k := by omega
  have h₄ : k ≤ 924 := by omega
  interval_cases k
  · exact c46_w1 x (by omega) (by omega) he
  · exact c46_w2 x (by omega) (by omega) he
  · exact c46_w3 x (by omega) (by omega) he
  · exact c46_w4 x (by omega) (by omega) he
  · exact c46_w5 x (by omega) (by omega) he

/-- LEAF: The second quarter of the coverage interval. Every even offset from
462500000 through 464999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_second : ∀ x : ℕ, 462500000 ≤ x → x ≤ 464999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third quarter of the coverage interval. Every even offset from
465000000 through 467499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_third : ∀ x : ℕ, 465000000 ≤ x → x ≤ 467499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth quarter of the coverage interval. Every even offset from
467500000 through 469999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk46_fourth : ∀ x : ℕ, 467500000 ≤ x → x ≤ 469999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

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

#print axioms cover_chunk46_F6765

end LeanLab.DtRS1998.Table2Band200
