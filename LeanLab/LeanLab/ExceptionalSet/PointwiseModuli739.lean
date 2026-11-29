import Mathlib

/-!
For a fixed frequency, count the moduli that fail the gcd condition of
Brüdern and Perelli, page 363 after display 21. AI wrote this Lean code.
Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Supply465

open Finset

/-- Fix a nonzero natural frequency. Among the positive integers, at most
twenty four times its divisor count fail the strict gcd test. -/
theorem exists_modulus_small_gcd (m : ℕ) (hm : m ≠ 0) (s : Finset ℕ)
    (hs : ∀ r ∈ s, 0 < r) (hcard : 24 * m.divisors.card < s.card) :
    ∃ r ∈ s, 24 * Nat.gcd m r < r := by
  classical
  by_contra! h
  have hsub : s ⊆ image₂ (· * ·) (Icc 1 24) m.divisors := by
    intro r hr
    let d := Nat.gcd m r
    have hd : 0 < d := Nat.gcd_pos_of_pos_right m (hs r hr)
    have hdvd : d ∣ r := Nat.gcd_dvd_right m r
    have hmul : r / d * d = r := Nat.div_mul_cancel hdvd
    apply mem_image₂.mpr
    refine ⟨r / d, mem_Icc.mpr ⟨?_, ?_⟩, d, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m r, hm⟩, hmul⟩
    · exact Nat.div_pos (Nat.le_of_dvd (hs r hr) hdvd) hd
    · exact Nat.le_of_mul_le_mul_right (hmul.le.trans (h r hr)) hd
  have hc := (card_le_card hsub).trans (card_image₂_le _ _ _)
  exact (not_le.mpr hcard) (by simpa using hc)

end LeanLab.ExceptionalSet.Supply465
