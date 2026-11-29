/-
The binary singular series at an odd argument. Pintz and Althöfer page 8, display 4.16.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Decomp522a

namespace LeanLab.ExceptionalSet.OddSeries741

open LeanLab.Routes.R5060 BG2026.Decomp522a

/-- The Euler factor at two vanishes at an odd argument. -/
theorem odd_singular_series_zero (n : ℕ) (hn : Odd n) : (∑' q : ℕ, bS n q) = 0 := by
  have hn1 : 1 ≤ n := by obtain ⟨j, hj⟩ := hn; omega
  rw [← singular_euler_product n hn1]
  apply HasProd.tprod_eq
  apply hasProd_zero_of_exists_eq_zero
  refine ⟨⟨2, Nat.prime_two⟩, ?_⟩
  have hnd : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
  change 1 + bS n 2 = 0
  rw [one_add_bS_prime Nat.prime_two, if_neg hnd]
  norm_num

#print axioms odd_singular_series_zero

end LeanLab.ExceptionalSet.OddSeries741
