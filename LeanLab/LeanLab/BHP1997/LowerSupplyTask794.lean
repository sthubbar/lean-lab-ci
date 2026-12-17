/-
P0069 pages 26 and 32 to 33. Elementary proof twins for the lower supply.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312aCut1210
import LeanLab.BHP1997.Decomp528f
import LeanLab.BHP1997.Route512Moment

namespace LeanLab.BHP1997.Decomp312aCut1210
open Classical Filter DecompC165b Decomp312c Decomp312a
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Regions1209

/-- P0069 pages 32 and 33. The sifted minorant is below the prime indicator
on I for all sufficiently large x. -/
theorem minorant_le_prime_on_I_task794 : type_of% @leaf_minorant_le_prime_on_I := by
  intro d ε _ hε10
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Decomp528a.short_width_eventually (show ε < 9 / 20 by linarith))
  refine ⟨max X 4, fun x hx k hk => ?_⟩
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hw := hX x ((le_max_left _ _).trans hx)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
  have hk0 : k ≠ 0 := by omega
  have hklo : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) := (Nat.floor_lt' hk0).mp hlo
  have hkhi : (k : ℝ) ≤ x := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by linarith))
  have hk2 : 2 ≤ k := by
    have h : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast h
  unfold section4SiftedFamily siftedWeight
  split_ifs
  · rw [mul_one, lowerC0, ite_eq_right hk0]
    exact lowerMinorant_le_primeWeight d.D4 lowerCut4 d.D6 d.z6 hk2 hkhi
  · rw [mul_zero]
    unfold Decomp132.primeWeight
    split_ifs <;> norm_num

/-- P0069 pages 26 and 32, display 4.25. The divisor envelope
holds with constant three and exponent eight for both coefficients. -/
theorem lower_divisor_bounds_task794 : type_of% @leaf_lower_divisor_bounds :=
  leaf_lower_divisor_bounds

/-- P0069 pages 26 and 27, displays 4.11 to 4.13. The precise outer sift
used by the lab cut has the required weighted truncation estimate on I. -/
theorem lower_truncation_411_412_task794 : type_of% @leaf_truncation_411_412 :=
  leaf_truncation_411_412

end LeanLab.BHP1997.Decomp312aCut1210
