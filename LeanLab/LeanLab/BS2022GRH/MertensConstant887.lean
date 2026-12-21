/- AI wrote this Lean code. Upper enclosure of the common constant of journal
   Lemma 6, p. 1219 display 3. Goldbach is open. -/
import LeanLab.BS2022GRH.SharpFinite887
import LeanLab.AlmostPrimes.MertensConstantUpper

namespace LeanLab.BS2022GRH.MertensConstant887

open Finset Real

/-- The existing enclosure in AlmostPrimes bounds the same Mertens constant. -/
theorem mertens_constant_le : DecompC169c.mertensConstant ≤ 0.26150 := by
  have heq : DecompC169c.mertensConstant = LeanLab.AlmostPrimes.MertensRS320.B := by
    rw [DecompC169c.mertensConstant,
      LeanLab.AlmostPrimes.MertensConstantUpper.B_eq_prime_correction]
    congr 1
    exact PortedMertens.Mertens.tsum_primes_eq_tsum_ite
      (fun p : ℕ => log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))
  rw [heq]
  exact LeanLab.AlmostPrimes.MertensConstantUpper.mertensConstant_le

/-- The first lower bound of journal Lemma 6 on the checked subrange. -/
theorem reciprocal_lower_checked_range (u : ℝ) (hu : 400 ≤ u) (hI : u ≤ 31000) :
    log (log u) + PortedMertens.Mertens.M ≤
      ∑ p ∈ Nat.primesBelow ⌈u⌉₊, (1 : ℝ) / p := by
  rw [DecompC169c.ported_constant_eq]
  have h := SharpFinite887.finite_reciprocal_compensation_real u hu hI
  have hc : 0 ≤ (0.76 : ℝ) / (u - 1) := by
    exact div_nonneg (by norm_num) (by linarith)
  linarith [mertens_constant_le]

end LeanLab.BS2022GRH.MertensConstant887

#print axioms LeanLab.BS2022GRH.MertensConstant887.mertens_constant_le
#print axioms LeanLab.BS2022GRH.MertensConstant887.reciprocal_lower_checked_range
