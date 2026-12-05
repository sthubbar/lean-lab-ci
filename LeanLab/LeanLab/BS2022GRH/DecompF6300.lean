/- AI wrote this Lean code for FREE-nv-6 task6300.
Binary Goldbach is open. -/
import LeanLab.BS2022GRH.PublishedInputs232

namespace LeanLab.BS2022GRH.DecompF6300

open Real Finset ChenThresholdGRH

/-- LEAF. Relates the logarithm of the quotient at the upper endpoint to the logarithm of n. -/
theorem weighted_log_ratio_identity (n : ℕ) (α : ℝ)
    (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) :
    Real.log ((n : ℝ) ^ (1 / 2 - α) / U7153.yy n) =
      (1 / 6 - α) * Real.log n := by
  sorry

/-- LEAF. Rewrites the endpoint error in the form used by the final estimate. -/
theorem weighted_error_identity (n : ℕ) (α : ℝ)
    (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) :
    64 / (Real.log n) ^ 2 *
        (1 / Real.log ((n : ℝ) ^ (1 / 2 - α) / U7153.yy n)) =
      512 / (kA α * Real.log n ^ 3) := by
  sorry

/-- LEAF. Evaluates the real integral and bounds it by the displayed main term. -/
theorem weighted_integral_le_main (n : ℕ) (α : ℝ)
    (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) :
    (∫ t in U7153.zz n .. U7153.yy n,
      1 / (t * Real.log t * Real.log ((n : ℝ) ^ (1 / 2 - α) / t))) ≤
      (Real.log 6 + Real.log ((3 - 8 * α) / (3 - 18 * α))) /
        ((1 / 2 - α) * Real.log n) := by
  sorry

/-- LEAF. Compares the prime sum with its continuous integral and adds the endpoint error. -/
theorem weighted_sum_integral_bound (n : ℕ) (α : ℝ)
    (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) :
    (∑ q ∈ U7153.Qset n,
      (1 : ℝ) / ((q : ℝ) * Real.log ((n : ℝ) ^ (1 / 2 - α) / q))) ≤
      (∫ t in U7153.zz n .. U7153.yy n,
        1 / (t * Real.log t * Real.log ((n : ℝ) ^ (1 / 2 - α) / t))) +
        64 / (Real.log n) ^ 2 *
          (1 / Real.log ((n : ℝ) ^ (1 / 2 - α) / U7153.yy n)) := by
  sorry

/-- The weighted reciprocal prime estimate with the continuous part and endpoint error separated. -/
theorem weighted_reciprocal_primes_F6300 (n : ℕ) (α : ℝ) (hn : exp (exp 10) ≤ (n : ℝ)) (hα : 0 < α) (hα1 : α < 1 / 24) : (∑ q ∈ U7153.Qset n, (1 : ℝ) / ((q : ℝ) * log ((n : ℝ) ^ (1 / 2 - α) / q))) ≤ (log 6 + log ((3 - 8 * α) / (3 - 18 * α))) / ((1 / 2 - α) * log n) + 512 / (kA α * log n ^ 3) := by
  have hsum := weighted_sum_integral_bound n α hn hα hα1
  have hmain := weighted_integral_le_main n α hn hα hα1
  have herr := weighted_error_identity n α hn hα hα1
  rw [herr] at hsum
  exact hsum.trans (add_le_add hmain (le_refl _))

end LeanLab.BS2022GRH.DecompF6300

#print axioms LeanLab.BS2022GRH.DecompF6300.weighted_reciprocal_primes_F6300
