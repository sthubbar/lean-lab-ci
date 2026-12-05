import LeanLab.BS2022GRH.PublishedInputs232
import LeanLab.BS2022GRH.Decomp543a

namespace LeanLab.BS2022GRH.DecompF6299
open Real Finset Classical

noncomputable section

/-- LEAF. The threshold gives a natural number greater than one. -/
theorem threshold_gt_one (n : ℕ) (hn : exp (exp 10) ≤ (n : ℝ)) :
    1 < (n : ℝ) := by
  exact (one_lt_exp_iff.mpr (exp_pos 10)).trans_le hn

/-- LEAF. The outer prime set is the primes below the upper endpoint filtered by the lower endpoint. -/
theorem qset_interval_identity (n : ℕ) (hn : 1 < (n : ℝ)) :
    U7153.Qset n =
      (Nat.primesBelow ⌈U7153.yy n⌉).filter
        (fun p : ℕ => U7153.zz n ≤ (p : ℝ)) := by
  exact Decomp543a.Qset_eq_strict_interval n hn

/-- LEAF. The prime reciprocal sum has common lower and upper logarithmic envelopes. -/
theorem mertens_common_bounds :
    ∃ B : ℝ,
      (∀ x : ℝ, 1 < x →
        log (log x) + B - 1 / (2 * log x ^ 2) <
          ∑ p ∈ Nat.primesLE ⌈x⌉, (1 : ℝ) / p) ∧
      (∀ x : ℝ, 286 ≤ x →
        (∑ p ∈ Nat.primesLE ⌈x⌉, (1 : ℝ) / p) <
          log (log x) + B + 1 / (2 * log x ^ 2)) := by
  sorry

/-- The unweighted reciprocal prime sum on the outer interval has the required logarithmic bound. -/
theorem reciprocal_prime_interval_F6299 (n : ℕ) (hn : exp (exp 10) ≤ (n : ℝ))
    (hev : Even n) :
    (∑ q ∈ U7153.Qset n, (1 : ℝ) / q) ≤ log (8 / 3) + 64 / log n ^ 2 := by
  obtain ⟨B, hB⟩ := mertens_common_bounds
  have hn1 := threshold_gt_one n hn
  have hQ := qset_interval_identity n hn1
  have h := Decomp543a.reciprocal_prime_interval_of_mertens n hn B hB.1 hB.2
  rw [hQ] at h ⊢
  exact h

end
end LeanLab.BS2022GRH.DecompF6299

#print axioms LeanLab.BS2022GRH.DecompF6299.threshold_gt_one
#print axioms LeanLab.BS2022GRH.DecompF6299.qset_interval_identity
#print axioms LeanLab.BS2022GRH.DecompF6299.mertens_common_bounds
#print axioms LeanLab.BS2022GRH.DecompF6299.reciprocal_prime_interval_F6299
