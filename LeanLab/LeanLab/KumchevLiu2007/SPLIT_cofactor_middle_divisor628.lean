/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_middle_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a Eq33RouteD.SplitB
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 11 display 42 Case 2. Keep the Möbius factor
in the dyadic variable. The other coefficient counts prime divisors in the
chosen prime block and is bounded by the divisor count. -/
theorem cofactor_middle_divisor628 (Y H α z Z M E : ℝ) (j : ℕ)
    (hY : 0 < Y)
    (hTypeII : ∀ a b : ℕ → ℂ, (∀ d : ℕ, ‖a d‖ ≤ (d.divisors.card : ℝ)) →
      (∀ d : ℕ, a d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
      cofactorEnergy Y H α (Y / 4) (Y - H) (fun n => ∑ d ∈ n.divisors, a d * b (n / d)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤ E := by
  let a (d : ℕ) : ℂ :=
    if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z) ∧
      (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
    then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  let b (k : ℕ) : ℂ :=
    ((k.divisors.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
      M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ)
  have ⟨ha, has, hb⟩ := leaf_case2_coeff_bound z Z M j
  refine Eq.trans_le ?_ (hTypeII a b ha has hb)
  unfold cofactorEnergy quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : 0 < n := by
    have : 0 < (n : ℝ) := (half_pos (Real.sqrt_pos.2 hY)).trans_le hnm
    exact_mod_cast this
  rw [cofactorMoebiusWeight, cofactorPrimes, leaf_case2_convolution z Z M j n hn0]

end LeanLab.KumchevLiu2007.BlockSplit628
