/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_small_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a Eq33RouteD.SplitB
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 11 display 42 Case 1. On one dyadic divisor
block, group the prime and Möbius factors by their product. Apply the type I
estimate to the resulting divisor-bounded sequence. -/
theorem cofactor_small_divisor628 (Y H α z Z M U E : ℝ) (j : ℕ)
    (hY : 0 < Y) (hU : Z * (2 * (2 : ℝ) ^ j) ≤ U)
    (hTypeI : ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ)) →
      (∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U) →
      cofactorEnergy Y H α (Y / 4) (Y - H) (fun n => ∑ r ∈ n.divisors, b r) ≤ E) :
    cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤ E := by
  let b (r : ℕ) : ℂ :=
    ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
      M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < z) ∧
        (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
      then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0
  have hb : ∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ) :=
    fun r => (leaf_case1_conv_bound z Z M j r).1
  have hbs : ∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U := fun r hr =>
    let hs := (leaf_case1_conv_bound z Z M j r).2 hr
    ⟨hs.1, hs.2.trans_le hU⟩
  refine Eq.trans_le ?_ (hTypeI b hb hbs)
  unfold cofactorEnergy quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
  have hn0 : 0 < n := by
    have : 0 < (n : ℝ) := (half_pos (Real.sqrt_pos.2 hY)).trans_le hnm
    exact_mod_cast this
  rw [cofactorMoebiusWeight, cofactorPrimes, leaf_case1_convolution z Z M j n hn0]

end LeanLab.KumchevLiu2007.BlockSplit628
