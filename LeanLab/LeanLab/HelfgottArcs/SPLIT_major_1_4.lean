/-
Split of HelfgottArcs.major_1_4.
The target major arc bound for the weight etaPlus is proved from five leaves:
the zero-location input from hG, the height threshold comparison, the analytic
major arc estimate at a truncation height T0, the numerical reduction after
substituting T0 = 10^8 / q, and the final numerical error budget. No new
definitions are introduced.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Statements

namespace LeanLab.HelfgottArcs
open LeanLab.GRHComputations
open scoped ArithmeticFunction

/-- LEAF: the GRH input hG gives the zero-location hypothesis up to height
10^8 / q for every primitive character of modulus q in the target range. -/
theorem leaf_zeros_of_input (hG : HelfgottInput) (q : ℕ) [NeZero q]
    (hq : (¬ Even q ∧ q ≤ 150000) ∨ (Even q ∧ q ≤ 300000))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 10 ^ 8 / (q : ℝ) → s.re = 1 / 2 := by
  sorry

/-- LEAF: the truncation height T0 satisfies the lower threshold
max (4 pi^2 |delta|) 100 <= T0 at T0 = 10^8 / q for every modulus q and
shift delta allowed in the target statement. -/
theorem leaf_threshold_le (q : ℕ) [NeZero q] (δ : ℝ)
    (hδ : |δ| ≤ 600000 * Nat.gcd q 2 / q) :
    max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 10 ^ 8 / (q : ℝ) := by
  sorry

/-- LEAF: the analytic major arc estimate for the weight etaPlus at a
truncation height T0 above max (4 pi^2 |delta|) 100, assuming no zeros of the
character L-function off the critical line up to height T0. -/
theorem leaf_analytic_major_bound (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T0 : ℝ)
    (hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ T0)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T0 → s.re = 1 / 2) :
    MajorShape etaPlus χ δ x
      (T0 * Real.log ((q : ℝ) * T0 / (2 * Real.pi)) *
          (3.5 * Real.exp (-0.1598 * T0) +
            0.64 * (if δ = 0 then (0 : ℝ) else
              Real.exp (-0.1065 * (T0 / (Real.pi * |δ|)) ^ 2))) +
        ((1.631 * Real.log T0 + 12.42) * Real.sqrt T0 + 34.51) / Real.sqrt x +
        (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x)) := by
  sorry

/-- LEAF: after substituting T0 = 10^8 / q into the analytic major arc bound,
the resulting error is at most the intermediate etaPlus expression. -/
theorem leaf_substituted_le (q : ℕ) [NeZero q] (x δ : ℝ)
    (hq : (¬ Even q ∧ q ≤ 150000) ∨ (Even q ∧ q ≤ 300000))
    (hx : 10 ^ 12 ≤ x) (hδ : |δ| ≤ 600000 * Nat.gcd q 2 / q) :
    (10 ^ 8 / (q : ℝ)) * Real.log ((q : ℝ) * (10 ^ 8 / (q : ℝ)) / (2 * Real.pi)) *
        (3.5 * Real.exp (-0.1598 * (10 ^ 8 / (q : ℝ))) +
          0.64 * (if δ = 0 then (0 : ℝ) else
            Real.exp (-0.1065 * ((10 ^ 8 / (q : ℝ)) / (Real.pi * |δ|)) ^ 2))) +
      ((1.631 * Real.log (10 ^ 8 / (q : ℝ)) + 12.42) * Real.sqrt (10 ^ 8 / (q : ℝ)) + 34.51) /
        Real.sqrt x +
      (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x) ≤
      6.18e-12 / Real.sqrt q + 1.14e-10 / q +
        (499076 / Real.sqrt q + 51.17 + 1.32e7 / (q * Real.sqrt x) + 9 / Real.sqrt x +
          9.1e7 / (q * x) + 139 / x) / Real.sqrt x := by
  sorry

/-- LEAF: the final numerical error budget showing the intermediate etaPlus
expression is at most 6.18e-12 / sqrt q + 1.14e-10 / q
+ (499100 / sqrt q + 52) / sqrt x. -/
theorem leaf_final_budget_le (q : ℕ) [NeZero q] (x : ℝ)
    (hq : (¬ Even q ∧ q ≤ 150000) ∨ (Even q ∧ q ≤ 300000))
    (hx : 10 ^ 12 ≤ x) :
    6.18e-12 / Real.sqrt q + 1.14e-10 / q +
      (499076 / Real.sqrt q + 51.17 + 1.32e7 / (q * Real.sqrt x) + 9 / Real.sqrt x +
        9.1e7 / (q * x) + 139 / x) / Real.sqrt x ≤
      6.18e-12 / Real.sqrt q + 1.14e-10 / q +
        1 / Real.sqrt x * (499100 / Real.sqrt q + 52) := by
  sorry

/-- The split theorem: the exact target statement assembled from the five
leaves with no remaining sorry. -/
theorem major_1_4_split (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 12 ≤ x) (q : ℕ) [NeZero q] (hq : (¬ Even q ∧ q ≤ 150000) ∨ (Even q ∧ q ≤ 300000)) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) (hδ : |δ| ≤ 600000 * Nat.gcd q 2 / q) : MajorShape etaPlus χ δ x (6.18e-12 / Real.sqrt q + 1.14e-10 / q + 1 / Real.sqrt x * (499100 / Real.sqrt q + 52)) := by
  have hx0 : (0 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hx1 : (1 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 10 ^ 8 / (q : ℝ) :=
    leaf_threshold_le q δ hδ
  have hzeros := leaf_zeros_of_input hG q hq χ hχ
  have hAna := leaf_analytic_major_bound x hx1 q χ hχ δ (10 ^ 8 / (q : ℝ)) hT0 hzeros
  have hSub := leaf_substituted_le q x δ hq hx hδ
  have hA : MajorShape etaPlus χ δ x
      (6.18e-12 / Real.sqrt q + 1.14e-10 / q +
        (499076 / Real.sqrt q + 51.17 + 1.32e7 / (q * Real.sqrt x) + 9 / Real.sqrt x +
          9.1e7 / (q * x) + 139 / x) / Real.sqrt x) := by
    unfold MajorShape at hAna ⊢
    refine hAna.trans ?_
    exact mul_le_mul_of_nonneg_right hSub hx0
  have hFinal := leaf_final_budget_le q x hq hx
  exact hA.trans (mul_le_mul_of_nonneg_right hFinal hx0)

end LeanLab.HelfgottArcs
