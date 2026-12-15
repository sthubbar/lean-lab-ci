/-
Pintz 2018 page 14, Lemma 4.15 and display 4.16.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace LeanLab.LPZ2007

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- Removing prime powers from any integer window costs at most the
untwisted prime-power mass up to its upper endpoint. -/
theorem eq25_prime_power_window839 {q X : ℕ} (χ : DirichletCharacter ℂ q)
    (hX : 1 ≤ X) (S : Finset ℕ) (hS : S ⊆ Icc 1 X) :
    ‖(∑ m ∈ S, (Λ m : ℂ) * χ (m : ZMod q)) -
      ∑ m ∈ S, if m.Prime then (Λ m : ℂ) * χ (m : ZMod q) else 0‖ ≤
      2 * √(X : ℝ) * Real.log X := by
  classical
  let v (m : ℕ) : ℝ := if m.Prime then 0 else Λ m
  have hv (m : ℕ) : 0 ≤ v m := by unfold v; split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  have hterm (m : ℕ) :
      (Λ m : ℂ) * χ (m : ZMod q) - (if m.Prime then (Λ m : ℂ) * χ (m : ZMod q) else 0) =
        (v m : ℂ) * χ (m : ZMod q) := by
    by_cases hm : m.Prime <;> simp [v, hm]
  have hmass : (∑ m ∈ Icc 1 X, v m) = Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    exact sum_congr rfl fun m _ => by by_cases hm : m.Prime <;> simp [v, hm]
  rw [← sum_sub_distrib]
  simp_rw [hterm]
  calc
    _ ≤ ∑ m ∈ S, ‖(v m : ℂ) * χ (m : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ S, v m := by
      apply sum_le_sum
      intro m _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv m)]
      exact mul_le_of_le_one_right (hv m) (χ.norm_le_one _)
    _ ≤ ∑ m ∈ Icc 1 X, v m := sum_le_sum_of_subset_of_nonneg hS fun m _ _ => hv m
    _ ≤ _ := by
      rw [hmass]
      exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hX)

end LeanLab.LPZ2007
