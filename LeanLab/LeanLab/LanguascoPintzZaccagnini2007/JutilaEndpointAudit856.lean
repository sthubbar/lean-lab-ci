import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Huxley and Jutila 1977 page 298 display 1.3. Comparison at the endpoint.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Real

/-- At modulus one, the extra height factor in display 1.3 cannot be
absorbed at the endpoint by any absolute multiplicative constant. -/
theorem jutila_endpoint_height_comparison_fails856 (ε C : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ C * T ^ ((2 + ε) / 5) <
      (T ^ (2 : ℕ)) ^ (2 / 5 + ε / 10) := by
  let x := |C| + 2
  have hx : 2 ≤ x := by dsimp [x]; linarith [abs_nonneg C]
  have hx0 : 0 < x := by linarith
  let T := x ^ (5 : ℕ)
  have hT : 2 ≤ T := by
    calc
      _ ≤ x := hx
      _ ≤ T := by
        dsimp [T]
        exact le_self_pow₀ (by linarith) (by norm_num)
  have hT0 : 0 < T := by linarith
  have hpow : T ^ (2 / 5 : ℝ) = x ^ (2 : ℕ) := by
    dsimp [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  refine ⟨T, hT, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
  norm_num only [Nat.cast_ofNat]
  rw [
    show (2 : ℝ) * (2 / 5 + ε / 10) = 2 / 5 + (2 + ε) / 5 by ring,
    Real.rpow_add hT0, hpow]
  have hC : C < x ^ (2 : ℕ) := by
    nlinarith [le_abs_self C, sq_nonneg (x - 1), hx]
  exact mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hT0 _)

end LeanLab.LPZ2007
