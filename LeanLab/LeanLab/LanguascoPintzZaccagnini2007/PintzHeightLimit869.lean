import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pintz 2018 pages 32, 36 and 37, displays 10.3, 10.25 and 10.27.
The direct pair count introduces a factor that the uniform remainder cannot absorb.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- A factor exp of 6H from counting all pairs cannot be absorbed by the
sum of the two decaying terms with one constant before H and T.
The cutoffs can be chosen so the two terms without that factor are equal. -/
theorem pintz_height_pair_envelope_not_uniform869 (H₀ T₀ B c : ℝ) (hc : 0 < c) :
    ∃ H T : ℝ, H₀ ≤ H ∧ T₀ ≤ T ∧ 1 ≤ H ∧ 1 ≤ T ∧
      B * (Real.exp (-c * H) + 1 / Real.sqrt T) < Real.exp (6 * H) / Real.sqrt T := by
  let H := max (max H₀ 1) (max (T₀ / (2 * c)) (|B| + 1))
  let T := Real.exp (2 * c * H)
  have hH₀ : H₀ ≤ H := (le_max_left H₀ 1).trans (le_max_left _ _)
  have hH : 1 ≤ H := (le_max_right H₀ 1).trans (le_max_left _ _)
  have hTH : T₀ / (2 * c) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hBH : |B| + 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have h2cH : T₀ ≤ 2 * c * H := by
    have h := (div_le_iff₀ (show 0 < 2 * c by positivity)).mp hTH
    simpa only [mul_comm H] using h
  have h2cH0 : 0 ≤ 2 * c * H := by positivity
  have hT₀ : T₀ ≤ T := by
    dsimp [T]
    linarith [Real.add_one_le_exp (2 * c * H)]
  have hT : 1 ≤ T := by
    dsimp [T]
    exact Real.one_le_exp_iff.2 h2cH0
  have hroot : Real.sqrt T = Real.exp (c * H) := by
    dsimp [T]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  refine ⟨H, T, hH₀, hT₀, hH, hT, ?_⟩
  rw [hroot, show -c * H = -(c * H) by ring, Real.exp_neg, one_div,
    ← two_mul, ← mul_assoc, div_eq_mul_inv]
  apply mul_lt_mul_of_pos_right _ (inv_pos.mpr (Real.exp_pos _))
  linarith [le_abs_self B, Real.add_one_le_exp (6 * H)]

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_height_pair_envelope_not_uniform869
