/- Job B1 unit 8: proof of leaf_long_order_domination561. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_leaf_long_coefficient561

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

/-- The statement of `leaf_long_order_domination561` is false as written: at
`ε = -11/20` the block length is identically one, so the Farey order is zero, while at
`D = 0` the modulus cutoff is `⌊1⌋₊ = 1` for every `x`. -/
theorem leaf_long_order_domination561_b1_false :
    ¬ ∀ (ε D : ℝ), 0 ≤ D →
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ⌊Real.log x ^ (2 * D)⌋₊ ≤ order512 ε x := by
  intro h
  obtain ⟨X, hX⟩ := h (-(11 / 20)) 0 le_rfl
  have hx := hX X le_rfl
  have hlen : length512 (-(11 / 20)) X = 1 := by
    unfold length512
    have : (11 / 20 + -(11 / 20) : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hord : order512 (-(11 / 20)) X = 0 := by
    unfold order512
    rw [hlen, Real.one_rpow, Real.one_rpow]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  rw [hord, mul_zero, Real.rpow_zero, Nat.floor_one] at hx
  exact absurd hx (by norm_num)

end LeanLab.BHP1997.Decomp561n
