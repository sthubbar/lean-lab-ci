import LeanLab.HelfgottMajor.BookT143

/-!
The scalar step in Ismail Lemma 3.2 on page 4.
https://doi.org/10.5281/zenodo.23301655
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757

/-- At the shift ten to the ninth, the rounded coefficient absorbs the additive constant
0.6633 of the Hoo and Teo estimate on the line of real part one. -/
theorem ismail_shift_absorbs_constant (u : ℝ) :
    u / 2 + 0.6633 ≤ 0.532008 * max (Real.log (10 ^ 9)) u := by
  have hconstant : (0.6633 : ℝ) ≤ 0.032008 * Real.log (10 ^ 9) := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [BookT143.log10_gt]
  have hu := le_max_right (Real.log (10 ^ 9)) u
  have hshift := le_max_left (Real.log (10 ^ 9)) u
  calc
    _ ≤ max (Real.log (10 ^ 9)) u / 2 + 0.032008 * Real.log (10 ^ 9) :=
      add_le_add (div_le_div_of_nonneg_right hu (by norm_num)) hconstant
    _ ≤ max (Real.log (10 ^ 9)) u / 2 + 0.032008 * max (Real.log (10 ^ 9)) u :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hshift (by norm_num))
    _ = _ := by ring

end LeanLab.HelfgottMajor.BookZeroWindow757
