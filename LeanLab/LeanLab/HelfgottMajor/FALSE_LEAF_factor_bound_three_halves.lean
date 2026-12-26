import LeanLab.HelfgottMajor.SPLIT_LEAF_remainder_bound_q7

/-!
The leaf `LEAF_factor_bound_three_halves` in
`LeanLab/HelfgottMajor/SPLIT_LEAF_remainder_bound_q7.lean` states that
`‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 3 / 2` on the half-box
`1 / 2 ≤ Re s < 1`, `0 < Im s ≤ 1`. It fails at `s = 9 / 10 + i`, where the
factor is about 1.5203, computed directly from the squared moduli.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

/-- The half-box factor at `s = 9 / 10 + i` strictly exceeds `3 / 2`. -/
private theorem factor_witness_gt_three_halves_h4n8v :
    (1.5 : ℝ) < ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ)‖ * ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ) + 1‖ /
      ((⟨(9 : ℝ) / 10, 1⟩ : ℂ).re + 1) := by
  let s : ℂ := ⟨9 / 10, 1⟩
  change (1.5 : ℝ) < ‖s‖ * ‖s + 1‖ / (s.re + 1)
  apply lt_of_not_ge
  intro hle
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

/-- FALSE. The negation of `LEAF_factor_bound_three_halves` at the witness
`s = 9 / 10 + i`. -/
theorem not_LEAF_factor_bound_three_halves :
    ¬ (type_of% @LEAF_factor_bound_three_halves) := by
  intro h
  let s : ℂ := ⟨9 / 10, 1⟩
  have hle := h s (by norm_num [s]) (by norm_num [s])
    (by norm_num [s]) (by norm_num [s])
  exact (not_le_of_gt factor_witness_gt_three_halves_h4n8v) hle

end LeanLab.HelfgottMajor.DecompF8919
