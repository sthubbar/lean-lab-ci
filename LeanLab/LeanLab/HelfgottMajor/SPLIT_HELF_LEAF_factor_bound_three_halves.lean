import LeanLab.HelfgottMajor.SPLIT_LEAF_remainder_bound_q7

/-!
# Negation of `LEAF_factor_bound_three_halves`

The leaf bounds `‖s‖ * ‖s + 1‖ / (s.re + 1)` by `3 / 2` on the half box
`1 / 2 ≤ Re s < 1`, `0 < Im s ≤ 1`. At `s = 9 / 10 + i` the squared product is
`181 / 100 * 461 / 100 = 83441 / 10000`, while `(3 / 2 * 19 / 10) ^ 2 = 81225 / 10000`,
so the bound fails. The same witness refutes the twin `LEAF_norm_factor_bound`
in `DecompF8919.lean`, see `norm_factor_bound_false` there.
AI wrote this Lean code. Binary Goldbach is open.
-/

open Complex

namespace LeanLab.HelfgottMajor.DecompF8919

theorem not_LEAF_factor_bound_three_halves :
    ¬ (type_of% @LEAF_factor_bound_three_halves) := by
  intro h
  let s : ℂ := ⟨9 / 10, 1⟩
  have hle := h s (by norm_num [s]) (by norm_num [s]) (by norm_num [s]) (by norm_num [s])
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

end LeanLab.HelfgottMajor.DecompF8919

#print axioms LeanLab.HelfgottMajor.DecompF8919.not_LEAF_factor_bound_three_halves
