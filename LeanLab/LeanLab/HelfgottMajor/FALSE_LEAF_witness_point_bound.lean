import LeanLab.HelfgottMajor.SPLIT_LEAF_norm_factor_bound

/-!
# Negation of `LEAF_witness_point_bound`

The leaf `LEAF_witness_point_bound` bounds
`‖s‖ * ‖s + 1‖ / (s.re + 1)` at `s = 9 / 10 + i` by `3 / 2`, but the
squared factor there is `83441 / 36100 > 9 / 4`, so the inequality fails.
-/

open Complex

namespace LeanLab.HelfgottMajor.DecompF8919

theorem not_LEAF_witness_point_bound :
    ¬ (type_of% @LEAF_witness_point_bound) := by
  intro hle
  let s : ℂ := ⟨9 / 10, 1⟩
  change ‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 1.5 at hle
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀
    (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

end LeanLab.HelfgottMajor.DecompF8919
