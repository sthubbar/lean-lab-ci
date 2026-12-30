import LeanLab.HelfgottMajor.SPLIT_LEAF_remainder_bound_q7

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

private theorem factor_witness_gt_three_halves_false_k7q2 :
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

theorem not_LEAF_factor_bound_three_halves_dup :
    ¬ (type_of% @LEAF_factor_bound_three_halves) := by
  intro h
  have hle := h (⟨(9 : ℝ) / 10, 1⟩ : ℂ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith [factor_witness_gt_three_halves_false_k7q2]

end LeanLab.HelfgottMajor.DecompF8919
