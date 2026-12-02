import LeanLab.HelfgottMajor.Residue123
import LeanLab.HelfgottMajor.SPLIT_residue_log_derivative_bound

/-!
The combined Cauchy budget for the residue.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real SplitGaussian123

/-- LEAF. Class EASY. P0014 pages 36 and 37, displays 4.19 and 4.23.
An initial sum upper bound and a positive real L value at one give the
residue constant when four times the square root of three times the
square root of the initial sum bound is at most seventeen times that
real part. -/
theorem residue_bound_of_combined_value_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (M : ℝ)
    (hM : (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤ M)
    (hOne : 0 < (DirichletCharacter.LFunction χ 1).re)
    (hbudget : 4 * √3 * √M ≤ 17 * (DirichletCharacter.LFunction χ 1).re) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ hq) := by
  let L := DirichletCharacter.LFunction χ
  have hχ' := Residue123.ne_one_of_isPrimitive χ hχ hq
  let B := 2 * √3 * √M
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_conductor χ hχ hq
  have hB : ∀ z ∈ Metric.closedBall (9 / 8 : ℂ) (5 / 8), ‖L z‖ ≤ B := by
    intro z hz
    exact (Residue123.strip_bound_4_19 χ hχ hq z hz).trans (by
      dsimp only [B]
      gcongr)
  have hcenter : dist (1 : ℂ) (9 / 8) = 1 / 8 := by
    rw [Complex.dist_eq, show (1 : ℂ) - 9 / 8 = ((-1 / 8 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
    norm_num
  have hder : ‖deriv L 1‖ ≤ 2 * B := by
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (1 : ℂ))
      (R := 1 / 2) (C := B) (by norm_num)
      (DirichletCharacter.differentiable_LFunction hχ').diffContOnCl (by
        intro z hz
        apply hB
        rw [Metric.mem_closedBall]
        have hd := dist_triangle z (1 : ℂ) (9 / 8)
        rw [Metric.mem_sphere.mp hz, hcenter] at hd
        linarith only [hd])
    exact h.trans_eq (by ring)
  have hnorm := Complex.re_le_norm (L 1)
  have hLpos : 0 < ‖L 1‖ := hOne.trans_le hnorm
  have hratio : 2 * B ≤ 17 * ‖L 1‖ := by
    calc
      _ = 4 * √3 * √M := by dsimp only [B]; ring
      _ ≤ 17 * (L 1).re := hbudget
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by norm_num)
  have hdiv : ‖deriv L 1 / L 1‖ ≤ 17 := by
    rw [norm_div, div_le_iff₀ hLpos]
    exact hder.trans hratio
  have hlog : 1 ≤ log (q : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (exp_one_lt_three.le.trans hq3)
  have hγ := log_two_pi_div_add_gamma_abs_le q hq3
  change ‖((log (2 * π / (q : ℝ)) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv L 1 / L 1‖ ≤ 3 * log q + 15.289
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith only [hdiv, hγ, hlog, page37_constant_budget]

end LeanLab.HelfgottMajor
