import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129

/-!
Jutila 1977 page 50, display 2.11.
The series converges by the exponential weight and the existing coefficient bound.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The exponential weight makes the Mellin series absolutely summable. -/
theorem jutF_summable851 (ε D : ℝ) (hD : 1 < D) (hε : 0 < ε)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 0 ≤ z.2.2.re) :
    Summable (fun n : ℕ => ‖jutF1129 ε D z n‖) := by
  have hX : 0 < jutX1129 ε D :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hD) _
  have hmajorant := (Real.summable_pow_mul_exp_neg_nat_mul 1 (inv_pos.mpr hX)).mul_left
    (jutR1129 ε D + 1)
  refine hmajorant.of_norm_bounded_eventually_nat ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have harg : -(jutX1129 ε D)⁻¹ * (n : ℝ) = -((n : ℝ) / jutX1129 ε D) := by
    rw [div_eq_mul_inv]
    ring
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), pow_one, harg] using
    jutF_norm_le1129 ε D hD hε z hre n hn

end LeanLab.LPZ2007
