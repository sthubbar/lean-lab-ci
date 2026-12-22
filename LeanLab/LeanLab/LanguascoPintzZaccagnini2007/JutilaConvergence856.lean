import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129

/-!
Jutila 1977 page 50 display 2.11, absolute convergence of the series.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The exponentially smoothed series converges absolutely whenever the real
part is nonnegative. The proof uses the pointwise bound and a geometric series. -/
theorem jut_mellin_absolutely_summable856 (ε D : ℝ) (hD : 1 < D) (hε : 0 < ε)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 0 ≤ z.2.2.re) :
    Summable (fun n : ℕ => ‖jutF1129 ε D z n‖) := by
  let X := jutX1129 ε D
  have hX : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  let q := Real.exp (-(1 / X))
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_lt_exp.mpr (neg_neg_of_pos (one_div_pos.mpr hX))).trans_eq Real.exp_zero
  have hpow (n : ℕ) : q ^ n = Real.exp (-(n / X)) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (jutR1129 ε D + 1)
  refine hs.of_norm_bounded_eventually_nat (Filter.eventually_atTop.mpr ⟨1, ?_⟩)
  intro n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), pow_one, hpow]
  exact jutF_norm_le1129 ε D hD hε z hre n hn

end LeanLab.LPZ2007
