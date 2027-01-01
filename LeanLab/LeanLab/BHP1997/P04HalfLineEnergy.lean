/-
Montgomery and Vaughan 1974 page 75 Corollary 3, and P0069 page 52 display 5.22.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795HilbertMVT

namespace LeanLab.BHP1997.DecompC165d
open Complex MeasureTheory

/-- The half-line polynomial with coefficients of norm at most M has square integral
at most a constant times the support count times M squared, up to the smallest index.
This is the mean value bound used at the contour height of display 5.22. -/
theorem p04_half_line_energy_le (J : Finset ℕ) (a : ℕ → ℂ) {T M : ℝ}
    (hJ : ∀ m ∈ J, 0 < m ∧ T ≤ (m : ℝ))
    (ha : ∀ m ∈ J, ‖a m‖ ≤ M) :
    (∫ t in (-T)..T, ‖∑ m ∈ J, a m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (2 + 6 * Real.pi) * (J.card : ℝ) * M ^ 2 := by
  let b (m : ℕ) := a m / (m : ℂ) ^ (1 / 2 : ℂ)
  have he (t : ℝ) :
      (∑ m ∈ J, a m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        ∑ m ∈ J, b m * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hJ m hm).1.ne'
    dsimp only [b]
    rw [cpow_add _ _ hm0, cpow_neg, div_mul_eq_div_div]
    rfl
  have hmean := (le_abs_self _).trans
    (Task795.dirichlet_mean_value_error J b T (fun m hm => (hJ m hm).1))
  have hterm (m : ℕ) (hm : m ∈ J) :
      (2 * T + 6 * Real.pi * m) * ‖b m‖ ^ 2 ≤ (2 + 6 * Real.pi) * M ^ 2 := by
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (hJ m hm).1
    have hhalf : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt (m : ℝ) := by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hm0, Real.sqrt_eq_rpow]
      norm_num
    have hcoef : ‖b m‖ ^ 2 ≤ M ^ 2 / (m : ℝ) := by
      dsimp only [b]
      rw [norm_div, hhalf, div_pow, Real.sq_sqrt hm0.le]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha m hm) 2) hm0.le
    have hscale : 2 * T + 6 * Real.pi * (m : ℝ) ≤ (2 + 6 * Real.pi) * m := by
      linarith [(hJ m hm).2]
    calc
      _ ≤ ((2 + 6 * Real.pi) * m) * (M ^ 2 / (m : ℝ)) :=
        mul_le_mul hscale hcoef (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsplit : (∑ m ∈ J, (2 * T + 6 * Real.pi * m) * ‖b m‖ ^ 2) =
      2 * T * (∑ m ∈ J, ‖b m‖ ^ 2) + 6 * Real.pi * ∑ m ∈ J, m * ‖b m‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [hsplit] at hsum
  simp_rw [he]
  linarith

end LeanLab.BHP1997.DecompC165d
