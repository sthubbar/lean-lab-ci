import LeanLab.LanguascoPintzZaccagnini2007.JutilaCovarianceAverage869
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMixedPair864

/-!
Jutila 1977 pages 52 and 53, displays 3.3 and 3.7.
The two cutoff exponentials give a difference of smoothed covariances.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex MeasureTheory
open scoped ComplexConjugate

/-- The coefficient of one exponential in the covariance in display 3.7.
The division at index zero gives zero. -/
noncomputable def jutPairCoefficient869 (ε D α : ℝ)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) / (n : ℂ)

/-- The covariance with one exponential at log cutoff y. -/
noncomputable def jutSmoothCovariance869 (ε D α : ℝ)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (y : ℝ) : ℂ :=
  ∑' n : ℕ, jutPairCoefficient869 ε D α j k n *
    ((Real.exp (-((n : ℝ) / Real.exp y)) : ℝ) : ℂ)

/-- The two pseudocharacter coefficient bounds give a constant bound at
each index of the covariance. The real parts of the shifted zeros are
nonnegative. -/
theorem jutila_pair_coefficient_bound869 {ε D α : ℝ} (hD : 0 ≤ D)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hj : α ≤ j.2.2.re) (hk : α ≤ k.2.2.re) (n : ℕ) :
    ‖jutPairCoefficient869 ε D α j k n‖ ≤ (jutR1129 ε D + 1) ^ 2 := by
  have hR : 0 ≤ jutR1129 ε D := Real.rpow_nonneg hD _
  by_cases hn : n = 0
  · simpa [hn, jutPairCoefficient869] using (sq_nonneg (jutR1129 ε D + 1))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hv (w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hw : α ≤ w.2.2.re) :
      ‖jutV1129 ε D α w n‖ ≤ jutR1129 ε D + 1 := by
    unfold jutV1129
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hp : (n : ℝ) ^ (-(w.2.2 - (α : ℂ))).re ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn₁
      simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
      linarith
    calc
      _ ≤ ((jutR1129 ε D + 1) * 1) * 1 :=
        mul_le_mul (mul_le_mul (jutC_abs_le1129 _ hR _ _) (w.2.1.norm_le_one _)
          (norm_nonneg _) (by positivity)) hp (by positivity) (by positivity)
      _ = _ := by ring
  rw [jutPairCoefficient869, norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast, pow_two]
  calc
    _ ≤ ‖jutV1129 ε D α j n‖ * ‖jutV1129 ε D α k n‖ :=
      div_le_self (by positivity) hn₁
    _ ≤ _ := mul_le_mul (hv j hj) (hv k hk) (norm_nonneg _) (by positivity)

/-- Both cutoff averages of the covariance exist. -/
theorem jutila_smooth_covariance_integrable869 {ε D α a b : ℝ} (hD : 0 ≤ D) (hab : a ≤ b)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hj : α ≤ j.2.2.re) (hk : α ≤ k.2.2.re) :
    IntervalIntegrable (jutSmoothCovariance869 ε D α j k) volume a b :=
  (jutila_smooth_integral_tsum869 hab (sq_nonneg _) _
    (jutila_pair_coefficient_bound869 hD j k hj hk)).1

/-- Subtracting two logarithmic cutoff values gives the covariance with
the original two-exponential coefficient b of display 3.3. -/
theorem jutila_smooth_covariance_difference869 {ε D α x y : ℝ} (hD : 0 ≤ D)
    (j k : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hj : α ≤ j.2.2.re) (hk : α ≤ k.2.2.re) :
    jutSmoothCovariance869 ε D α j k y - jutSmoothCovariance869 ε D α j k x =
      ∑' n : ℕ, (jutB1129 (Real.exp x) (Real.exp y) n : ℂ) *
        (jutV1129 ε D α j n * conj (jutV1129 ε D α k n)) := by
  let c := jutPairCoefficient869 ε D α j k
  have hsum (t : ℝ) : Summable (fun n : ℕ => c n *
      ((Real.exp (-((n : ℝ) / Real.exp t)) : ℝ) : ℂ)) := by
    let d := Real.exp (-(1 / Real.exp t))
    have hd : 0 < d := Real.exp_pos _
    have hd₁ : d < 1 := Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (one_div_pos.mpr (Real.exp_pos _)))
    refine ((summable_geometric_of_lt_one hd.le hd₁).mul_left
      ((jutR1129 ε D + 1) ^ 2)).of_norm_bounded fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpow : d ^ n = Real.exp (-((n : ℝ) / Real.exp t)) := by
      rw [show d = Real.exp (-(1 / Real.exp t)) from rfl, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (jutila_pair_coefficient_bound869 hD j k hj hk n)
      (Real.exp_pos _).le
  change _ - _ = _
  rw [jutSmoothCovariance869, jutSmoothCovariance869, ← (hsum y).tsum_sub (hsum x)]
  apply tsum_congr
  intro n
  simp only [c, jutPairCoefficient869, jutB1129, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast]
  ring

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_pair_coefficient_bound869
#print axioms LeanLab.LPZ2007.jutila_smooth_covariance_integrable869
#print axioms LeanLab.LPZ2007.jutila_smooth_covariance_difference869
