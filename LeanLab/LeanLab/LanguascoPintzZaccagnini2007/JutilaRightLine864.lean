import LeanLab.HardyLittlewood1923.ExponentialMellin

namespace LeanLab.LPZ2007

open Complex MeasureTheory

noncomputable section

/-- Jutila 1977 pages 52 and 53. Exponential smoothing of a single character
Dirichlet series is its inverse Mellin transform on the right line of real part one.
The interchange uses absolute convergence on that line.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_right_line_mellin864 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) {y : ℝ} (hy : 0 < y) :
    mellinInv 1 (fun w => χ.LFunction (s + w) * Gamma w) y =
      ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n *
        (Real.exp (-((n : ℝ) * y)) : ℂ) := by
  let f (n : ℕ) : ℂ := χ n
  let z (u : ℝ) : ℂ := 1 + (u : ℂ) * I
  let A (n : ℕ) (u : ℝ) : ℂ :=
    LSeries.term f (s + z u) n * ((y : ℂ) ^ (-z u) * Gamma (z u))
  have hΓ : Integrable (fun u : ℝ => Gamma (z u)) := by
    have h := LeanLab.HardyLittlewood1923.Task52.gamma_kernel_integrable
      (σ := 1) (by norm_num) (by norm_num) (z := 1) (by norm_num)
    simpa only [z, ofReal_one, one_cpow, mul_one] using h
  have hzre (u : ℝ) : (z u).re = 1 := by simp [z]
  have hzcont : Continuous z := by dsimp [z]; fun_prop
  have hΓcont : Continuous (fun u => Gamma (z u)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact (hasDerivAt_Gamma_of_re_pos (by rw [hzre]; norm_num)).continuousAt.comp hzcont.continuousAt
  have hs₁ : 1 < (s + 1).re := by simpa using hs
  have hsum : Summable (fun n => ‖LSeries.term f (s + 1) n‖) := by
    exact ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs₁).norm
  have hnorm (n : ℕ) (u : ℝ) :
      ‖A n u‖ = (‖LSeries.term f (s + 1) n‖ * y⁻¹) * ‖Gamma (z u)‖ := by
    have hterm : ‖LSeries.term f (s + z u) n‖ = ‖LSeries.term f (s + 1) n‖ := by
      simp only [LSeries.norm_term_eq, add_re, hzre, one_re]
    dsimp only [A]
    rw [norm_mul, norm_mul, hterm, norm_cpow_eq_rpow_re_of_pos hy, neg_re, hzre,
      Real.rpow_neg_one, mul_assoc]
  have hA (n : ℕ) : Integrable (A n) := by
    have hpow : Continuous (fun u => (y : ℂ) ^ (-z u)) :=
      hzcont.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    have hcont : Continuous (A n) := by
      by_cases hn : n = 0
      · subst n
        simpa [A] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
      · simp only [A, LSeries.term_of_ne_zero hn]
        apply Continuous.mul _ (hpow.mul hΓcont)
        have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        exact continuous_const.div
          ((continuous_const.add hzcont).const_cpow (Or.inl hn'))
          (fun _ => cpow_ne_zero_iff.mpr (Or.inl hn'))
    exact (hΓ.norm.const_mul _).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => (hnorm n u).le)
  have hsumA : Summable (fun n => ∫ u : ℝ, ‖A n u‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact (hsum.mul_right _).mul_right _
  have hpoint (u : ℝ) :
      (∑' n, A n u) = (y : ℂ) ^ (-z u) * (χ.LFunction (s + z u) * Gamma (z u)) := by
    have hsu : 1 < (s + z u).re := by simp only [add_re, hzre]; linarith
    dsimp only [A]
    rw [tsum_mul_right]
    change LSeries f (s + z u) * _ = _
    rw [DirichletCharacter.LFunction_eq_LSeries χ hsu]
    ring
  have hterm (n : ℕ) (u : ℝ) :
      A n u = LSeries.term f s n * (((n : ℝ) * y : ℝ) : ℂ) ^ (-z u) * Gamma (z u) := by
    by_cases hn : n = 0
    · simp [hn, A]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    dsimp only [A]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ hn',
      ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le, ofReal_natCast, cpow_neg (n : ℂ)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have htermInv (n : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ u : ℝ, A n u) =
        LSeries.term f s n * (Real.exp (-((n : ℝ) * y)) : ℂ) := by
    by_cases hn : n = 0
    · simp [hn, A]
    have hx : 0 < (n : ℝ) * y := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hy
    have he (u : ℝ) : A n u = LSeries.term f s n *
        ((((n : ℝ) * y : ℝ) : ℂ) ^ (-z u) * Gamma (z u)) := by rw [hterm, mul_assoc]
    simp only [he, integral_const_mul, ← mul_smul_comm]
    congr 1
    exact LeanLab.HardyLittlewood1923.Task52.gamma_mellin_inverse (σ := 1) (by norm_num) (by norm_num) hx
  calc
    _ = (1 / (2 * Real.pi) : ℝ) • ∫ u : ℝ, ∑' n, A n u := by
      simp only [mellinInv, hpoint, smul_eq_mul, z, ofReal_one]
    _ = ∑' n, (1 / (2 * Real.pi) : ℝ) • (∫ u : ℝ, A n u) := by
      rw [← integral_tsum_of_summable_integral_norm hA hsumA, tsum_const_smul'']
    _ = _ := tsum_congr htermInv

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_right_line_mellin864
