import LeanLab.HelfgottMajor.ThetaStirling746
import LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high

/-!
The Gamma and pole terms in Bellotti and Wong arXiv 2412.15470v2 pages 9 and 22.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookBWCorrections756
open Complex BookZeroS1127b

/-- The Gamma error used on Bellotti and Wong page 9, at height at least fourteen. -/
theorem bw_gamma_error {T : ℝ} (hT : 14 ≤ T) :
    |2 / Real.pi * rsTheta T - T / Real.pi * Real.log (T / (2 * Real.pi * Real.exp 1)) + 1 / 4| ≤
      1 / (25 * T) := by
  have hT0 : 0 < T := by linarith
  let M := T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8
  have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) =
      Real.log (T / (2 * Real.pi)) - 1 := by
    rw [← div_div, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have he : 2 / Real.pi * rsTheta T - T / Real.pi * Real.log (T / (2 * Real.pi * Real.exp 1)) + 1 / 4 =
      2 / Real.pi * (rsTheta T - M) := by
    rw [hlog]
    dsimp only [M]
    field_simp
    ring
  have hT2 : (1 : ℝ) ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hCube : 0.002 / T ^ 3 ≤ 0.002 / T :=
    div_le_div_of_nonneg_left (by norm_num) hT0 (by nlinarith [mul_le_mul_of_nonneg_left hT2 hT0.le])
  have hRem : |rsTheta T - M - 1 / (48 * T)| ≤ 0.002 / T ^ 3 := theta_stirling_wired hT
  have hBound : |rsTheta T - M| ≤ 1 / (40 * T) := by
    calc
      _ = |rsTheta T - M - 1 / (48 * T) + 1 / (48 * T)| := by congr 1; ring
      _ ≤ |rsTheta T - M - 1 / (48 * T)| + |1 / (48 * T)| := abs_add_le _ _
      _ ≤ 0.002 / T + 1 / (48 * T) := by
        rw [abs_of_nonneg (show 0 ≤ (1 : ℝ) / (48 * T) by positivity)]
        exact add_le_add (hRem.trans hCube) le_rfl
      _ ≤ _ := by
        rw [show (1 : ℝ) / (48 * T) = (1 / 48) / T by ring,
          show (1 : ℝ) / (40 * T) = (1 / 40) / T by ring, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hT0.le
  have hPi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
  calc
    _ ≤ 1 * (1 / (40 * T)) := mul_le_mul hPi hBound (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The imaginary pole integral is a difference of arctangents.
This is the horizontal pole term in Bellotti and Wong page 22. -/
theorem pole_im_eq_arctan {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    (∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im =
      Real.arctan ((a - 1) / T) - Real.arctan ((b - 1) / T) := by
  let pole (x : ℝ) : ℂ := 1 / ((x : ℂ) + (T : ℂ) * I - 1)
  have hcont : Continuous pole := SPLIT_S1_bw_S_high.pole_continuous hT
  have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => -Real.arctan ((t - 1) / T)) (pole x).im x := by
    have h := (((hasDerivAt_id x).sub_const 1).div_const T).arctan.neg
    convert h using 1 <;> try rfl
    dsimp only [pole, id_eq]
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    field_simp [hT.ne']
    ring
  change (∫ x in a..b, pole x).im = _
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a b)]
  simp only [Complex.imCLM_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((Complex.continuous_im.comp hcont).intervalIntegrable a b)]
  ring

end LeanLab.HelfgottMajor.BookBWCorrections756
