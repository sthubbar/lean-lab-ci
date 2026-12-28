import LeanLab.ChirreHagen2025.ZeroKernelHadamard

/-!
An audit of the negative pole sign in the inherited form of equation 2.5.
Chirre and Hagen page 4 prints a positive pole term.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.PoleSignAudit

open Complex LeanLab.PNTPort.ExplicitPsi1 ZeroBounds122

/-- The digamma value at the shifted argument for the witness has a certified lower bound. -/
private theorem digamma_witness_lower :
    Real.log 5 + 0.11 ≤ (digamma ((7 / 2 : ℂ) + 5 * I)).re := by
  let z : ℂ := (7 / 2 : ℂ) + 5 * I
  have hRe : z.re = 7 / 2 := by norm_num [z, Complex.div_re]
  have hIm : z.im = 5 := by norm_num [z, Complex.div_im]
  have hz : (1 / 4 : ℝ) ≤ z.re := by rw [hRe]; norm_num
  have hBin := (Decomp377d.binet_identity z hz).2
  have hLo := Decomp377d.binetRemainder_lower_of_im_ne_zero z hz (by rw [hIm]; norm_num)
  rw [hRe, hIm] at hLo
  norm_num at hLo
  have hSq : ‖z‖ ^ 2 = 149 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hRe, hIm]
    norm_num
  have hLog := Real.log_pow ‖z‖ 2
  rw [hSq, show (149 / 4 : ℝ) = 5 ^ 2 * (149 / 100) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hLog
  norm_num at hLog
  have hx := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 149 / 100)
  norm_num at hx
  have hInv : (1 / (2 * z)).re = 7 / 149 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im, hRe, hIm]
  rw [hInv] at hBin
  change _ ≤ (digamma z).re
  rw [Complex.digamma_def, logDeriv_apply]
  linarith only [hBin, hLo, hLog, hx]

/-- The quantitative comparison at s = 5 + 10i contradicts the inherited
negative pole sign, given RH and the real-part Hadamard identity at that point. -/
theorem inherited_2_5_fails_at_five_add_ten_I (hRH : RiemannHypothesis)
    (hS : let s : ℂ := 5 + 10 * I
      HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
        (1 / (s - (i.1 : ℂ))).re)
        ((logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
          (digamma (s / 2 + 1)).re / 2)) :
    let s : ℂ := 5 + 10 * I
    ¬ ((∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
        ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) ≤
      (deriv riemannZeta s / riemannZeta s).re +
      Real.log |s.im| / 2 - Real.log (2 * Real.pi) / 2 +
      (s.re + 2) ^ 2 / (4 * s.im ^ 2) - (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2)) := by
  let s : ℂ := 5 + 10 * I
  have hsRe : s.re = 5 := by norm_num [s]
  have hsIm : s.im = 10 := by norm_num [s]
  have htsum := ZeroKernelHadamard.critical_line_fractional_sum_eq hRH s hS
  have hpole : (1 / (s - 1)).re = 1 / 29 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hsRe, hsIm, Complex.one_re, Complex.one_im]
    norm_num
  have hArg : s / 2 + 1 = (7 / 2 : ℂ) + 5 * I := by
    dsimp [s]
    ring
  have hGamma := digamma_witness_lower
  rw [← hArg] at hGamma
  have hLogTen : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hLogPi := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero
  change ¬ (_ ≤ _)
  rw [htsum, hsRe, hsIm, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), hLogTen, hLogPi]
  rw [hpole, logDeriv_apply]
  norm_num
  linarith only [hGamma]

#print axioms digamma_witness_lower

end LeanLab.ChirreHagen2025.PoleSignAudit
