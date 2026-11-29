import Mathlib

/-!
Normalized complex Fourier coefficients of the sine function on the interval from zero to pi.
These are the coefficients behind the absolute sine expansion used in Pomerance page 4
Lemma 3, DOI 10.1515/integ.2011.039, an input to P0014 page 36 display 4.20.
The proof reuses Mathlib integration by parts for Fourier coefficients twice.
This coefficient calculation alone does not assert pointwise Fourier convergence.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.FourierCoefficients726
open Real MeasureTheory

/-- Pomerance page 4 Lemma 3, Fourier coefficient calculation. For every integer n,
the normalized coefficient of sin on zero to pi at frequency two n is
minus two divided by pi times four n squared minus one. -/
theorem sin_fourier_coefficient (n : ℤ) :
    fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n =
      -2 / ((Real.pi : ℂ) * (4 * (n : ℂ) ^ 2 - 1)) := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.neg_zero, fourier_zero, one_smul, sub_zero]
    rw [intervalIntegral.integral_ofReal, integral_sin]
    norm_num
    ring
  ·
    let S := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n
    let C := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) n
    have hs : S = 1 / (-2 * (π : ℂ) * Complex.I * n) * (-(π : ℂ) * C) := by
      have h := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn
        (f := fun x : ℝ => ((Real.sin x : ℝ) : ℂ))
        (f' := fun x : ℝ => ((Real.cos x : ℝ) : ℂ))
        (fun x _ => (Real.hasDerivAt_sin x).ofReal_comp)
        ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 π)
      simpa [S, C] using h
    have hneg : fourierCoeffOn Real.pi_pos
        (fun x : ℝ => -((Real.sin x : ℝ) : ℂ)) n = -S := by
      simpa [S] using fourierCoeffOn.const_mul
        (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) (-1) n Real.pi_pos
    have hc : C = 1 / (-2 * (π : ℂ) * Complex.I * n) * (-2 + (π : ℂ) * S) := by
      have h := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn
        (f := fun x : ℝ => ((Real.cos x : ℝ) : ℂ))
        (f' := fun x : ℝ => -((Real.sin x : ℝ) : ℂ))
        (fun x _ => by simpa using (Real.hasDerivAt_cos x).ofReal_comp)
        ((Complex.continuous_ofReal.comp Real.continuous_sin).neg.intervalIntegrable 0 π)
      rw [hneg] at h
      simpa [C, mul_neg, sub_neg_eq_add, show (-1 : ℂ) - 1 = -2 by ring] using h
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : n ≤ -1 ∨ 1 ≤ n := by omega
      rcases h with h | h
      · have hh : (n : ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith [sq_nonneg ((n : ℝ) + 1)]
      · have hh : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hd : (4 * (n : ℂ) ^ 2 - 1) ≠ 0 := by
      exact_mod_cast (show 4 * (n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    change S = _
    field_simp [hp, hnc] at hs hc
    field_simp [hp, hd]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (-2 * (π : ℂ) * Complex.I * (n : ℂ)) * hs - hc

end LeanLab.HelfgottMajor.FourierCoefficients726
