import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
Fourier coefficient support for Pomerance Lemma 3, as cited on P0014 page 36 display 4.20.
Source https://math.dartmouth.edu/~carlp/pvrev.pdf page 4.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.PomeranceFourier689
open Real Complex MeasureTheory Set intervalIntegral
/-- The sine coefficient on a half period, used for the Fourier series of absolute sine.
Derived support for Pomerance Lemma 3. -/
theorem sin_fourier_coefficient (n : ℤ) :
    fourierCoeffOn Real.pi_pos (fun x : ℝ => (Real.sin x : ℂ)) n =
      -2 / ((Real.pi : ℂ) * (4 * (n : ℂ) ^ 2 - 1)) := by
  let f : ℝ → ℂ := fun x => (Real.sin x : ℂ)
  let g : ℝ → ℂ := fun x => (Real.cos x : ℂ)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    simpa [f, g] using (Real.hasDerivAt_sin x).ofReal_comp
  have hg (x : ℝ) : HasDerivAt g (-f x) x := by
    simpa [f, g] using (Real.hasDerivAt_cos x).ofReal_comp
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hgc : Continuous g := by dsimp [g]; fun_prop
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, smul_eq_mul, real_smul, one_mul]
    rw [intervalIntegral.integral_ofReal]
    norm_num [integral_sin]
    ring
  · have h1 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn
      (fun x _ => hf x) (hgc.intervalIntegrable _ _)
    have h2 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn
      (fun x _ => hg x) (hfc.neg.intervalIntegrable _ _)
    have hneg : fourierCoeffOn Real.pi_pos (fun x => -f x) n =
        -fourierCoeffOn Real.pi_pos f n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
      simp only [smul_neg, intervalIntegral.integral_neg, smul_neg]
    rw [hneg] at h2
    simp only [f, g, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero,
      Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, sub_zero, sub_self,
      mul_zero, zero_sub, add_zero, fourier_eval_zero, one_mul] at h1 h2
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hd : 4 * (n : ℂ) ^ 2 - 1 ≠ 0 := by
      exact_mod_cast (show (4 * n ^ 2 - 1 : ℤ) ≠ 0 by omega)
    have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div,
      Complex.exp_zero, one_mul] at h2
    field_simp at h1 h2
    apply (eq_div_iff (mul_ne_zero hp0 hd)).mpr
    rw [← h1] at h2
    linear_combination -h2 +
      (4 * (Real.pi : ℂ) * n ^ 2 * fourierCoeffOn Real.pi_pos f n) * I_sq

end LeanLab.HelfgottMajor.PomeranceFourier689
