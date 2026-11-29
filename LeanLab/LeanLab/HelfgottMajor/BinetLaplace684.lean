import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_stirling_five_half

/-!
Derived real Laplace identity from DLMF 5.9.13.
Helfgott P0014 page 34 display 4.10 cites Binet's digamma formula.
AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.BinetLaplace684
open Complex MeasureTheory Set

/-- The real Binet Laplace integral in terms of the digamma function. -/
lemma real_laplace_eq (y : ℝ) (hy : 0 < y) :
    ((∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) *
      (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      Complex.log (y : ℂ) - 1 / (2 * (y : ℂ)) - Complex.digamma (y : ℂ) := by
  have hyp : 0 < (y : ℂ).re := by simpa using hy
  have hD := Prep1122BinetSplit.digamma_log_laplace (y : ℂ) hyp
  have hK := Decomp457b.binet_laplace_kernel_integrable (y : ℂ) hyp
  have hE : IntegrableOn (fun s : ℝ => Complex.exp (-(y : ℂ) * s)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hy) 0
  have hEv : ∫ s in Ioi (0 : ℝ), Complex.exp (-(y : ℂ) * s) = 1 / (y : ℂ) := by
    rw [integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hy) 0]
    simp
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ((Real.exp (-(y * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) : ℝ) : ℂ) =
      -((1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) *
        Complex.exp (-(s : ℂ) * y)) - (1 / 2 : ℂ) * Complex.exp (-(y : ℂ) * s) := by
    intro s hs
    have hs0 : 0 < s := hs
    have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
    have hr : 1 / 2 - 1 / s + 1 / (Real.exp s - 1) =
        -(1 / s - 1 / (1 - Real.exp (-s))) - 1 / 2 := by
      rw [Real.exp_neg]
      have hd : 1 - (Real.exp s)⁻¹ ≠ 0 := by
        have := inv_lt_one_of_one_lt₀ he
        linarith
      have hd2 : Real.exp s - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hr]
    push_cast
    have hx : -(s : ℂ) * y = -(y : ℂ) * s := by ring
    rw [hx]
    ring_nf

  rw [← _root_.integral_complex_ofReal]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hKn : IntegrableOn (fun s : ℝ =>
      -((1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) *
        Complex.exp (-(s : ℂ) * y))) (Ioi 0) := hK.neg
  have hEc : IntegrableOn (fun s : ℝ =>
      (1 / 2 : ℂ) * Complex.exp (-(y : ℂ) * s)) (Ioi 0) := hE.const_mul _
  rw [integral_sub hKn hEc, integral_neg, integral_const_mul, hEv]
  linear_combination hD

end LeanLab.HelfgottMajor.BinetLaplace684
