import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_stirling_five_half
/-!
The real Laplace kernel in Binet's digamma formula.
Source P0014 page 34 display 4.10 and DLMF 5.9.13.
The existing complex Laplace formula supplies this normalization.
AI wrote the Lean code. Binary Goldbach is open.
-/
open Complex MeasureTheory Set
open LeanLab.HelfgottMajor.Decomp457b
set_option maxHeartbeats 600000
namespace LeanLab.HelfgottMajor.BinetRealLaplace726

/-- The positive real Laplace integral equals log y minus one over twice y minus digamma y.
P0014 page 34 display 4.10, DLMF 5.9.13 after the constant term is separated. -/
theorem real_binet_laplace_formula (y : ℝ) (hy : 0 < y) :
    ((∫ s in Ioi (0 : ℝ), Real.exp (-(y*s)) *
      (1/2-1/s+1/(Real.exp s-1)) : ℝ) : ℂ) =
      Complex.log (y : ℂ) - 1 / (2 * (y : ℂ)) - Complex.digamma (y : ℂ) := by
  have hyc : 0 < (y : ℂ).re := by simpa
  have hK := binet_laplace_kernel_integrable (y : ℂ) hyc
  have heq : (fun s : ℝ => Complex.exp (-(s : ℂ) * (y : ℂ))) =
      (fun s : ℝ => Complex.exp (-(y : ℂ) * s)) := by
    funext s
    congr 1
    ring
  have hE : IntegrableOn (fun s : ℝ => Complex.exp (-(s : ℂ) * (y : ℂ))) (Ioi 0) := by
    rw [heq]
    exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
  have hEv : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (y : ℂ)) = 1 / (y : ℂ) := by
    rw [heq, integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      ((Real.exp (-(y*s)) * (1/2-1/s+1/(Real.exp s-1)) : ℝ) : ℂ) =
        -((1/(s : ℂ)-1/(1-(Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ)*(y : ℂ))) -
          (1/2 : ℂ)*Complex.exp (-(s : ℂ)*(y : ℂ)) := by
    intro s hs
    have hs0 : 0 < s := hs
    have he1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs0
    have hr : 1/2-1/s+1/(Real.exp s-1) =
        -(1/s-1/(1-Real.exp (-s)))-1/2 := by
      rw [Real.exp_neg]
      have hne : Real.exp s - 1 ≠ 0 := by linarith
      have hne2 : 1-(Real.exp s)⁻¹ ≠ 0 := by
        have := inv_lt_one_of_one_lt₀ he1
        linarith
      field_simp
      ring
    have hc : 1/(s : ℂ)-1/(1-(Real.exp (-s) : ℂ)) =
        ((1/s-1/(1-Real.exp (-s)) : ℝ) : ℂ) := by push_cast; ring
    have hexp : Complex.exp (-(s : ℂ)*(y : ℂ)) = (Real.exp (-(y*s)) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hc, hexp, hr]
    push_cast
    ring
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_sub, integral_neg, integral_const_mul, hEv]
  · rw [Prep1122BinetSplit.digamma_log_laplace (y : ℂ) hyc]
    field_simp
    simp_rw [mul_comm (y : ℂ)]
    ring
  · exact hK.neg
  · exact hE.const_mul _

end LeanLab.HelfgottMajor.BinetRealLaplace726
