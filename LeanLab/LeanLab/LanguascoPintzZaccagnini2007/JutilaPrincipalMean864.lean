import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalPole864
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.LPZ2007

open Complex MeasureTheory

noncomputable section

/-- Averaging the principal pole over the two logarithmic cutoff intervals.
Any common lower cutoff cancels when taking the difference of the averages.
This is the integration of the pole term on Jutila page 53.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_principal_residue_average864 {q : ℕ} [NeZero q] (s : ℂ) (hs : s.re < 1)
    (c a b u v : ℝ) (hab : a < b) (huv : u < v) :
    let P (y : ℝ) := residue (fun w => DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      (((Real.exp y : ℝ) : ℂ) ^ w - ((Real.exp c : ℝ) : ℂ) ^ w) * Gamma w) (-s)
    let J := if s = 0 then (↑((u + v - a - b) / 2) : ℂ)
      else Gamma (-s) *
        ((∫ y : ℝ in u..v, Complex.exp ((-s) * y)) / (↑(v - u) : ℂ) -
          (∫ x : ℝ in a..b, Complex.exp ((-s) * x)) / (↑(b - a) : ℂ))
    (∫ y : ℝ in u..v, P y) / (↑(v - u) : ℂ) -
        (∫ x : ℝ in a..b, P x) / (↑(b - a) : ℂ) =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) * J := by
  intro P J
  let E := ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)
  let g (y : ℝ) := if s = 0 then (y : ℂ) else Gamma (-s) * Complex.exp ((-s) * y)
  have hcpow (y : ℝ) : ((Real.exp y : ℝ) : ℂ) ^ (-s) = Complex.exp ((-s) * y) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
      ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp, mul_comm]
  have hvalue (y : ℝ) : P y = E * (g y - g c) := by
    change residue (fun w => DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      (((Real.exp y : ℝ) : ℂ) ^ w - ((Real.exp c : ℝ) : ℂ) ^ w) * Gamma w) (-s) = _
    rw [jutila_principal_pole_residue864 q s hs _ _ (Real.exp_pos _) (Real.exp_pos _)]
    by_cases hz : s = 0
    · simp [g, E, hz]
    · simp only [ite_eq_right hz, hcpow, mul_sub, g, E]
  have hc : Continuous g := by
    by_cases hz : s = 0 <;> simp only [g, hz, ite_true, ite_false] <;> fun_prop
  have hMean (l r : ℝ) (hlr : l < r) :
      (∫ y : ℝ in l..r, P y) / (↑(r - l) : ℂ) =
        E * ((∫ y : ℝ in l..r, g y) / (↑(r - l) : ℂ) - g c) := by
    have hne : (↑(r - l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hlr).ne'
    simp_rw [hvalue]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul]
    field_simp
  rw [hMean u v huv, hMean a b hab, ← mul_sub]
  change E * _ = E * J
  congr 1
  by_cases hz : s = 0
  · have hid (l r : ℝ) (hlr : l < r) :
        (∫ t : ℝ in l..r, (t : ℂ)) / (↑(r - l) : ℂ) = (↑((r + l) / 2) : ℂ) := by
      rw [intervalIntegral.integral_ofReal, integral_id]
      have hne : (↑(r - l) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hlr).ne'
      push_cast at hne ⊢
      field_simp
      ring
    simp only [g, J, hz, ite_true, hid u v huv, hid a b hab]
    push_cast
    ring
  · simp only [g, J, ite_eq_right hz, intervalIntegral.integral_const_mul]
    ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_principal_residue_average864
