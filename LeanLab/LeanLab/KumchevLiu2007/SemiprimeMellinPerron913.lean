import LeanLab.PNTPort.PsiChi.SmoothedDirichlet

/-!
A shifted Mellin integral for the semiprime moment in Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Complex Set MeasureTheory ArithmeticFunction
open LeanLab.PNTPort.PsiChi

/-- P0088 page 15, the smoothed prime input to the semiprime moment.
Twisting the von Mangoldt coefficients by a pure imaginary power
shifts the argument of the logarithmic derivative in the vertical
integral to the right of one. -/
theorem shifted_smoothedChebyshevChi_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) {SmoothingF : ℝ → ℝ}
    (hDiff : ContDiff ℝ 1 SmoothingF)
    (hPos : ∀ x > 0, 0 ≤ SmoothingF x)
    (hSupp : Function.support SmoothingF ⊆ Set.Icc (1 / 2) 2)
    (hMass : ∫ x in Set.Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (hX : 3 < X) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    VerticalIntegral'
      (fun s =>
        -deriv (DirichletCharacter.LFunction χ) (s - (u : ℂ) * I) /
          DirichletCharacter.LFunction χ (s - (u : ℂ) * I) *
        mellin (fun x => (Smooth1 SmoothingF δ x : ℂ)) s * (X : ℂ) ^ s)
      (1 + (Real.log X)⁻¹) =
      ∑' n : ℕ, χ (n : ZMod q) * vonMangoldt n * (n : ℂ) ^ ((u : ℂ) * I) *
        Smooth1 SmoothingF δ (n / X) := by
  let b : ℕ → ℂ := fun n => χ (n : ZMod q) * vonMangoldt n
  let a : ℕ → ℂ := fun n => b n * (n : ℂ) ^ ((u : ℂ) * I)
  have hb (n : ℕ) : ‖b n‖ ≤ vonMangoldt n := norm_chi_vonMangoldt_le χ n
  have hb0 : b 0 = 0 := a_zero hb
  have ha (n : ℕ) : ‖a n‖ ≤ vonMangoldt n := by
    by_cases hn : n = 0
    · subst n
      simp [a, hb0]
    · have hnorm : ‖(n : ℂ) ^ ((u : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp [Complex.mul_re]
      show ‖b n * (n : ℂ) ^ ((u : ℂ) * I)‖ ≤ vonMangoldt n
      rw [norm_mul, hnorm, mul_one]
      exact hb n
  have hShift (s : ℂ) (hs : 1 < s.re) :
      LSeries a s = -deriv (DirichletCharacter.LFunction χ) (s - (u : ℂ) * I) /
        DirichletCharacter.LFunction χ (s - (u : ℂ) * I) := by
    have hs' : 1 < (s - (u : ℂ) * I).re := by simpa [Complex.sub_re, Complex.mul_re] using hs
    rw [← LSeries_chi_vonMangoldt_eq χ hs']
    change LSeries a s = LSeries b (s - (u : ℂ) * I)
    rw [LSeries_eq_tsum (a_zero ha), LSeries_eq_tsum hb0]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, a, hb0]
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [Complex.cpow_sub s ((u : ℂ) * I) hn', div_div_eq_mul_div]
  have hLine : 1 < 1 + (Real.log X)⁻¹ := by
    have hLog : 0 < Real.log X := Real.log_pos (by linarith)
    linarith [inv_pos.mpr hLog]
  have h := smoothedSum_eq ha hDiff hPos hSupp hMass hX hδ hδ1
  convert h using 1
  dsimp [SmoothedSum, VerticalIntegral', VerticalIntegral]
  congr 3
  ext t
  simp only [SmoothedIntegrand]
  rw [hShift _ (by simpa using hLine)]

end LeanLab.KumchevLiu2007.Task913
