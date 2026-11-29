import LeanLab.ExceptionalSet.SPLIT_s5_S5_07c_fourier

/-!
P0082 page 370 display 40. Recover the integral coefficient from the
proved absolutely convergent averaged square wave series.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open MeasureTheory AddCircle
open LeanLab.ExceptionalSet.U1539

/-- The Fourier integral of the explicit box average has the fixed odd sinc coefficient.
This is a derived coefficient identity for P0082 page 370 display 40. -/
theorem averaged_wave_coefficient_integral (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h := by
  letI : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let c : ℤ → ℂ := s5SqCoeff Δ
  have hp := s5_07c_periodic Δ hΔ₀
  let f : AddCircle (2 : ℝ) → ℂ := hp.lift
  let G : ℤ → AddCircle (2 : ℝ) → ℂ := fun j x =>
    fourier (-h) x * (c j * fourier j x)
  have hfour : ∀ (n : ℤ) (x : ℝ), fourier n (x : AddCircle (2 : ℝ)) = eC (n / 2 * x) := by
    intro n x
    rw [fourier_coe_apply]
    unfold eC
    congr 1
    push_cast
    ring
  have hi : ∀ j, Integrable (G j) haarAddCircle := by
    intro j
    have hc : Continuous (G j) := by
      unfold G
      fun_prop
    simpa only [MeasureTheory.IntegrableOn, Measure.restrict_univ] using
      hc.continuousOn.integrableOn_compact (μ := haarAddCircle) isCompact_univ
  have hn : ∀ j x, ‖G j x‖ = ‖c j‖ := by
    intro j x
    simp [G, norm_mul, fourier_apply, Circle.norm_coe]
  have hsum : Summable (fun j => ∫ x, ‖G j x‖ ∂haarAddCircle) := by
    simpa only [hn, integral_const, probReal_univ, one_smul] using
      (s5_07c_summable Δ hΔ₀).norm
  have hs : ∀ x, HasSum (fun j => G j x) (fourier (-h) x * f x) := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      have H := (leaf_s5_07b_fourier_hasSum Δ hΔ₀ hΔ₁ y).mul_left
        (fourier (-h) (y : AddCircle (2 : ℝ)))
      simpa only [G, c, f, Function.Periodic.lift_coe, hfour] using H
  have heg : ∀ j, (∫ x, G j x ∂haarAddCircle) =
      c j * (Pi.single j (1 : ℂ) : ℤ → ℂ) h := by
    intro j
    calc (∫ x, G j x ∂haarAddCircle) =
        c j * fourierCoeff (fourier j : AddCircle (2 : ℝ) → ℂ) h := by
          rw [fourierCoeff, ← integral_const_mul]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => by simp only [G, smul_eq_mul]; ring)
      _ = _ := by rw [fourierCoeff_fourier]
  have H := (hasSum_integral_of_summable_integral_norm hi hsum).tsum_eq
  have hval : (∫ x, (∑' j, G j x) ∂haarAddCircle) = fourierCoeff f h := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => (hs x).tsum_eq)
  rw [hval] at H
  have hc : fourierCoeff f h = c h := by
    rw [← H]
    simp_rw [heg]
    simp [Pi.single_apply, mul_ite, eq_comm]
  rw [fourierCoeff_eq_intervalIntegral f h 0, zero_add, Complex.real_smul] at hc
  have heq : (fun x : ℝ => fourier (-h) (x : AddCircle (2 : ℝ)) • f x) =
      (fun x : ℝ => eC (-(h / 2 * x)) * s5AvgWave Δ x) := by
    funext x
    simp only [f, Function.Periodic.lift_coe, smul_eq_mul, hfour]
    congr 2
    push_cast
    ring
  rw [heq] at hc
  norm_num at hc ⊢
  exact hc

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.averaged_wave_coefficient_integral
