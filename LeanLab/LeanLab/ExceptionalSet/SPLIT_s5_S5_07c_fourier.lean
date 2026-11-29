/-
Split of the LEAF `leaf_s5_07b_fourier_hasSum` of
`LeanLab.ExceptionalSet.SPLIT_s5_S5_07b_squarewave`, KEEP GOING unit S5-07c, CLOUD S5
burst-20261127. P0082 Bruedern and Perelli 1998, §7, p. 370, display (40).

The averaged square wave `s5AvgWave Δ` is a continuous function of period `2`.  Its Fourier
coefficients at the frequencies `h/2` are `s5SqCoeff Δ h`, and these are absolutely summable,
so by `hasSum_fourier_series_of_summable` of Mathlib its Fourier series converges to it at
every point.  The split:

* `leaf_s5_07c_coeff`, MEDIUM, proved from the existing clean multiplier supplier:
  `(1/2) ∫_0^2 e(-h y/2) s5AvgWave Δ y dy = s5SqCoeff Δ h`, the coefficient computation of
  display (40), by Fubini and the coefficient `2/(π i h)` of the wave.

Proved here: `s5_07c_continuous`, an integral of a bounded measurable function between moving
limits; `s5_07c_periodic`, since `(-1)^{⌊t + 2⌋} = (-1)^{⌊t⌋}`; `s5_07c_coeff_le_sq`, `‖s5SqCoeff Δ h‖ ≤ (2/(9Δ)) / h²`, and hence the summability;
and the assembly `leaf_s5_07b_fourier_hasSum_of_leaves`, the exact statement of the leaf being
split, through Mathlib's `hasSum_fourier_series_of_summable` on `AddCircle 2`.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_07b_squarewave

namespace LeanLab.ExceptionalSet.U1539

/-- LEAF: display (40), p. 370, the Fourier coefficients of the smoothed square wave, MEDIUM.
`(1/2) ∫_0^2 e(-h y/2) s5AvgWave Δ y dy = s5SqCoeff Δ h`: by Fubini the coefficient of the
average is the coefficient `2/(π i h)` of the wave, `h` odd, `0` for `h` even, times the
average `sin(π h Δ)/(π h Δ)` of `e(h u/2)` over `|u| ≤ Δ`. -/
theorem leaf_s5_07c_coeff (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h := by
  exact leaf_s5_07c_coeff_of_leaves Δ hΔ₀ hΔ₁ h

/-- `leaf_s5_07b_fourier_hasSum`, exact statement, from the coefficient leaf, the proved pieces and Mathlib's
`hasSum_fourier_series_of_summable`. -/
theorem leaf_s5_07b_fourier_hasSum_of_leaves (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (y : ℝ) :
    HasSum (fun h : ℤ => s5SqCoeff Δ h * eC (h / 2 * y)) (s5AvgWave Δ y) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hp := s5_07c_periodic Δ hΔ₀
  set f : C(AddCircle (2 : ℝ), ℂ) :=
    ⟨hp.lift, continuous_coinduced_dom.mpr (s5_07c_continuous Δ hΔ₀)⟩ with hfdef
  have hfour : ∀ (n : ℤ) (x : ℝ), fourier n (x : AddCircle (2 : ℝ)) = eC (n / 2 * x) := by
    intro n x
    rw [fourier_coe_apply]
    unfold eC
    congr 1
    push_cast
    ring
  have hfc : ∀ n : ℤ, fourierCoeff f n = s5SqCoeff Δ n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add, ← leaf_s5_07c_coeff Δ hΔ₀ hΔ₁ n,
      Complex.real_smul]
    congr 1
    · norm_num
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [hfdef, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul]
      rw [hfour]
      congr 2
      push_cast
      ring
  have hsum : Summable (fourierCoeff f) := by
    have : fourierCoeff f = s5SqCoeff Δ := funext hfc
    rw [this]; exact s5_07c_summable Δ hΔ₀
  have H := (hasSum_fourier_series_of_summable hsum).mapL
    (ContinuousMap.evalCLM ℂ ((y : ℝ) : AddCircle (2 : ℝ)))
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, hfc, smul_eq_mul] at H
  have hval : f ((y : ℝ) : AddCircle (2 : ℝ)) = s5AvgWave Δ y := by
    simp only [hfdef, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  rw [hval] at H
  convert H using 2 with n
  rw [hfour]

/-- Twin check: the assembly has the type of the leaf being split. -/
example : type_of% @leaf_s5_07b_fourier_hasSum := @leaf_s5_07b_fourier_hasSum_of_leaves

/-- The supplier has exactly the sealed coefficient type. -/
example : type_of% @leaf_s5_07c_coeff := @leaf_s5_07c_coeff_of_leaves

end LeanLab.ExceptionalSet.U1539
