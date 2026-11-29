import LeanLab.ExceptionalSet.SquareWaveAverage722

/-!
P0082 page 370 display 40. Explicit coefficients of box smoothing.
Factor the existing trapezoid coefficient formula and use Euler's formula.
The resulting series is the sinc series of the averaged parity square wave.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open LeanLab.ExceptionalSet.U1539 (eC hcheck)
open LeanLab.ExceptionalSet.DQLemma9 (trapL9)
open LeanLab.ExceptionalSet.Prep1121Trapezoid

/-- The adjacent trapezoid coefficients are the explicit odd sinc coefficients.
Source P0082 page 370 display 40, derived Fourier calculation. -/
theorem averaged_wave_coeff (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (h : ℤ) :
    hcheck (fun t => (trapL9 (2 * Δ) t : ℂ)) h * (1 - eC (-(h : ℝ) / 2)) =
      if Odd h then
        ((2 / (Real.pi * h) * (Real.sin (Real.pi * h * Δ) / (Real.pi * h * Δ)) : ℝ) : ℂ) *
          (-Complex.I) else 0 := by
  have hhalf (j : ℤ) : eC (-(j : ℝ) / 2) = (-1 : ℂ) ^ j := by
    unfold eC
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-(j : ℝ) / 2 : ℝ) : ℂ) =
      (j : ℂ) * (-(Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul]
    have hp : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hp]
  by_cases ho : Odd h
  · have hn : h ≠ 0 := by rintro rfl; norm_num at ho
    have hh : eC (-(h : ℝ) / 2) = -1 := by
      rw [hhalf, neg_one_zpow_eq_ite, if_neg (Int.not_even_iff_odd.mpr ho)]
    have hh' : eC (-((h : ℝ) / 2)) = -1 := by
      convert hh using 1 <;> congr 1 <;> ring
    have hΔ21 : 2 * Δ < 1 := by linarith
    have hu : eC (-((h : ℝ) * ((2 * Δ) / 4))) = eC (-((h : ℝ) * Δ / 2)) := by
      congr 1; ring
    have hv : eC (-((h : ℝ) * (1 / 2 - (2 * Δ) / 4))) =
        (-1 : ℂ) * eC ((h : ℝ) * Δ / 2) := by
      rw [show -((h : ℝ) * (1 / 2 - (2 * Δ) / 4)) =
        -(h : ℝ) / 2 + (h : ℝ) * Δ / 2 by ring, DQLemma9.eC_add_l9, hh]
    have he (x : ℝ) : eC x = (Real.cos (2 * Real.pi * x) : ℂ) +
        (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
      unfold eC
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.exp_ofReal_mul_I _
    set θ := Real.pi * h * Δ with hθ
    have hep : eC ((h : ℝ) * Δ / 2) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [he, show 2 * Real.pi * ((h : ℝ) * Δ / 2) = θ by rw [hθ]; ring]
    have hem : eC (-((h : ℝ) * Δ / 2)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [he, show 2 * Real.pi * (-((h : ℝ) * Δ / 2)) = -θ by rw [hθ]; ring,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [if_pos ho, leaf_trap_coeff_formula (2 * Δ) (by positivity) hΔ21 h hn,
      hu, hv, hh', hh, hep, hem]
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hn
    have hπc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    rw [hθ]
    push_cast
    field_simp [hhc, hπc, hΔc]
    ring
  · have he : Even h := Int.not_odd_iff_even.mp ho
    rw [if_neg ho, hhalf, neg_one_zpow_eq_ite, if_pos he, sub_self, mul_zero]

/-- The explicit sinc series converges to the box average at every real point.
Source P0082 page 370 display 40, including the jump points. -/
theorem averaged_square_wave_series (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (y : ℝ) :
    HasSum (fun h : ℤ =>
      (if Odd h then
        ((2 / (Real.pi * h) * (Real.sin (Real.pi * h * Δ) / (Real.pi * h * Δ)) : ℝ) : ℂ) *
          (-Complex.I) else 0) * eC (h / 2 * y))
      (((1 / (2 * Δ) : ℝ) : ℂ) * (∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋)) := by
  have hΔ21 : 2 * Δ < 1 := by linarith
  have hs := (trapezoid_series_split (2 * Δ) (by positivity) hΔ21 (y / 2)).sub
    (trapezoid_series_split (2 * Δ) (by positivity) hΔ21 ((y - 1) / 2))
  rw [← wave_average_eq_trapezoids Δ hΔ hΔ4 y] at hs
  apply hs.congr_fun
  intro h
  rw [← averaged_wave_coeff Δ hΔ hΔ4 h]
  rw [show (h : ℝ) * (y / 2) = (h : ℝ) / 2 * y by ring,
    show (h : ℝ) * ((y - 1) / 2) = (h : ℝ) / 2 * y + (-(h : ℝ) / 2) by ring,
    DQLemma9.eC_add_l9]
  ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.averaged_wave_coeff
#print axioms LeanLab.ExceptionalSet.Task722.averaged_square_wave_series
