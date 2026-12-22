/-
An explicit form of the near-one estimate in P0029 display 6.9.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- Page 24 display 6.9, the quantitative beta factor bound near one.
The common real part deficit is at most H divided by log X. -/
theorem betaC_near_one897 {X H : ℝ} (hX : 1 < X) (hH : 0 ≤ H)
    (hsmall : H / Real.log X ≤ 1 / 4) {u v : ℂ}
    (hu : 1 - H / Real.log X ≤ u.re) (hv : 1 - H / Real.log X ≤ v.re) :
    ‖Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v)‖ ≤ 1 + 4 * H / Real.log X := by
  let d := H / Real.log X
  have hd : 0 ≤ d := div_nonneg hH (Real.log_pos hX).le
  have hu0 : 0 < u.re := by linarith
  have hv0 : 0 < v.re := by linarith
  have hp : (-1 : ℝ) < -2 * d := by linarith
  have hpower : IntervalIntegrable (fun x : ℝ => x ^ (-2 * d)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hreflect : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-2 * d)) volume 0 1 := by
    simpa using (hpower.comp_sub_left 1).symm
  have hmajor : IntervalIntegrable
      (fun x : ℝ => (1 / 2) * (x ^ (-2 * d) + (1 - x) ^ (-2 * d))) volume 0 1 :=
    (hpower.add hreflect).const_mul _
  have hbeta := (Complex.betaIntegral_convergent hu0 hv0).norm
  have hcompare : ‖Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v)‖ ≤
      ∫ x in (0 : ℝ)..1, ((1 / 2) * (x ^ (-2 * d) + (1 - x) ^ (-2 * d)) : ℝ) := by
    rw [← Complex.betaIntegral_eq_Gamma_mul_div u v hu0 hv0]
    unfold Complex.betaIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hbeta hmajor
    intro x hx
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hcast : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hx']
    simp only [Complex.sub_re, Complex.one_re]
    have hu' : -d ≤ u.re - 1 := by linarith
    have hv' : -d ≤ v.re - 1 := by linarith
    have hprod : x ^ (u.re - 1) * (1 - x) ^ (v.re - 1) ≤ x ^ (-d) * (1 - x) ^ (-d) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hu')
        (Real.rpow_le_rpow_of_exponent_ge hx' (by linarith [hx.1]) hv')
        (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx.1.le _)
    have hsq (y : ℝ) (hy : 0 ≤ y) : (y ^ (-d)) ^ 2 = y ^ (-2 * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
      push_cast
      congr 1
      ring
    have ham := sq_nonneg (x ^ (-d) - (1 - x) ^ (-d))
    nlinarith only [hprod, ham, hsq x hx.1.le, hsq (1 - x) hx'.le]
  have hval : (∫ x in (0 : ℝ)..1, x ^ (-2 * d)) = 1 / (1 - 2 * d) := by
    rw [integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    congr 1
    ring
  have hval' : (∫ x in (0 : ℝ)..1, (1 - x) ^ (-2 * d)) = 1 / (1 - 2 * d) := by
    simpa only [sub_self, sub_zero, hval] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun x => x ^ (-2 * d)) 1)
  calc
    ‖Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v)‖ ≤ _ := hcompare
    _ = 1 / (1 - 2 * d) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpower hreflect,
        hval, hval']
      ring
    _ ≤ 1 + 4 * H / Real.log X := by
      rw [show 4 * H / Real.log X = 4 * d by dsimp [d]; ring]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hd (show 0 ≤ 1 - 4 * d by linarith)]

end LeanLab.BhowmikGrimmelt2026
