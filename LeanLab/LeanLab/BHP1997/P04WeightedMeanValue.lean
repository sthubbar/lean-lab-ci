/-
P0069 pages 43 and 45. Transfer a cumulative energy bound to the weight of display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace LeanLab.BHP1997.DecompC165d
open MeasureTheory Set
open scoped Interval

/-- Auxiliary to P0069 page 43, display 5.1, and page 45, the G2 estimate.
CONDITIONAL on the linear bound for the cumulative energy. -/
theorem p04_weighted_integral_of_cumulative (f : ℝ → ℝ) (hf : Continuous f)
    {Y T a b : ℝ} (hY : 0 ≤ Y) (hT : 0 < T) (ha : 0 ≤ a)
    (hbound : ∀ t ∈ Icc 0 Y, (∫ s in 0..t, f s) ≤ a * t + b) :
    (∫ t in 0..Y, f t / (T ^ 2 + t ^ 2)) ≤ a * (Real.pi / (2 * T)) + b / T ^ 2 := by
  let W (t : ℝ) := (T ^ 2 + t ^ 2)⁻¹
  let W' (t : ℝ) := -(2 * t) / (T ^ 2 + t ^ 2) ^ 2
  let D (t : ℝ) := a * t + b - ∫ s in 0..t, f s
  have hden (t : ℝ) : 0 < T ^ 2 + t ^ 2 := by positivity
  have hW (t : ℝ) : HasDerivAt W (W' t) t := by
    convert (((hasDerivAt_id t).pow 2).const_add (T ^ 2)).inv (hden t).ne' using 1
    · rfl
    · norm_num [W']
  have hD (t : ℝ) : HasDerivAt D (a - f t) t := by
    have hF : HasDerivAt (fun u => ∫ s in 0..u, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hlinear : HasDerivAt (fun u : ℝ => a * u + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    exact hlinear.fun_sub hF
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun t => (hW t).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hW'c : Continuous W' := ((continuous_const.mul continuous_id).neg).div
    ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun t => pow_ne_zero _ (hden t).ne')
  have hDc' : Continuous (fun t => a - f t) := continuous_const.sub hf
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := Y) hWc.continuousOn hDc.continuousOn
    (fun t _ => hW t) (fun t _ => hD t) (hW'c.intervalIntegrable _ _) (hDc'.intervalIntegrable _ _)
  have hneg : (∫ t in 0..Y, W' t * D t) ≤ 0 := by
    apply neg_nonneg.mp
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hY
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ 2 * t)) (sq_nonneg _))
      (sub_nonneg.mpr (hbound t ht))
  have hright : 0 ≤ W Y * D Y :=
    mul_nonneg (inv_nonneg.mpr (hden Y).le) (sub_nonneg.mpr (hbound Y ⟨hY, le_rfl⟩))
  have hleft : W 0 * D 0 = b / T ^ 2 := by simp [W, D, div_eq_mul_inv, mul_comm]
  have hsplit : (∫ t in 0..Y, W t * (a - f t)) =
      a * (∫ t in 0..Y, W t) - (∫ t in 0..Y, f t / (T ^ 2 + t ^ 2)) := by
    calc
      _ = ∫ t in 0..Y, a * W t - W t * f t := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun t => a * W t) (g := fun t => W t * f t)
          ((continuous_const.mul hWc).intervalIntegrable _ _)
          ((hWc.mul hf).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        simp only [W, div_eq_mul_inv, mul_comm (f _) _]
  have hWint : (∫ t in 0..Y, W t) ≤ Real.pi / (2 * T) := by
    dsimp [W]
    rw [integral_inv_sq_add_sq hT.ne', zero_div, Real.arctan_zero, sub_zero]
    calc
      _ ≤ T⁻¹ * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (inv_nonneg.mpr hT.le)
      _ = _ := by ring
  rw [hsplit, hleft] at hparts
  linarith [mul_le_mul_of_nonneg_left hWint ha]

/-- Auxiliary to P0069 page 43, display 5.1, and page 45, the G2 estimate.
CONDITIONAL on the linear bound for the cumulative energy on centered intervals. -/
theorem p04_weighted_integral_of_symmetric_cumulative (f : ℝ → ℝ) (hf : Continuous f)
    {Y T a b : ℝ} (hY : 0 ≤ Y) (hT : 0 < T) (ha : 0 ≤ a)
    (hbound : ∀ t ∈ Icc 0 Y, (∫ s in (-t)..t, f s) ≤ a * t + b) :
    (∫ t in (-Y)..Y, f t / (T ^ 2 + t ^ 2)) ≤ a * (Real.pi / (2 * T)) + b / T ^ 2 := by
  have reflect (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ) :
      (∫ t in 0..u, g t + g (-t)) = ∫ t in (-u)..u, g t := by
    rw [intervalIntegral.integral_add (f := g) (g := fun t => g (-t)) (hg.intervalIntegrable _ _)
      ((hg.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg, neg_zero]
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
  have hhalf := p04_weighted_integral_of_cumulative (fun t => f t + f (-t))
    (hf.add (hf.comp continuous_neg)) hY hT ha (fun t ht => by
      rw [reflect f hf]
      exact hbound t ht)
  refine (le_of_eq ?_).trans hhalf
  let g (t : ℝ) := f t / (T ^ 2 + t ^ 2)
  have hg : Continuous g := hf.div (continuous_const.add (continuous_id.pow 2))
    (fun t => (show 0 < T ^ 2 + t ^ 2 by positivity).ne')
  rw [show (∫ t in (-Y)..Y, f t / (T ^ 2 + t ^ 2)) = ∫ t in (-Y)..Y, g t from rfl,
    ← reflect g hg Y]
  apply intervalIntegral.integral_congr
  intro t _
  simp [g, add_div]

end LeanLab.BHP1997.DecompC165d
