/-
P0093 page 158 two frequency kernel integrations leading to equation 4.7.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.KernelElementary695

namespace LeanLab.Linnik1951

open MeasureTheory

/-- The double integral of an even kernel of the frequency sum on the square
of radius T is twice the integral of its primitive on zero through twice T. -/
theorem even_kernel_box_primitive775 (f : ℝ → ℝ) (hf : Continuous f)
    (he : Function.Even f) (T : ℝ) :
    (∫ t in -T..T, ∫ u in -T..T, f (t + u)) =
      2 * (∫ v in (0 : ℝ)..(2 * T), ∫ u in (0 : ℝ)..v, f u) := by
  let F : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, f u
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hinner (t : ℝ) : (∫ u in -T..T, f (t + u)) = F (T - t) + F (T + t) := by
    rw [intervalIntegral.integral_comp_add_left]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (t + -T) 0) (hf.intervalIntegrable 0 (t + T))]
    have hsym : (∫ u in (t + -T)..0, f u) = F (T - t) := by
      calc
        _ = ∫ u in (0 : ℝ)..(T - t), f (-u) := by
          rw [intervalIntegral.integral_comp_neg, show -(T - t) = t + -T by ring,
            neg_zero]
        _ = _ := intervalIntegral.integral_congr (fun u _ => he u)
    rw [hsym, add_comm t T]
  calc
    _ = ∫ t in -T..T, F (T - t) + F (T + t) :=
      intervalIntegral.integral_congr (fun t _ => hinner t)
    _ = (∫ t in -T..T, F (T - t)) + (∫ t in -T..T, F (T + t)) :=
      intervalIntegral.integral_add
        ((hF.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        ((hF.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    _ = 2 * (∫ t in -T..T, F (T + t)) := by
      rw [show (∫ t in -T..T, F (T - t)) = ∫ t in -T..T, F (T + t) by
        simpa only [sub_eq_add_neg, neg_neg] using
          (intervalIntegral.integral_comp_neg (f := fun t => F (T + t)) (a := -T) (b := T))]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left, add_neg_cancel,
        show T + T = 2 * T by ring]

/-- Exact value of the reciprocal difference kernel in the square frequency
box of page 158. -/
theorem differenceKernel_eq775 (T : ℝ) (hT : 0 ≤ T) :
    differenceKernel376 T = 2 * (1 + 2 * T) * Real.log (1 + 2 * T) - 4 * T := by
  let f : ℝ → ℝ := fun x => 1 / (1 + |x|)
  have hf : Continuous f :=
    continuous_const.div (continuous_const.add continuous_abs) (fun x => by positivity)
  have he : Function.Even f := fun x => by simp [f]
  have hpos (v : ℝ) (hv : 0 ≤ v) : (∫ u in (0 : ℝ)..v, f u) = Real.log (1 + v) := by
    calc
      _ = ∫ u in (0 : ℝ)..v, 1 / (1 + u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hv] at hu
        simp [f, abs_of_nonneg hu.1]
      _ = ∫ u in (1 : ℝ)..(1 + v), 1 / u := by
        rw [intervalIntegral.integral_comp_add_left, add_zero]
      _ = _ := by
        rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  have hsum : differenceKernel376 T = ∫ t in -T..T, ∫ u in -T..T, f (t + u) := by
    apply intervalIntegral.integral_congr
    intro t _
    simpa only [f, neg_neg, sub_eq_add_neg] using
      (intervalIntegral.integral_comp_neg (f := fun u => 1 / (1 + |t + u|))
        (a := -T) (b := T))
  rw [hsum, even_kernel_box_primitive775 f hf he T]
  have hchange : (∫ v in (0 : ℝ)..(2 * T), ∫ u in (0 : ℝ)..v, f u) =
      ∫ v in (0 : ℝ)..(2 * T), Real.log (1 + v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by positivity : 0 ≤ 2 * T)] at hv
    exact hpos v hv.1
  rw [hchange, intervalIntegral.integral_comp_add_left, add_zero,
    integral_log, Real.log_one]
  ring

/-- Exact value of the exponentially decreasing sum kernel in the square
frequency box of page 158. -/
theorem sumKernel_eq775 (T : ℝ) (hT : 0 ≤ T) :
    sumKernel376 T = 4 * T / (Real.pi / 4) -
      2 * (1 - Real.exp (-(Real.pi / 4) * (2 * T))) / (Real.pi / 4) ^ 2 := by
  let c : ℝ := Real.pi / 4
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let f : ℝ → ℝ := fun x => Real.exp (-c * |x|)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : Function.Even f := fun x => by simp [f]
  change (∫ t in -T..T, ∫ u in -T..T, f (t + u)) =
    4 * T / c - 2 * (1 - Real.exp (-c * (2 * T))) / c ^ 2
  rw [even_kernel_box_primitive775 f hf he T]
  have hpos (v : ℝ) (hv : 0 ≤ v) :
      (∫ u in (0 : ℝ)..v, f u) = (1 - Real.exp (-c * v)) / c := by
    calc
      _ = ∫ u in (0 : ℝ)..v, Real.exp (-c * u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hv] at hu
        simp [f, abs_of_nonneg hu.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr hc), integral_exp]
        simp only [mul_zero, Real.exp_zero, smul_eq_mul]
        field_simp
        ring
  have hchange : (∫ v in (0 : ℝ)..(2 * T), ∫ u in (0 : ℝ)..v, f u) =
      ∫ v in (0 : ℝ)..(2 * T), (1 - Real.exp (-c * v)) / c := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by positivity : 0 ≤ 2 * T)] at hv
    exact hpos v hv.1
  have hcont : Continuous (fun v : ℝ => Real.exp (-c * v)) := by fun_prop
  rw [hchange, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr hc), integral_exp]
  simp only [mul_zero, Real.exp_zero, sub_zero, smul_eq_mul, mul_one]
  field_simp
  ring

end LeanLab.Linnik1951
