import LeanLab.Pintz2018.Certificates117Core
import LeanLab.Pintz2018.LaplaceAlgebra847

/-!
# Convolution and scaling for the Pintz kernel

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018

open MeasureTheory Set
open scoped Interval

/-- The function h in display 4.20, extended by zero off its support. -/
noncomputable def pintzQuadratic (v : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun w => 1 - w^2) v

/-- The Pintz kernel agrees with the convolution in display 4.20 on its positive support. -/
theorem gP_convolution_integral (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :
    gP u = ∫ v : ℝ, pintzQuadratic v * pintzQuadratic (u - v) := by
  let f (v : ℝ) := (1-v^2) * (1-(u-v)^2)
  have hsupport : (fun v => pintzQuadratic v * pintzQuadratic (u-v)) =
      (Icc (u-1) 1).indicator f := by
    funext v
    by_cases hv : v ∈ Icc (u-1) 1
    · have hv₁ : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1, hv.1], hv.2⟩
      have hv₂ : u-v ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hu.1, hv.2], by linarith [hv.1]⟩
      rw [pintzQuadratic, pintzQuadratic, indicator_of_mem hv₁, indicator_of_mem hv₂,
        indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      by_cases hv₁ : v ∈ Icc (-1 : ℝ) 1
      · have hv₂ : u-v ∉ Icc (-1 : ℝ) 1 := fun hu' => hv ⟨by linarith [hu'.2], hv₁.2⟩
        simp [pintzQuadratic, indicator_of_notMem hv₂]
      · simp [pintzQuadratic, indicator_of_notMem hv₁]
  rw [hsupport, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show u-1 ≤ 1 by linarith [hu.2])]
  let P (v : ℝ) := 30 * (1-u^2) * v + 30*u*v^2 + 10*(u^2-2)*v^3 - 15*u*v^4 + 6*v^5
  have hP (v : ℝ) : HasDerivAt P (30 * f v) v := by
    have h := (((((hasDerivAt_id v).const_mul (30 * (1-u^2))).add
      ((hasDerivAt_pow 2 v).const_mul (30*u))).add
      ((hasDerivAt_pow 3 v).const_mul (10*(u^2-2)))).sub
      ((hasDerivAt_pow 4 v).const_mul (15*u))).add
      ((hasDerivAt_pow 5 v).const_mul 6)
    convert h using 1
    · rfl
    · simp [f]
      ring
  have hfi : IntervalIntegrable (fun v => 30 * f v) volume (u-1) 1 :=
    (show Continuous (fun v => 30 * f v) by unfold f; fun_prop).intervalIntegrable _ _
  apply mul_left_cancel₀ (show (30 : ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hP v) hfi]
  have h := LaplaceAlgebra847.convolution_endpoint_polynomial u
  change P 1 - P (u-1) = _ at h
  rw [h]
  unfold gP
  ring

/-- The scaled transform in displays 4.23 and 4.24 is G at the reciprocal-scaled argument. -/
theorem scaled_transform_eq (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (∫ u in (0 : ℝ)..(2/x), Complex.exp (-z * (u : ℂ)) * (x*gP (u*x) : ℝ)) = Gc (z / (x : ℂ)) := by
  let f (v : ℝ) := Complex.exp (-(z / (x : ℂ)) * (v : ℂ)) * (gP v : ℂ)
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    _ = ∫ u in (0 : ℝ)..(2/x), (x : ℂ) * f (u*x) := by
      apply intervalIntegral.integral_congr
      intro u _
      unfold f
      push_cast
      rw [show -(z / (x : ℂ)) * ((u : ℂ) * (x : ℂ)) = -z * (u : ℂ) by field_simp [hx'] ]
      ring
    _ = x • (∫ u in (0 : ℝ)..(2/x), f (u*x)) := by
      rw [intervalIntegral.integral_const_mul, Complex.real_smul]
    _ = _ := by
      rw [intervalIntegral.smul_integral_comp_mul_right, zero_mul, div_mul_cancel₀ _ hx.ne']
      rfl

/-- The scaled kernel has the value printed in display 4.25 at zero. -/
theorem scaled_kernel_at_zero (x : ℝ) : x * gP (0*x) = 16*x/15 := by
  simp [gP]
  ring

/-- The transform at minus one has the value in display 4.25. -/
theorem Gc_neg_one : Gc (-1) = 8/5 := by
  have h := Gc_scaled_formula (-1)
  norm_num at h ⊢
  linear_combination h

end LeanLab.Pintz2018
