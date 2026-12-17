import LeanLab.Pintz2018.Certificates117Core
import LeanLab.Pintz2018.MiddleFrequencyInterpolation853

/-!
# Real transform estimates for Pintz 2018, display 6.28

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open MeasureTheory Set
open scoped Interval

noncomputable abbrev V (x t : ℝ) : ℝ :=
  (Gc ((x : ℂ) + (t : ℂ) * Complex.I)).re

noncomputable def expPrimitive (x u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, Real.exp (-x * v)

noncomputable def deflatedTransform (x t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2, gP u * expPrimitive x u * (V 0 t - (8 / 9) * Real.cos (t * u))

@[fun_prop] theorem continuous_expPrimitive (x : ℝ) : Continuous (expPrimitive x) :=
  intervalIntegral.continuous_primitive
    (fun a b => (show Continuous (fun v => Real.exp (-x * v)) by fun_prop).intervalIntegrable a b) 0

/-- The primitive cancels the real coordinate in the exponential difference. -/
theorem mul_expPrimitive (x u : ℝ) : x * expPrimitive x u = 1 - Real.exp (-x * u) := by
  rw [expPrimitive, ← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun v => x * Real.exp (-x * v)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => -Real.exp (-x * v)) (fun v _ => ?_) (hc.intervalIntegrable _ _)]
  · simp
    ring
  · convert ((((hasDerivAt_id v).const_mul (-x)).exp).neg) using 1
    · rfl
    · simp
      ring

/-- The real transform and the cosine integral agree at the imaginary axis. -/
theorem V_zero (t : ℝ) : V 0 t = ∫ u in (0 : ℝ)..2, gP u * Real.cos (t * u) := by
  simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using Gc_re_integral 0 t

/-- The real part of the transform is even in frequency. -/
theorem V_neg_frequency (x t : ℝ) : V x (-t) = V x t := by
  simp only [V, Gc_re_integral, neg_mul, Real.cos_neg]

/-- Factoring the vanishing real coordinate leaves the regularized cross product. -/
theorem mul_deflatedTransform (x t : ℝ) :
    x * deflatedTransform x t = (8 / 9) * V x t - GR x * V 0 t := by
  let A := V 0 t
  let M : ℝ := 8 / 9
  have h₁ : Continuous (fun u => gP u * A) := by unfold gP; fun_prop
  have h₂ : Continuous (fun u => M * (gP u * Real.cos (t * u))) := by unfold gP; fun_prop
  have h₃ : Continuous (fun u => A * (Real.exp (-x * u) * gP u)) := by unfold gP; fun_prop
  have h₄ : Continuous (fun u => M * (Real.exp (-x * u) * gP u * Real.cos (t * u))) := by
    unfold gP
    fun_prop
  rw [deflatedTransform, ← intervalIntegral.integral_const_mul]
  have hrew : (fun u : ℝ => x * (gP u * expPrimitive x u *
      (A - M * Real.cos (t * u)))) =
      fun u => (gP u * A - M * (gP u * Real.cos (t * u))) -
        (A * (Real.exp (-x * u) * gP u) - M * (Real.exp (-x * u) * gP u * Real.cos (t * u))) := by
    funext u
    rw [show x * (gP u * expPrimitive x u * (A - M * Real.cos (t * u))) =
      gP u * (x * expPrimitive x u) * (A - M * Real.cos (t * u)) by ring, mul_expPrimitive]
    ring
  change (∫ u in (0 : ℝ)..2, x * (gP u * expPrimitive x u *
      (A - M * Real.cos (t * u)))) = M * V x t - GR x * A
  have hf : IntervalIntegrable (fun u => gP u * A - M * (gP u * Real.cos (t*u))) volume 0 2 :=
    (h₁.sub h₂).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun u => A * (Real.exp (-x*u) * gP u) -
      M * (Real.exp (-x*u) * gP u * Real.cos (t*u))) volume 0 2 :=
    (h₃.sub h₄).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₃.intervalIntegrable _ _) (h₄.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    gP_integral, ← V_zero, ← Gc_re_integral]
  change M * A - M * A - (A * GR x - M * V x t) = _
  ring

/-- The real part of the transform derivative at a purely imaginary point. -/
theorem V_derivative_zero (t : ℝ) :
    (deriv Gc ((t : ℂ) * Complex.I)).re =
      ∫ u in (0 : ℝ)..2, -u * gP u * Real.cos (t * u) := by
  rw [(Gc_hasDerivAt_integral ((t : ℂ) * Complex.I)).deriv]
  have hc : Continuous (fun u : ℝ =>
      -(u : ℂ) * Complex.exp (-((t : ℂ) * Complex.I) * u) * (gP u : ℂ)) := by
    unfold gP
    fun_prop
  have hr := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (μ := volume)
    (a := 0) (b := 2) (hc.intervalIntegrable 0 2)
  refine hr.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro u _
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Real.cos_neg]
  ring

/-- The regularized cross product at zero is determined by the transform derivative. -/
theorem deflatedTransform_zero (t : ℝ) :
    deflatedTransform 0 t = (8 / 9) * (deriv Gc ((t : ℂ) * Complex.I)).re +
      (16 / 35) * V 0 t := by
  have hq (u : ℝ) : expPrimitive 0 u = u := by simp [expPrimitive]
  have hmass := GR_deriv_zero
  rw [(GR_hasDerivAt_integral 0).deriv] at hmass
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hmass
  rw [deflatedTransform, V_derivative_zero]
  simp_rw [hq]
  have hid : (fun u => gP u * u * (V 0 t - (8 / 9) * Real.cos (t * u))) =
      fun u => (8 / 9) * (-u * gP u * Real.cos (t * u)) - V 0 t * (-u * gP u) := by
    funext u
    ring
  rw [hid, intervalIntegral.integral_sub
    ((by unfold gP; fun_prop : Continuous (fun u => (8 / 9) * (-u * gP u *
      Real.cos (t * u)))).intervalIntegrable _ _)
    ((by unfold gP; fun_prop : Continuous (fun u => V 0 t * (-u * gP u))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmass]
  ring

end LeanLab.Pintz2018.MiddleFrequency853
