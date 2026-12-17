import Mathlib

/-!
# Interpolation estimates for Pintz 2018, display 6.28

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open MeasureTheory Set
open scoped Interval

/-- An upper bound on the second derivative controls the error of chord interpolation. -/
theorem chord_le_of_second_deriv {f f' f'' : ℝ → ℝ} {l r c w : ℝ} (hlr : l ≤ r)
    (hw : w ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt f (f' x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Icc l r, f'' x ≤ c) :
    (1 - w) * f l + w * f r ≤ f ((1 - w) * l + w * r) + c * (r - l)^2 / 8 := by
  let F := fun x => c / 2 * x^2 - f x
  let F' := fun x => c * x - f' x
  have hf₁ (x) (hx : x ∈ Icc l r) : HasDerivAt F (F' x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (c / 2)).sub (h₁ x hx) using 1
    · rfl
    · simp [F']
      ring
  have hf₂ (x) (hx : x ∈ Icc l r) : HasDerivAt F' (c - f'' x) x := by
    convert ((hasDerivAt_id x).const_mul c).sub (h₂ x hx) using 1
    · rfl
    · simp
  have hconv : ConvexOn ℝ (Icc l r) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (hf₁ x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf₁ x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hf₂ x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hbound x (interior_subset hx)))
  have hmix := hconv.2 (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
    (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel 1 w)
  simp only [F, smul_eq_mul] at hmix
  have hwprod : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have hquad : (1 - w) * l^2 + w * r^2 - ((1 - w) * l + w * r)^2 ≤
      (r - l)^2 / 4 := by
    calc
      _ = w * (1 - w) * (r - l)^2 := by ring
      _ ≤ (1 / 4) * (r - l)^2 := mul_le_mul_of_nonneg_right hwprod (sq_nonneg _)
      _ = _ := by ring
  have hscaled := mul_le_mul_of_nonneg_left hquad (show 0 ≤ c / 2 by positivity)
  linarith

/-- Pointwise chord inequalities integrate with the integral of their pointwise loss. -/
theorem interval_chord_le {a b w : ℝ} {f₀ f₁ f d : ℝ → ℝ} (hab : a ≤ b)
    (h₀ : IntervalIntegrable f₀ volume a b) (h₁ : IntervalIntegrable f₁ volume a b)
    (hf : IntervalIntegrable f volume a b) (hd : IntervalIntegrable d volume a b)
    (h : ∀ x ∈ Icc a b, (1 - w) * f₀ x + w * f₁ x ≤ f x + d x) :
    (1 - w) * (∫ x in a..b, f₀ x) + w * (∫ x in a..b, f₁ x) ≤
      (∫ x in a..b, f x) + (∫ x in a..b, d x) := by
  have hint := intervalIntegral.integral_mono_on hab
    ((h₀.const_mul (1 - w)).add (h₁.const_mul w)) (hf.add hd) h
  rw [intervalIntegral.integral_add (h₀.const_mul _) (h₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hf hd] at hint
  exact hint

end LeanLab.Pintz2018.MiddleFrequency853
