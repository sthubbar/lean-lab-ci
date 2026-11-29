import Mathlib

/-! Integration of the bound on the two sides of the central arc in P0015 page 364.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

/-- An inverse square bound on both tails controls the error in completing a central arc. -/
theorem central_arc_error (f : ℝ → ℂ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (h : ∀ x : ℝ, 0 < |x| → |x| ≤ 1 / 2 → ‖f x‖ ≤ 1 / 4 * x ^ (-2 : ℤ))
    (r : ℝ) (hr : 0 < r) (hhalf : r ≤ 1 / 2) :
    ‖(∫ x in (-r)..r, f x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ 1 / 2 * r⁻¹ := by
  have tail (a b : ℝ) (hab : a ≤ b) (hz : (0 : ℝ) ∉ Set.uIcc a b)
      (hx : ∀ x ∈ Set.Ioc a b, 0 < |x| ∧ |x| ≤ 1 / 2) :
      ‖∫ x in a..b, f x‖ ≤ 1 / 4 * (a⁻¹ - b⁻¹) := by
    have hi : IntervalIntegrable (fun x : ℝ => 1 / 4 * x ^ (-2 : ℤ)) MeasureTheory.volume a b :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr hz)).const_mul _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun x hm => h x (hx x hm).1 (hx x hm).2) hi).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
    norm_num
    ring
  have left := tail (-(1 / 2)) (-r) (by linarith)
    (by rw [Set.uIcc_of_le (by linarith)]; intro hz; linarith [hz.2])
    (by intro x hx; rw [abs_of_neg (by linarith [hx.2])]; constructor <;> linarith [hx.1, hx.2])
  have right := tail r (1 / 2) hhalf
    (by rw [Set.uIcc_of_le hhalf]; intro hz; linarith [hz.1])
    (by intro x hx; rw [abs_of_pos (hr.trans hx.1)]; exact ⟨hr.trans hx.1, hx.2⟩)
  have hperiod : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), f x := by
    convert hp.intervalIntegral_add_eq 0 (-(1 / 2)) using 2 <;> norm_num
  have hi (a b : ℝ) := hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have split : (∫ x in (0 : ℝ)..1, f x) = (∫ x in (-(1 / 2) : ℝ)..(-r), f x) +
      (∫ x in (-r)..r, f x) + ∫ x in r..(1 / 2), f x := by
    rw [hperiod, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [split, show ∀ a b c : ℂ, b - (a + b + c) = -(a + c) by intros; ring, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add left right).trans ?_)
  rw [inv_neg, inv_neg]
  norm_num
  linarith

end LeanLab.ExceptionalSet.Task737
