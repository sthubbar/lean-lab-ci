/-
FALSE landing for the leaf `near_sup357_integral_norm_sq357` of
`LeanLab.Linnik1951.SPLIT_near_sup357_local_variation357`.

The leaf has no integrability hypothesis on the squared norm of `g`. With
`g β = (β ^ (-1/2) : ℝ)` on `[0,1]` the left side is `2 ^ 2 = 4` while the
right side is `0`, because `1 / β` is not interval integrable on `[0,1]` and
Lean's interval integral of a non-integrable function is zero by convention.
The theorem below is the exact negation of the sealed leaf statement. It
reuses no sorry, no new definition and only the standard axioms.
-/
import LeanLab.Linnik1951.SPLIT_near_sup357_local_variation357

namespace LeanLab.Linnik1951

open MeasureTheory

/-- On the nonnegative reals the squared norm of `β ^ (-1/2)` read as a complex
number is `β⁻¹`. At zero both sides are zero by the Lean conventions. -/
private theorem norm_sq_rpow_neg_half357_z4m9 {β : ℝ} (hβ : 0 ≤ β) :
    ‖((β ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2 = β⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast,
    ← Real.rpow_mul hβ, ← Real.rpow_neg_one]
  norm_num

/-- The interval integral from zero to one of `β ^ (-1/2)` is `2`. -/
private theorem integral_rpow_neg_half357_z4m9 :
    ∫ β in (0 : ℝ)..1, ((β ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = 2 := by
  rw [intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- The interval integral from zero to one of the squared norm of `β ^ (-1/2)`
is zero in Lean because `1 / β` is not interval integrable across zero. -/
private theorem integral_norm_sq_rpow_neg_half357_z4m9 :
    ∫ β in (0 : ℝ)..1, ‖((β ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2 = 0 := by
  have hcongr : ∫ β in (0 : ℝ)..1, ‖((β ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)‖ ^ 2 =
      ∫ β in (0 : ℝ)..1, β⁻¹ := by
    refine intervalIntegral.integral_congr (fun β hβ => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hβ
    exact norm_sq_rpow_neg_half357_z4m9 hβ.1
  rw [hcongr]
  refine intervalIntegral.integral_undef (fun h => ?_)
  rcases intervalIntegrable_inv_iff.mp h with h01 | h0
  · exact zero_ne_one h01
  · exact h0 (Set.left_mem_uIcc)

/-- FALSE: the leaf `near_sup357_integral_norm_sq357` of
`SPLIT_near_sup357_local_variation357` is false as stated: `g β = β ^ (-1/2)`
and `α = 1` give `4 ≤ 0`. -/
theorem not_near_sup357_integral_norm_sq357 :
    ¬ (type_of% @near_sup357_integral_norm_sq357) := by
  intro h
  have h1 := h (fun β : ℝ => ((β ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) (α := 1) zero_le_one
  rw [integral_rpow_neg_half357_z4m9, integral_norm_sq_rpow_neg_half357_z4m9] at h1
  norm_num at h1

end LeanLab.Linnik1951
