/-
`LEAF_numerator_bound_large_F6233` is false: it implies the unrestricted large frequency
bound refuted by `not_zero_mode_large_frequency902` at `X = 139`, `β = 1/2`, `Θ = 1/2`,
`ρ = 1/2 + (6383429 / 4) * I`. The same refutation appears in the target module as
`not_LEAF_numerator_bound_large_F6233_t11990`; this file isolates it as
`not_LEAF_numerator_bound_large_F6233` against `¬ (type_of% @LEAF_numerator_bound_large_F6233)`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.DecompF6233
import LeanLab.BhowmikGrimmelt2026.AbelLargeFrequency902

namespace LeanLab.BhowmikGrimmelt2026

/-- `LEAF_numerator_bound_large_F6233` is false: it implies the unrestricted large frequency
bound refuted by `not_zero_mode_large_frequency902` at `X = 139`, `β = 1/2`, `Θ = 1/2`,
`ρ = 1/2 + (6383429 / 4) * I`. -/
theorem not_LEAF_numerator_bound_large_F6233 :
    ¬ (type_of% @LEAF_numerator_bound_large_F6233) := by
  intro h
  refine not_zero_mode_large_frequency902 fun {Θ} hΘ1 {X} hX {ρ} hρ0 hρΘ {β} hβ => ?_
  have hρne : ρ ≠ 0 := by
    intro h0
    rw [h0] at hρ0
    simp at hρ0
  rw [LEAF_abel_form_F6233 hρne X β]
  have hnum := h hΘ1 hX hρ0 hρΘ hβ
  have hd : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hXr : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXσΘ : (X : ℝ) ^ ρ.re ≤ (X : ℝ) ^ Θ :=
    Real.rpow_le_rpow_of_exponent_le hXr hρΘ
  have hs : (0 : ℝ) ≤ Real.sqrt (|β| * (X : ℝ)) := Real.sqrt_nonneg _
  have hstep : (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) ≤
      8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_right hXσΘ hs
    calc (8 : ℝ) * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))
        = 8 * ((X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))) := by ring
      _ ≤ 8 * ((X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) := by ring
  calc ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖
      = ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ / ‖ρ‖ :=
        norm_div _ _
    _ ≤ 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hnum hd.le
    _ ≤ 8 * (X : ℝ) ^ Θ * Real.sqrt (|β| * (X : ℝ)) / ‖ρ‖ :=
        div_le_div_of_nonneg_right hstep hd.le
    _ = 8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by ring

end LeanLab.BhowmikGrimmelt2026
