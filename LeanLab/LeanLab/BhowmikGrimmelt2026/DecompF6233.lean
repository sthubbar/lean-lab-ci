/-
Split of `zero_mode_large_frequency508_F1255`. The large frequency regime `1 ≤ |β| X`
adds a square-root frequency factor. Each LEAF carries one open input; the assembly
`zero_mode_large_frequency508_F1255_F6233` restates the sealed estimate and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.DecompF1255

namespace LeanLab.BhowmikGrimmelt2026

/-- LEAF: The Abel form identity for the zero mode expression. -/
theorem LEAF_abel_form_F6233 {ρ : ℂ} (hρ : ρ ≠ 0) (X : ℕ) (β : ℝ) :
    (X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      ((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ := by
  sorry

/-- LEAF: The norm of the sum ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)
is bounded by X * X ^ ρ.re. -/
theorem LEAF_sum_norm_bound_F6233 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤ (X : ℝ) * (X : ℝ) ^ ρ.re := by
  sorry

/-- LEAF: The norm of the first term ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β)‖ = X ^ ρ.re. -/
theorem LEAF_first_term_norm_F6233 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β)‖ = (X : ℝ) ^ ρ.re := by
  sorry

/-- LEAF: The norm of the phase difference ‖ee β - 1‖ ≤ 2 * Real.pi * |β|. -/
theorem LEAF_phase_diff_bound_F6233 (β : ℝ) :
    ‖ee β - 1‖ ≤ 2 * Real.pi * |β| := by
  sorry

/-- LEAF: Combined numerator bound for large frequency. The norm of
(X : ℂ) ^ ρ * ee ((X : ℝ) * β) - (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)
is at most 8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * X). -/
theorem LEAF_numerator_bound_large_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤
      8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ)) := by
  sorry

/-- LEAF: The final bound after dividing by ‖ρ‖ and using X ^ ρ.re ≤ X ^ Θ. -/
theorem LEAF_final_bound_large_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) (hρne : ρ ≠ 0) :
    ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  sorry

/-- Assembly theorem: restates `zero_mode_large_frequency508_F1255` with no sorry. -/
theorem zero_mode_large_frequency508_F1255_F6233 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have h₁ : (X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
      ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
        (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)) =
      ((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
        (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ := by
    apply LEAF_abel_form_F6233 hρne X β
  rw [h₁]
  have h₂ : ‖((X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
      (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)) / ρ‖ ≤
    8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
    apply LEAF_final_bound_large_F6233 hΘ1 hX hρ0 hρΘ hβ hρne
  exact h₂

end LeanLab.BhowmikGrimmelt2026