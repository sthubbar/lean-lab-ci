/-
Split of `zero_mode_large_frequency508` of `SPLIT_oscillatory_zero_modes508` into LEAF
lemmas and a proved assembly.

The single retained zero mode is bounded in the large frequency regime `1 ≤ |β| X`.
Each LEAF carries one open input; the assembly
`zero_mode_large_frequency508_F6238` restates the sealed estimate and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_oscillatory_zero_modes508

namespace LeanLab.BhowmikGrimmelt2026

/-- LEAF: the norm of the endpoint term `(X:ℂ)^ρ / ρ * ee(X*β)` equals `X^ρ.re / ‖ρ‖`. -/
theorem leaf_norm_endpoint_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β)‖ = (X : ℝ) ^ ρ.re / ‖ρ‖ := by
  sorry

/-- LEAF: each phase increment `ee((n+1)β) - ee(nβ)` has norm at most `2π|β|`. -/
theorem leaf_phase_increment_F6238 (n : ℕ) (β : ℝ) :
    ‖ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  sorry

/-- LEAF: each summand `n^ρ/ρ * (ee((n+1)β) - ee(nβ))` has norm at most
`X^ρ.re / ‖ρ‖ * (2π|β|)` for `n < X`. -/
theorem leaf_term_bound_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) {X : ℕ} (hX : 1 ≤ X)
    (n : ℕ) (hn : n ∈ Finset.range X) (β : ℝ) :
    ‖(n : ℂ) ^ ρ / ρ * (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      (X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|) := by
  sorry

/-- LEAF: the norm of the full sum is at most `X * (X^ρ.re / ‖ρ‖ * (2π|β|))`. -/
theorem leaf_sum_bound_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) {X : ℕ} (hX : 1 ≤ X) (β : ℝ) :
    ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
      (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) := by
  sorry

/-- LEAF: the key final inequality. Under `1 ≤ |β|X` and `ρ.re ≤ Θ`, the combined
bound `X^ρ.re/‖ρ‖ + X * (X^ρ.re/‖ρ‖ * (2π|β|))` is at most
`8 * X^Θ / ‖ρ‖ * √(|β|X)`. -/
theorem leaf_final_inequality_F6238 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    (X : ℝ) ^ ρ.re / ‖ρ‖ + (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  sorry

/-- The sealed sharp oscillatory zero mode estimate for the large frequency regime,
assembled from the LEAF steps. -/
theorem zero_mode_large_frequency508_F6238 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  have hnorm := leaf_norm_endpoint_F6238 hρ0 X β
  have hstep := leaf_phase_increment_F6238
  have hsum := leaf_sum_bound_F6238 hρ0 hX β
  have hfinal := leaf_final_inequality_F6238 hΘ1 hX hρ0 hρΘ hβ
  refine (norm_sub_le _ _).trans ?_
  calc ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β)‖ +
        ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖
      = (X : ℝ) ^ ρ.re / ‖ρ‖ +
        ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ := by
        rw [hnorm]
    _ ≤ (X : ℝ) ^ ρ.re / ‖ρ‖ +
        (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) :=
        add_le_add (le_refl _) hsum
    _ ≤ 8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := hfinal

end LeanLab.BhowmikGrimmelt2026
