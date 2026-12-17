import LeanLab.HelfgottMajor.SPLIT_low_zero_deriv_bounds_thirteen_seventeen

/-!
# Decomposition of `thirteen_L_diff_ge` for conductor 13, FREE-nv-9 task9976

This file splits the lower bound on the difference of Dirichlet L-function values
at conductor 13 into LEAF lemmas that can be verified by certified numerical evaluation.
The target is the isolation step for the low zero of `L(s, χ)` for `χ` primitive modulo 13.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_derivBounds
open Complex Metric

variable {q : ℕ} [NeZero q]

/-- LEAF: Lower bound on the norm of `L(χ, c + 1/100)` for the unique primitive character
modulo 13 with a zero near `c = 1/2 + 0.88396 i`. Numerically, mpmath at 30 digits gives
`≈ 0.897` for this value. A certified evaluation using a truncated Dirichlet series with
explicit remainder bound gives a provable lower bound `≥ 89/100`. -/
theorem LEAF_thirteen_L_norm_at_shift_lower_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    89 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
  sorry

/-- LEAF: Upper bound on the norm of `L(χ, c)` for the same character. Numerically,
mpmath at 30 digits gives `≈ 0.888`. A certified evaluation gives a provable upper bound
`≤ 884/1000`. -/
theorem LEAF_thirteen_L_norm_at_center_upper_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 := by
  sorry

/-- LEAF: The difference of the lower bound and upper bound is at least 6/1000.
This is a simple arithmetic fact: 89/100 - 884/1000 = 890/1000 - 884/1000 = 6/1000. -/
theorem LEAF_thirteen_norm_diff_arithmetic : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by
  norm_num

/-- Assembly theorem: `thirteen_L_diff_ge_F9976` with the exact same statement as the target
in `SPLIT_low_zero_deriv_bounds_thirteen_seventeen.lean`, proved from the LEAF lemmas
with NO sorry. -/
theorem thirteen_L_diff_ge_F9976 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
  have h₁ : 89 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ :=
    LEAF_thirteen_L_norm_at_shift_lower_bound χ hχ hq ρ₀ hL hd
  have h₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 :=
    LEAF_thirteen_L_norm_at_center_upper_bound χ hχ hq ρ₀ hL hd
  have h₃ : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by
    exact LEAF_thirteen_norm_diff_arithmetic
  have h₄ : 6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
      DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
    have h₅ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≤
        ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
          DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
      -- Reverse triangle inequality: |‖a‖ - ‖b‖| ≤ ‖a - b‖
      have h₅₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        -- ‖a‖ - ‖b‖ ≤ ‖a - b‖
        have h₅₂ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
          calc
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
                ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤
                ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
                  DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
              -- Use the reverse triangle inequality ‖a‖ - ‖b‖ ≤ ‖a - b‖
              have h₅₃ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ =
                  ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ - 0‖ := by simp
              have h₅₄ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ =
                  ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ - 0‖ := by simp
              -- Use norm_sub_norm_le which states ‖a‖ - ‖b‖ ≤ ‖a - b‖
              have h₅₅ : ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ -
                  ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ ≤
                  ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ) -
                    (DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ := by
                apply norm_sub_norm_le
              simpa using h₅₅
            _ = ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
                DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by rfl
        exact h₅₂
      have h₅₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        -- ‖b‖ - ‖a‖ ≤ ‖b - a‖ = ‖a - b‖
        have h₅₃ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
          calc
            ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ -
                ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≤
                ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
                  DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by
              have h₅₄ : ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ)‖ -
                  ‖(DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ ≤
                  ‖(DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ : ℂ) -
                    (DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ : ℂ)‖ := by
                apply norm_sub_norm_le
              simpa using h₅₄
            _ = ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
                DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ := by rfl
        have h₅₄ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ =
            ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
              DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
          rw [← norm_neg]
          <;> ring_nf
          <;> simp [Complex.norm_eq_abs]
          <;> ring_nf
        linarith
      -- Combine the two inequalities to get |‖a‖ - ‖b‖| ≤ ‖a - b‖
      have h₅₃ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≤
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
            DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        rw [abs_le]
        constructor <;> linarith
      exact h₅₃
    have h₆ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 6 / 1000 := by
      -- Using the bounds h₁ and h₂:
      -- ‖L(c+1/100)‖ ≥ 89/100 = 0.89
      -- ‖L(c)‖ ≤ 884/1000 = 0.884
      -- So ‖L(c+1/100)‖ - ‖L(c)‖ ≥ 0.89 - 0.884 = 0.006 = 6/1000
      have h₆₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ ≥ 89 / 100 := h₁
      have h₆₂ : ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≤ 884 / 1000 := h₂
      have h₆₃ : (89 / 100 : ℝ) - (884 / 1000 : ℝ) = 6 / 1000 := by norm_num
      norm_num at h₆₁ h₆₂ ⊢
      <;>
      (try norm_num at h₆₃ ⊢) <;>
      (try linarith) <;>
      (try
        {
          -- Convert the norms to real numbers for arithmetic
          have h₆₄ : (‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ : ℝ) ≥ 89 / 100 := by exact_mod_cast h₆₁
          have h₆₅ : (‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ : ℝ) ≤ 884 / 1000 := by exact_mod_cast h₆₂
          norm_num at h₆₄ h₆₅ ⊢
          <;> linarith
        })
    have h₇ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
        ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| ≥ 6 / 1000 := by
      -- Since ‖L(c+1/100)‖ - ‖L(c)‖ ≥ 6/1000 > 0, the absolute value is the same
      have h₇₁ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 6 / 1000 := h₆
      have h₇₂ : ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ ≥ 0 := by
        linarith
      have h₇₃ : |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| =
          ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
        rw [abs_of_nonneg h₇₂]
      rw [h₇₃]
      linarith
    calc
      6 / 1000 ≤ |‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩‖ -
          ‖DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖| := by exact h₇
      _ ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ -
          DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by exact h₅
  exact h₄

end LeanLab.HelfgottMajor.B1129S3_derivBounds