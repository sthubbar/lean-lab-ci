/- Scratch check for FREE-nv-4 task11913 (delete before committing):

   `upper_self_scaled_principal_trivial_character` is FALSE as stated:
   the trivial Dirichlet character sends non-units to 0, hence
   (1 : DirichletCharacter ℂ 4) (2 : ZMod 4) = 0, not 1.
   This file verifies the counterexample in Lean; scratch only. -/

import Mathlib.NumberTheory.DirichletCharacter
import Mathlib.Complex.Basic

theorem scratch_t11913_counterexample : (1 : DirichletCharacter ℂ 4) (2 : ZMod 4) ≠ (1 : ℂ) := by
  have h₁ : ¬IsUnit (2 : ZMod 4) := by
    rw [ZMod.isUnit_iff_coprime]
    decide
  have h₂ : (1 : DirichletCharacter ℂ 4) (2 : ZMod 4) = 0 := by
    by_contra h
    have h₃ : (1 : DirichletCharacter ℂ 4) (2 : ZMod 4) ≠ 0 := h
    have h₄ : IsUnit (2 : ZMod 4) := by
      have h₅ : ((1 : DirichletCharacter ℂ 4) (2 : ZMod 4) : ℂ) ≠ 0 ↔ IsUnit (2 : ZMod 4) := by
        rw [MulChar.apply_ne_zero_iff]
      exact (h₅.mp h₃)
    exact h₁ h₄
  have h₃ : (0 : ℂ) ≠ (1 : ℂ) := by norm_num [Complex.ext_iff]
  intro h₄
  apply h₃
  rw [h₂] at h₄
  exact h₄
