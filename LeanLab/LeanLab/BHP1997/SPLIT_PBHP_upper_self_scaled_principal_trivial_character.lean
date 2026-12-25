import Mathlib

/-!
PBHP unit U04. The target `upper_self_scaled_principal_trivial_character` states,
for all q m, `(1 : DirichletCharacter ℂ q) (m : ZMod q) = 1`. The trivial character
vanishes off the units, so q = 2, m = 0 gives 0 = 1. AI wrote this Lean code.
Goldbach is open.
-/

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U04_trivial_character_false :
    ¬ ∀ q m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
  intro h
  have h2 := h 2 0
  have hn : ¬ IsUnit ((((0 : ℕ)) : ZMod 2)) := by
    simp
  rw [MulChar.map_nonunit _ hn] at h2
  exact zero_ne_one h2

end LeanLab.BHP1997.PBHP
