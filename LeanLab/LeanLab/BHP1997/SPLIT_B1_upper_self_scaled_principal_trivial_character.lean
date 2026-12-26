/- Job B1 unit 4: proof of upper_self_scaled_principal_trivial_character. AI wrote the Lean code. -/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_conditions

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- The leaf `upper_self_scaled_principal_trivial_character` is false as stated: the trivial
Dirichlet character modulo 2 sends the non unit 0 to 0, not to 1. -/
theorem upper_self_scaled_principal_trivial_character_b1_false :
    ¬ ∀ q m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by
  intro h
  have h0 := h 2 0
  have hnu : ¬ IsUnit ((0 : ℕ) : ZMod 2) := by
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  rw [MulChar.map_nonunit _ hnu] at h0
  exact zero_ne_one h0

end LeanLab.BHP1997.Upper312Route
