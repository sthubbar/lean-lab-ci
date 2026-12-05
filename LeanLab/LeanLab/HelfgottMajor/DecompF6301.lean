import LeanLab.HelfgottMajor.DecompF5996

/-!
# Split for thirteen_finite_lower_F5996 (FREE-nv-13 task6301)

The target theorem `thirteen_finite_lower_F5996` states that for every primitive Dirichlet
character modulo 13 and every grid point `k < 92`, the norm of the finite approximation
is at least 3/250. This split breaks the universal statement into leaf lemmas: the grid
range leaf, the enumeration of the twelve primitive characters, and the finite numerical
lower bound over all twelve characters and all ninety-two grid points.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
open MeasureTheory Filter Topology HurwitzZeta
open DirichletCharacter

/-- LEAF Grid points: the ninety-two lower grid heights `t_k = (2k+1)*19/4000` all lie
in the open unit interval, so the trapezoidal error bound `thirteen_progression_error_F5996`
applies to each residue class. -/
theorem thirteen_grid_in_unit_F6301 (k : ℕ) (hk : k < 92) :
    0 < (2 * (k : ℝ) + 1) * (19 / 4000) ∧ (2 * (k : ℝ) + 1) * (19 / 4000) < 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk91 : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  constructor <;> nlinarith

/-- LEAF Primitive characters: there are exactly twelve primitive Dirichlet characters
modulo 13, and every primitive character appears in an explicit list of twelve. -/
theorem twelve_primitive_chars_F6301 :
    ∃ (charList : List (DirichletCharacter ℂ 13)),
      (∀ χ ∈ charList, χ.IsPrimitive) ∧
      charList.length = 12 ∧
      (∀ (χ : DirichletCharacter ℂ 13), χ.IsPrimitive → χ ∈ charList) := by sorry

/-- LEAF Finite numerical bound: for each of the twelve primitive characters modulo 13
in the enumerating list, the norm of the finite approximation at every one of the
ninety-two lower grid points is at least 3/250. This is the core numerical verification. -/
theorem twelve_chars_lower_F6301 :
    ∃ (reps : List (DirichletCharacter ℂ 13)),
      (∀ χ ∈ reps, χ.IsPrimitive) ∧
      reps.length = 12 ∧
      (∀ (χ : DirichletCharacter ℂ 13), χ.IsPrimitive → χ ∈ reps) ∧
      (∀ χ ∈ reps, ∀ (k : ℕ), k < 92 → (3 / 250 : ℝ) ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖) := by sorry

/-- Assembly: the finite conductor thirteen lower bound follows from the twelve character
bound. Every primitive character modulo 13 is in the enumerating list, and the bound holds
for every listed character at every grid point. -/
theorem thirteen_finite_lower_F5996_F6301 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    3 / 250 ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  obtain ⟨reps, _hreps_prim, _hreps_len, hreps_cover, hreps_bound⟩ := twelve_chars_lower_F6301
  exact hreps_bound χ (hreps_cover χ hχ) k hk

end LeanLab.HelfgottMajor.B1129S3_czh
