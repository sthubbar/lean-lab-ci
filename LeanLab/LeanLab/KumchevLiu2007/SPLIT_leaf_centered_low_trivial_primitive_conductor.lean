import LeanLab.KumchevLiu2007.SPLIT_leaf_centered_low

/-!
Split of the centered low trivial primitive conductor leaf into a level
positivity step, the conductor unfolding of primitivity, conductor invariance
under equality of characters, and the trivial conductor value at nonzero level.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Level positivity for the trivial primitive character: the argument
reduces conductor one to a nonzero level, so the level of a trivial primitive
character is nonzero. -/
theorem leaf_centered_low_level_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ = 1) (hχPrim : χ.IsPrimitive) : q ≠ 0 := by
  sorry

/-- LEAF. Conductor unfolding: primitivity of a character at level q states
that its conductor equals q. -/
theorem leaf_centered_low_conductor_eq_level {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχPrim : χ.IsPrimitive) : DirichletCharacter.conductor χ = q := by
  exact hχPrim

/-- LEAF. Conductor invariance under equality of characters: a character equal
to the trivial character of level q has the same conductor as that trivial
character. -/
theorem leaf_centered_low_conductor_eq_of_eq_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ = 1) :
    DirichletCharacter.conductor χ =
      DirichletCharacter.conductor (1 : DirichletCharacter ℂ q) := by
  rw [hχ]

/-- LEAF. Trivial conductor value: at a nonzero level the trivial character
has conductor one. -/
theorem leaf_centered_low_conductor_one_of_ne_zero {q : ℕ} [NeZero q] :
    DirichletCharacter.conductor (1 : DirichletCharacter ℂ q) = 1 := by
  exact DirichletCharacter.conductor_one

/-- Assembly of the trivial primitive conductor reduction from the level
positivity, conductor unfolding, conductor invariance and trivial conductor
leaves. -/
theorem leaf_centered_low_trivial_primitive_conductor_split {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ = 1) (hχPrim : χ.IsPrimitive) :
    q = 1 := by
  have hq0 : q ≠ 0 := leaf_centered_low_level_ne_zero χ hχ hχPrim
  have hne : NeZero q := ⟨hq0⟩
  have hlevel : DirichletCharacter.conductor χ = q :=
    leaf_centered_low_conductor_eq_level χ hχPrim
  have htransport : DirichletCharacter.conductor χ =
      DirichletCharacter.conductor (1 : DirichletCharacter ℂ q) :=
    leaf_centered_low_conductor_eq_of_eq_one χ hχ
  have hone : DirichletCharacter.conductor (1 : DirichletCharacter ℂ q) = 1 :=
    leaf_centered_low_conductor_one_of_ne_zero
  exact hlevel.symm.trans (htransport.trans hone)

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
