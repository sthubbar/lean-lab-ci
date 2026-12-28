import LeanLab.KumchevLiu2007.SPLIT_leaf_centered_low_trivial_primitive_conductor

/-!
FALSE LAND: the leaf `leaf_centered_low_level_ne_zero` of
`KumchevLiu2007/SPLIT_leaf_centered_low_trivial_primitive_conductor.lean` is
false as stated because the level `q` is an arbitrary natural number and is
not required to be nonzero. At level `q = 0`, the trivial character is
primitive in Mathlib (`DirichletCharacter.isPrimitive_one_level_zero`), so
the leaf would force `0 ≠ 0`. The statement of the leaf is not changed.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

/-- Counterexample: at level zero the trivial Dirichlet character is primitive
yet its level is zero. -/
theorem not_leaf_centered_low_level_ne_zero :
    ¬ (type_of% @leaf_centered_low_level_ne_zero) := by
  intro h
  exact h (1 : DirichletCharacter ℂ 0) rfl
    DirichletCharacter.isPrimitive_one_level_zero rfl

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
