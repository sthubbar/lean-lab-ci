import LeanLab.KumchevLiu2007.SPLIT_leaf_centered_low

/-!
FALSE LAND: the leaf `leaf_centered_low_trivial_primitive_conductor` of
`KumchevLiu2007/SPLIT_leaf_centered_low.lean` is false as stated because the
level `q` is an arbitrary natural number and is not required to be nonzero.
At level `q = 0`, the trivial character is primitive in Mathlib
(`DirichletCharacter.isPrimitive_one_level_zero`), so the leaf would force
`0 = 1`.  The statement of the leaf is not changed.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

/-- Counterexample: at level zero the trivial Dirichlet character is primitive
but its level is zero rather than one. -/
theorem not_leaf_centered_low_trivial_primitive_conductor :
    ¬ (type_of% @leaf_centered_low_trivial_primitive_conductor) := by
  intro h
  have h0 : (0 : ℕ) = 1 := h (1 : DirichletCharacter ℂ 0) rfl
    DirichletCharacter.isPrimitive_one_level_zero
  exact absurd h0 (by norm_num)

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
