import Mathlib

/-!
KUML, opus wave. VERBATIM COPY refutation of
`leaf_centered_low_trivial_primitive_conductor` in
`KumchevLiu2007/SPLIT_leaf_centered_low.lean`.

The target closure is about 150 modules, so this file imports only Mathlib and
restates the target verbatim as the proposition `TargetStatement`. The leaf is
false as stated: the level `q` is any natural number, and at level zero the
trivial character is primitive in Mathlib, so the leaf would give `0 = 1`.
The same counterexample is already in
`FALSE_leaf_centered_low_trivial_primitive_conductor.lean`, which imports the
target; this copy builds against Mathlib alone.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.KUML.CenteredLowConductor

/-- Verbatim copy of the statement of
`LeanLab.KumchevLiu2007.BlockSplit628.Recut893.leaf_centered_low_trivial_primitive_conductor`. -/
def TargetStatement : Prop :=
  ∀ {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ = 1) (hχPrim : χ.IsPrimitive),
    q = 1

/-- The leaf is false: take the trivial character at level zero. -/
theorem not_target : ¬ TargetStatement := by
  intro h
  have h0 : (0 : ℕ) = 1 :=
    h (1 : DirichletCharacter ℂ 0) rfl DirichletCharacter.isPrimitive_one_level_zero
  exact absurd h0 (by norm_num)

#print axioms not_target

end LeanLab.KumchevLiu2007.KUML.CenteredLowConductor
