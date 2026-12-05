import LeanLab.HelfgottMajor.SPLIT_window_line_free_grid

/-!
# Split of the conductor 3 grid value leaf, FREE-nv-8 task6166

The target `line_grid_three` in `SPLIT_window_line_free_grid.lean` states that for a primitive
Dirichlet character `χ` modulo `3` and every grid index `k` with `1 + k/5 ≤ 2πe / 3`, the norm of
`L(1/2 + (1 + k/5) i, χ)` is at least `1/2`. This is a certified numerical grid bound over the
`24` points `k = 0, ..., 23`.

The split decomposes it into: the character enumeration step (the unique primitive character
modulo `3` takes value `-1` at `2`), the grid arithmetic step (the height bound forces `k ≤ 23`),
and the per-point numerical bound leaf for the `24` grid points of that one character.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_grid
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF. Character enumeration step of the split: a primitive Dirichlet character modulo `3` is
the unique nontrivial character, which takes the value `-1` at `2`. This reduces the universal
quantifier over `χ` to one concrete character. -/
theorem primitive_char_mod3_value_two (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) :
    χ 2 = -1 := by
  sorry

/-- LEAF. Grid arithmetic step of the split: if `1 + k/5 ≤ 2πe / 3` in the reals, then `k ≤ 23`,
because `2πe / 3 < 24/5`. This bounds the grid to the `24` points `k = 0, ..., 23`. -/
theorem grid_index_le_23_of_height (k : ℕ)
    (h : 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (3 : ℝ)) :
    k ≤ 23 := by
  sorry

/-- LEAF. Certified numerical evaluation step of the split: for the concrete primitive character
modulo `3` given by `χ 2 = -1` and each grid index `k ≤ 23`, the L-function norm at
`1/2 + (1 + k/5) i` is at least `1/2`. This is `24` certified evaluations of one `L`-function,
each strictly easier than the universal target because the character and the index range are
concrete. -/
theorem lfunction_mod3_grid_point_bound (χ : DirichletCharacter ℂ 3) (hχ2 : χ 2 = -1)
    (k : ℕ) (hk : k ≤ 23) :
    (1 / 2 : ℝ) ≤
      ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  sorry

/-- Assembly of the conductor 3 grid value split, FREE-nv-8 task6166. The statement of
`line_grid_three` character for character, proved from the three leaves with no gap of its own. -/
theorem line_grid_three_F6166 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  subst hq
  have hk23 : k ≤ 23 := grid_index_le_23_of_height k hk
  exact lfunction_mod3_grid_point_bound χ (primitive_char_mod3_value_two χ hχ) k hk23

end LeanLab.HelfgottMajor.B1129S3_grid
