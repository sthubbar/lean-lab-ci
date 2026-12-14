import LeanLab.HelfgottMajor.SPLIT_leaf_band_zero_count_at_top

/-!
# Split of `leaf_band_zero_count_at_top_level_one` (FREE-nv-2 task8956)

The target theorem states: for a natural `q` with `NeZero q`, a primitive Dirichlet
character `χ` modulo `q`, and `q = 1`, the multiplicity weighted zero count of
`L χ` up to height `2 * π * exp 1 * exp 1 / q` is at most `13`.

At `q = 1` the modulus is `1`, so the height is the full product
`2 * π * exp 1 * exp 1 = 46.4268…` and the only character is the principal one,
whose `L`-function is the Riemann zeta function.  The split decomposes the statement
into three steps: the height simplifies at `q = 1` (LEAF 1), the character at
modulus one is the trivial character (LEAF 2), and the zero count of the trivial
character at that height is at most `13` (LEAF 3).  The assembly chains them with
`subst`, `simpa` and `exact`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real DecompJ1153

/-- LEAF 1 of 3. The height at modulus one: dividing the product
`2 * π * exp 1 * exp 1` by `(1 : ℝ)` leaves it unchanged.  This is the first step
of the split, a pure arithmetic simplification of the height expression when `q = 1`. -/
theorem leaf_height_simplify_F8956 :
    2 * π * exp 1 * exp 1 / (1 : ℝ) = 2 * π * exp 1 * exp 1 := by
  sorry

/-- LEAF 2 of 3. The only Dirichlet character modulo `1` is the trivial character.
At modulus one there is exactly one character, so any `χ : DirichletCharacter ℂ 1`
equals `1`.  This is the second step of the split, identifying the character. -/
theorem leaf_char_eq_one_F8956 (χ : DirichletCharacter ℂ 1) : χ = 1 := by
  sorry

/-- LEAF 3 of 3. The zero count of the trivial character of modulus one at height
`2 * π * exp 1 * exp 1` is at most `13`.  This is the third step of the split, the
core numerical estimate for the principal character at the top of the band.
At `q = 1` the `L`-function is the Riemann zeta function and the height is
`46.4268…`. -/
theorem leaf_zero_count_bound_F8956 :
    zeroCount (1 : DirichletCharacter ℂ 1) (2 * π * exp 1 * exp 1) ≤ 13 := by
  sorry

/-- Assembly of `leaf_band_zero_count_at_top_level_one` from the three leaves.
Substituting `q = 1` reduces the height by LEAF 1 and the character by LEAF 2,
then LEAF 3 supplies the bound.  No sorry anywhere in the assembly. -/
theorem leaf_band_zero_count_at_top_level_one_F8956 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq1 : q = 1) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  subst hq1
  have hheight : 2 * π * exp 1 * exp 1 / (1 : ℝ) = 2 * π * exp 1 * exp 1 :=
    leaf_height_simplify_F8956
  have hχ1 : χ = (1 : DirichletCharacter ℂ 1) := leaf_char_eq_one_F8956 χ
  rw [hheight, hχ1]
  exact leaf_zero_count_bound_F8956

end LeanLab.HelfgottMajor.Decomp388a
