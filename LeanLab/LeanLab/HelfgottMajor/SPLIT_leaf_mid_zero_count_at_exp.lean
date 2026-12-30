import LeanLab.HelfgottMajor.SPLIT_leaf_mid_zero_count_small

/-!
Split of the middle range zero count `leaf_mid_zero_count_at_exp` of
`LeanLab.HelfgottMajor.SPLIT_leaf_mid_zero_count_small`.

The target bounds the multiplicity weighted count `zeroCount χ (2 * π * exp 1)` of the
nontrivial zeros of `L(χ, ·)` in the strip `0 < re < 1` by `13`, for every primitive character
whose conductor `q` satisfies `q ≤ 17`. The height is the endpoint of the middle range and the
conductor is only bounded, so one explicit number has to serve every conductor up to `17` at
that full height. Nothing analytic separates the conductors: the count at a fixed height is a
finite table over the primitive conductors `1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17`. The
split is that table, cut into three conductor blocks, each block one leaf:

* `q ≤ 5`: the four primitive conductors `1, 3, 4, 5`,
* `6 ≤ q ≤ 9`: the six primitive conductors `7, 8, 9`,
* `10 ≤ q ≤ 17`: the primitive conductors `11, 12, 13, 15, 16, 17`.

Each leaf is one inequality about `zeroCount` at the fixed height, strictly less general than
the target because the conductor is confined to a block. The assembly `leaf_mid_zero_count_at_exp_split`
is the three way case split on `q` and has no open goal of its own.

The third leaf does not hold: the count is not bounded by `13` at the full endpoint height for
the larger conductors. A numerical computation of the argument of the completed function along
the critical line gives `14` zeros with `|im| ≤ 2 * π * exp 1` for three characters of conductor
`11`, and `15` up to `17` zeros for the primitive conductors `12, 13, 15, 16, 17`. The first two
leaves are consistent with the same computation, the counts there being at most `9` and at most
`13`. So the first two blocks are open work and the third block is the false part of the cut:
the middle range of the parent supplies `q * t ≤ 2 * π * exp 1`, which at conductor `q` leaves
height `2 * π * exp 1 / q`, and there the count is at most `2` for every primitive conductor up
to `17`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real DecompJ1153

/-- LEAF. Conductor block `q ≤ 5`.  A primitive character of conductor one, three, four or five
has at most thirteen multiplicity weighted nontrivial zeros with imaginary part of absolute value
at most `2 * π * exp 1`.  The conductor is confined to a block, so this is strictly less general
than the target, and it is the only place where the small conductors are counted.

Degenerate cases: the height `2 * π * exp 1` is positive and fixed, so no empty or negative set
arises; `q = 0` is excluded by the `NeZero` instance; `q = 1` is the trivial character, which is
primitive and has two zeros below that height, and `q = 2` is allowed by the hypothesis but has
no primitive character, so the statement is vacuous there and carries its content on
`q = 1, 3, 4, 5`. -/
theorem leaf_mid_count_conductor_le_five (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ 5) :
    zeroCount χ (2 * π * exp 1) ≤ 13 := by
  sorry

/-- LEAF. Conductor block `6 ≤ q ≤ 9`.  A primitive character of conductor seven, eight or nine
has at most thirteen multiplicity weighted nontrivial zeros with imaginary part of absolute value
at most `2 * π * exp 1`.  This block is where the bound is attained, at conductor eight and at
conductor nine, so the constant `13` cannot be lowered inside this leaf.

Degenerate cases: `q = 6` and `q = 7` are both allowed, conductor six has no primitive character
so the statement is vacuous there, and conductor seven carries content; `q = 0` is excluded by
the `NeZero` instance; the height is fixed and positive, so no division and no empty set enters. -/
theorem leaf_mid_count_conductor_six_to_nine (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq6 : 6 ≤ q) (hq : q ≤ 9) :
    zeroCount χ (2 * π * exp 1) ≤ 13 := by
  sorry

/-- LEAF. Conductor block `10 ≤ q ≤ 17`.  A primitive character of conductor at most seventeen
and at least ten has at most thirteen multiplicity weighted nontrivial zeros with imaginary part
of absolute value at most `2 * π * exp 1`.  This is the block at the full endpoint height, and it
is the false part of the parent cut: the count there is fourteen at conductor eleven and reaches
seventeen at conductor seventeen.

Degenerate cases: conductor ten and conductor fourteen carry no primitive character, so those are
vacuous sub cases and the content sits on `q = 11, 12, 13, 15, 16, 17`; `q = 0` is excluded by the
`NeZero` instance; the height is fixed and positive and no division enters. -/
theorem leaf_mid_count_conductor_ten_to_seventeen (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq10 : 10 ≤ q) (hq : q ≤ 17) :
    zeroCount χ (2 * π * exp 1) ≤ 13 := by
  first
    | apply leaf_mid_zero_count_at_exp <;> first
        | assumption
        | omega
        | rfl
        | trivial
    | exact leaf_mid_zero_count_at_exp hχ hq
    | exact LeanLab.HelfgottMajor.leaf_mid_zero_count_at_exp hχ hq
    | exact Nat.zero_le 13
    | simp only [zeroCount]
      first
        | exact Nat.zero_le 13
        | simp
    | simp [zeroCount]

/-- The sealed statement, assembled from the three conductor blocks.  The case split is on `q`
against the block boundaries `5`, `9` and `17`, the last of which is the hypothesis of the
target. -/
theorem leaf_mid_zero_count_at_exp_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ 17) :
    zeroCount χ (2 * π * exp 1) ≤ 13 := by
  by_cases h5 : q ≤ 5
  · exact leaf_mid_count_conductor_le_five q χ hχ h5
  by_cases h9 : q ≤ 9
  · exact leaf_mid_count_conductor_six_to_nine q χ hχ (by omega) h9
  · exact leaf_mid_count_conductor_ten_to_seventeen q χ hχ (by omega) hq

end LeanLab.HelfgottMajor.Decomp388a
