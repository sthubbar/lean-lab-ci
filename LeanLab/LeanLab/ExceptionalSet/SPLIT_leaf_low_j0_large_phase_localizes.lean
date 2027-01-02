import LeanLab.ExceptionalSet.SPLIT_leaf_inner_low_j0

/-!
RETIRED SPLIT of `Decomp553a.leaf_low_j0_large_phase_localizes`, 2027-01-01.

The parent, in `SPLIT_leaf_inner_low_j0`, is proved there and is unchanged.
This file used to derive it from `leaf_low_j0_off_lattice_block_small`, which bounded the
assigned lower block phase off the half integer strips by `N E ^ (-(5 / 6))` at every `N`,
every `δ > 0` and every `κ > 0`, with no threshold in `N` and no cap on `κ`. That leaf is
FALSE: `leaf_low_j0_off_lattice_block_small_false` in
`FALSE_leaf_low_j0_off_lattice_block_small.lean` negates it at `γ = 5 / 4`, `N = 6`. A second
witness is `γ = 11 / 10`, `δ = 1 / 100`, `κ = 1`, `N = 10 ^ 6`. P0082 Lemma 9, page 368, is an
estimate for large `N`. With the quantifiers of the parent the leaf is the contrapositive of
the parent, up to the index bound below, so there is no smaller step to restate. The leaf and the assembly
`leaf_low_j0_large_phase_localizes_split` are removed.

Kept and proved: `leaf_low_j0_strip_index_bounded`, the bound `|h| ≤ E ^ (3 / 4)` for the
index of a strip met by a difference of two points of the truncated window.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553a

open Real Finset MeasureTheory Set Filter Topology
open LeanLab.ExceptionalSet.U1539 (Sp eC nu calE majorArcs)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a

/-- PROVED. Was step 2 of the retired split, the strip index is bounded. Two points of the truncated minor
window differ by at most `2 E ^ (2 / 3)`, the radius `X ^ (δ - 1)` is at most one
when `δ ≤ 1`, and `4 E ^ (2 / 3) + 2 ≤ E ^ (3 / 4)`; hence an integer `h` with
`|(b - a) - h / 2| ≤ X ^ (δ - 1)` satisfies `|h| ≤ E ^ (3 / 4)`. This is one
inequality between real numbers, with no block phase and no sum in it. -/
theorem leaf_low_j0_strip_index_bounded (γ δ κ : ℝ) (N : ℕ) (a b : ℝ) (h : ℤ)
    (h1 : 1 < γ) (h2 : γ < 3 / 2) (hδ1 : δ ≤ 1) (hκ : 0 < κ)
    (ha : a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N))
    (hb : b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N))
    (hheight : 4 * calE γ κ N ^ (2 / 3 : ℝ) + 2 ≤ calE γ κ N ^ (3 / 4 : ℝ))
    (hh : |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ (δ - 1)) :
    (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) := by
  have hX1 : 1 ≤ F γ N := by
    unfold LeanLab.ExceptionalSet.BrudernPerelli1998.F
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg N) γ)
  have hE0 : 0 < calE γ κ N := Real.exp_pos _
  have haI : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ a ∧ a ≤ calE γ κ N ^ (2 / 3 : ℝ) := ha.2
  have hbI : -(calE γ κ N ^ (2 / 3 : ℝ)) ≤ b ∧ b ≤ calE γ κ N ^ (2 / 3 : ℝ) := hb.2
  have hab : |b - a| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [haI.1, haI.2, hbI.1, hbI.2]
  have hrad : F γ N ^ (δ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hhab := abs_le.mp hab
  have hhh := abs_le.mp hh
  have hhalf : |((h : ℝ) / 2)| ≤ 2 * calE γ κ N ^ (2 / 3 : ℝ) + 1 := by
    rw [abs_le]
    constructor <;> linarith [hhab.1, hhab.2, hhh.1, hhh.2, hrad]
  have hhalf' := abs_le.mp hhalf
  rw [abs_le]
  constructor <;> linarith [hhalf'.1, hhalf'.2, hheight]

end LeanLab.ExceptionalSet.Decomp553a
