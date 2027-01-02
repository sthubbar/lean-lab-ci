import LeanLab.HelfgottArcs.Decomp119LeavesI1

namespace LeanLab.HelfgottArcs.Decomp119LeavesI1
open LeanLab.HelfgottArcs.Decomp119

/-- LEAF: the parameter choice step. There exist a positive denominator q' at most
x^(2/3)/(500 sqrt 6) and a real shift delta' satisfying the case alternative of the target.
This is only the existence of an admissible pair and asserts nothing about the norm of I₁. -/
theorem admissible_pair_exists (x : ℝ) (hx : 2.16e20 ≤ x) :
    ∃ q' : ℕ, ∃ δ' : ℝ, 1 ≤ q' ∧
      (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) ∧
      (x ^ ((1 : ℝ) / 3) / 6 < q' ∨
        (8 < |δ'| ∧ 8 * (x ^ ((1 : ℝ) / 3) / 6) < |δ'| * q')) := by
  obtain ⟨h1, h2, h3⟩ := witness_k7q2 x hx
  exact ⟨⌊x ^ ((1 : ℝ) / 3) / 6⌋₊ + 1, (1 / 2 : ℝ), h1, h2, Or.inl h3⟩

/-! ### Retired leaves

The two norm estimates `typeI_eq52_case_a` and `typeI_eq52_case_b` were removed on 2027-01-01.
They bounded `‖I₁ α x‖` by a quantity in `q'` and `δ'` with no hypothesis tying `α` to `q'` and
`δ'`. Page 70 of P0013 has `2α = a'/q' + δ'/x` with `a'` and `q'` coprime. Without it both fail
at `x = 2.16e20`, `α = 0`: the left side is about `x` and the right side is about `8.8e13`, for
case a with `q' = 1000001`, `δ' = 0` and for case b with `q' = 1`, `δ' = 10 ^ 100`. This was
checked by computation and is not a Lean proof. The parent `typeI₁_eq52` is proved in
Decomp119LeavesI1.lean by another route, so no replacement leaf is needed. -/

/-- The statement of the parent, now from its own proof. No leaf is used. -/
theorem typeI__eq52_split : type_of% @typeI₁_eq52 := typeI₁_eq52

end LeanLab.HelfgottArcs.Decomp119LeavesI1

#print axioms LeanLab.HelfgottArcs.Decomp119LeavesI1.typeI__eq52_split
