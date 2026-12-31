import LeanLab.HelfgottMajor.DecompF8919

/-!
# Refutation of `DecompF8919.LEAF_remainder_bound_q7`

Burst unit C-0199. The leaf bounds the Euler Maclaurin remainder for conductor
seven by `3 / 2 / 12` times the explicit sum. It fails for the quadratic
character modulo seven at `s = 9 / 10 + i`. The in-file theorem
`remainder_bound_q7_false` checks this in Lean, reducing it to the same
norm-factor witness. This file re-exports the refutation as a FALSE certificate
and changes no existing statement.

No existing statement is changed and no sorry is used. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8919

/-- The sealed three-halves remainder bound for conductor seven is false for the
quadratic character modulo seven at `s = 9 / 10 + i`. -/
theorem not_LEAF_remainder_bound_q7 :
    ¬ (type_of% @LEAF_remainder_bound_q7) :=
  remainder_bound_q7_false

end LeanLab.HelfgottMajor.DecompF8919
