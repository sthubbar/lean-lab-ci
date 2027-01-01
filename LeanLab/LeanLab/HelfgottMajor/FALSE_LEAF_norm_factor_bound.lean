import LeanLab.HelfgottMajor.DecompF8919

/-!
# Refutation of `DecompF8919.LEAF_norm_factor_bound`

Burst unit C-0199. The leaf asserts that `||s|| * ||s + 1|| / (s.re + 1) <= 3 / 2`
on the half-box `1/2 <= Re s < 1`, `0 < Im s <= 1`. It fails at `s = 9 / 10 + i`.
The in-file theorem `norm_factor_bound_false` checks this in Lean. This file
re-exports the refutation as a FALSE certificate and changes no existing statement.

No existing statement is changed and no sorry is used. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8919

/-- The sealed half-box factor bound by three halves is false at `s = 9 / 10 + i`. -/
theorem not_LEAF_norm_factor_bound :
    ¬ (type_of% @LEAF_norm_factor_bound) :=
  norm_factor_bound_false

end LeanLab.HelfgottMajor.DecompF8919
