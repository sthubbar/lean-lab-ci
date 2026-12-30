import LeanLab.ExceptionalSet.TwistedPhase745
import LeanLab.ExceptionalSet.Feed1122p2_S133_base
import LeanLab.PNTPort.LargeSieve.Basic

/-!
Burst burst-20261122, session S133, wave 13. Split of `leaf_high_j0_block_theorem2` of
`SPLIT_feed1122_leaf_high_j0_off_lattice_block_small.lean`, Theorem 2 of P0082 page 354 on the
non dyadic block `(3N/4, N]`.

The sub-interval sum is completed: for `(u, v]` inside `(N/2, N]`, the indicator of `(u, v]` is
expanded in the additive characters modulo `N`, so the sub-interval sum is at most `2 + log N`
times the largest twisted block sum `Σ_{N/2 < n ≤ N} e(α F(n) + β n)`. The proof now lives in the imported split,
`complete`, from orthogonality and the bound `1/(2‖θ‖)` for a geometric sum, which is
`PNTPort.LargeSieve.norm_geom_le`. The factor `2 + log N` is absorbed into
`exp((κ'/2) (log N)^(3 - 2γ))`, `log_absorb`, proved.

The input, `leaf_theorem2_twisted_S133base`, is Theorem 2 for the full block with a linear twist
`β n`. In the paper's proof, section 8 page 377, Theorem 2 comes from Karacuba's Lemma 10 applied
to `f(x) = α F(x)`; a linear term changes only the first derivative of `f`, and the derivative
conditions of Lemma 10 concern the derivatives of order `s` in a range far above `1`, so the same
proof applies to `α F(x) + β x`. This answers the S133 review QUESTION on the sub-interval form:
the strengthening is now isolated in the twist, with the completion proved.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- The split matches the parent statement exactly. -/
example : type_of% @leaf_high_j0_block_theorem2_split =
    type_of% @leaf_high_j0_block_theorem2 := rfl

#print axioms CompletionS133S133base.complete
#print axioms CompletionS133S133base.log_absorb

end LeanLab.ExceptionalSet.Decomp553b
