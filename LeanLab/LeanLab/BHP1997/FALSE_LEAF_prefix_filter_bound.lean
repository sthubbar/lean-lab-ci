/-
FALSE leaf of BHP1997/DecompF9781.

LEAF_prefix_filter_bound asserts that the norm of a prefix-filtered coefficient sum,
twisted by a nonprincipal character, is at most the norm of the full sum over the
right interval. The witness already lives on main in
BHP1997/PrefixFilterCounterexample860.lean: with

  epsilon := 1 / 10 ^ 9,  theta := 11 / 20 + epsilon,  x := 16 ^ theta⁻¹,

to have x ^ theta = 16 so that the right interval is Ioc 16 32, take a
nonprincipal character mod 3 with chi 19 = 1 and chi 29 = -1 and take lam to be 1
everywhere except lam x k = (R k)⁻¹ for k ∈ {19, 29}, where R k is the raw weight.
The twisted sum over the prefix k ≤ 24 has norm 1 while the full sum has norm 0.

With the cited Theorem 4 and Lemma 9, which the tree realizes as
LeanLab.BHP1997.DecompC165b.section3_mean_values and
LeanLab.BHP1997.DecompC165a.lemma9, the stated inequality fails, so the leaf is
FALSE as stated. The rate is not the problem: the comparison itself is impossible.

This file adds no definition and changes no existing file.
-/
import LeanLab.BHP1997.DecompF9781
import LeanLab.BHP1997.PrefixFilterCounterexample860
import LeanLab.BHP1997.DecompC165a
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.DecompC165d

/-- LEAF: the prefix comparison is false. The witness is the lam supported at 19 and
29 with cancelling twisted coefficients; the instance computation and the refutation
are in PrefixFilterCounterexample860.lean, and the two cited inputs are realized by
DecompC165b.section3_mean_values and DecompC165a.lemma9. -/
theorem not_LEAF_prefix_filter_bound : ¬ (type_of% @LEAF_prefix_filter_bound) :=
  upper_prefix_filter_bound_refuted
    LeanLab.BHP1997.DecompC165b.section3_mean_values
    LeanLab.BHP1997.DecompC165a.lemma9

end LeanLab.BHP1997.DecompC165d
