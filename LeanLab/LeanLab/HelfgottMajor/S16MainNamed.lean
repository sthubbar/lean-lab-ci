import LeanLab.HelfgottMajor.MainAssembly123
import LeanLab.HelfgottMajor.Prep1121A33Reduce
import LeanLab.HelfgottMajor.Lemma41Frontier1122
import LeanLab.HelfgottMajor.S16PVTailWire

/-!
Route burst S16, FABLE RESET BURST fable-20261129, tag frontier-named.
P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Theorem 1.1, page 3, proof
on pages 56 and 57, as an implication with NO sorry in its closure.

`MainAssembly123.theorem_1_1_of_named` takes five arguments: the named hypotheses HelfgottA33,
PolyaVinogradov420 and BookZeroCount, and the two open steps `htl`, the bound half of P0014
Lemma 4.5, and `h41`, the corrected Lemma 4.1. Three of the five are PROVED on main by now:
- HelfgottA33, P0014 page 67 display A.33, by `Prep1121A33Reduce.helfgottA33_holds`;
- PolyaVinogradov420, P0014 page 36 display 4.20, Pomerance 2011 Theorem 1, by
  `S16PVTailWire.polya_vinogradov_4_20`, the repair copy of `PVTailWire1122`;
- the corrected Lemma 4.1, P0014 page 31, displays 4.1 to 4.3, by
  `Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier`.
This file feeds them in. What stays is stated as two explicit hypotheses and nothing is hidden:
- `hB`, BookZeroCount, the cited zero count, book display 3.95, Trudgian 2015 Theorem 1;
- `htl`, of the type of the LEAF `MainTail123.tail_mass_bound_leaf`, the bound half of P0014
  Lemma 4.5, page 41, displays 4.33 to 4.35, an open step of the paper and a QUESTION there.
The hypothesis HelfgottInput, the verified zeros of P0014 page 56, is part of `Theorem11`.
No sorry, no new definition.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16MainNamed
open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.SplitGaussian123
open LeanLab.HelfgottMajor

/-- P0014 page 36, display 4.20, Pomerance 2011 Theorem 1: the named hypothesis
`MainHyps123.PolyaVinogradov420` holds, by the wired proof `S16PVTailWire.polya_vinogradov_4_20`. -/
theorem polyaVinogradov420_holds : MainHyps123.PolyaVinogradov420 :=
  fun _ _ χ hχ hq => S16PVTailWire.polya_vinogradov_4_20 χ hχ hq

/-- P0014 Theorem 1.1, page 3, proof on pages 56 and 57, in the lab form `Decomp123.Theorem11`,
CONDITIONAL ON exactly two explicit hypotheses: `hB`, the cited zero count BookZeroCount, P0014
page 38 display 4.26 in the form of book page 431 display 16.21, and `htl`, the bound half of
P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, of the type of the LEAF
`MainTail123.tail_mass_bound_leaf`. Display A.33, display 4.20 and Lemma 4.1 are supplied by
their proofs. No sorry in the closure. -/
theorem theorem_1_1_of_book_and_tail
    (hB : MainHyps123.BookZeroCount)
    (htl : type_of% @MainTail123.tail_mass_bound_leaf) :
    Decomp123.Theorem11 :=
  MainAssembly123.theorem_1_1_of_named
    Prep1121A33Reduce.helfgottA33_holds
    polyaVinogradov420_holds
    hB htl
    (@Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier)

/-- The tail hypothesis in the sealed form: P0014 Theorem 1.1 from BookZeroCount and a proof of
the sealed statement of `SplitGaussian123.tail_mass_of_corollary`, P0014 Lemma 4.5, page 41.
The bound half of the sealed statement is `htl` once BookZeroCount is dropped. -/
theorem theorem_1_1_of_book_and_sealed_tail
    (hB : MainHyps123.BookZeroCount)
    (htail : type_of% @SplitGaussian123.tail_mass_of_corollary) :
    Decomp123.Theorem11 :=
  theorem_1_1_of_book_and_tail hB
    (fun _ q _ χ hχ δ T hT hzeros hcor => (htail q χ hχ δ T hT hzeros hcor).2)

end LeanLab.HelfgottMajor.S16MainNamed

#print axioms LeanLab.HelfgottMajor.S16MainNamed.polyaVinogradov420_holds
#print axioms LeanLab.HelfgottMajor.S16MainNamed.theorem_1_1_of_book_and_tail
#print axioms LeanLab.HelfgottMajor.S16MainNamed.theorem_1_1_of_book_and_sealed_tail
