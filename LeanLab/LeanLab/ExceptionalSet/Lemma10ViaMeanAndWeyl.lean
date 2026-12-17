import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
import LeanLab.ExceptionalSet.KarLemma2Split
import LeanLab.ExceptionalSet.SPLIT_leaf_karLemma1_mvt

/-!
The proof of Lemma 10 from the mean value and Weyl estimates.
Source: https://doi.org/10.5802/aif.1621, pages 370 and 371.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task809

open U1539

/-- P0082 pages 370 and 371, Lemma 10. Karacuba 1971 page 243 Lemma 1
and pages 243 and 244 Lemma 2 supply the derivative estimate. -/
theorem lemma10_via_mean_and_weyl : Lemma10 :=
  U1539.KaracubaSplit.lemma10_of_vinogradov
    U1539.KaracubaSplit.leaf_karLemma1_mvt_split
    (U1539.KaracubaSplit.karLemma2_of_leaves U1539.KaracubaSplit.leaf_karLemma1_mvt_split)

end LeanLab.ExceptionalSet.Task809
