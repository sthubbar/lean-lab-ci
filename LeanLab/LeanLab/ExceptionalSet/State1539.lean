import LeanLab.ExceptionalSet.State1539Core
import LeanLab.ExceptionalSet.SPLIT_State1539_809
import LeanLab.ExceptionalSet.Theorem1FromShortSums

/-!
Brüdern and Perelli 1998, https://doi.org/10.5802/aif.1621.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

/-- Brüdern and Perelli 1998, page 362, Lemma 6.
The parity moments give the count on the closed interval. -/
theorem lemma6 : Lemma6 := Task809.lemma6_via_parity_count

/-- Brüdern and Perelli 1998, pages 362 to 364, Lemma 7. -/
theorem lemma7 : Lemma7 :=
  (Task809.lemmas7_and8_of_cited_lemma3
    (Theorem1FromShortSums.bpLemma3SmallTheta_of_short
      UpJ200.PrimeProduct731.leaf_prime_product_mv_short_sums731)).1

/-- Brüdern and Perelli 1998, page 365, Lemma 8. -/
theorem lemma8 : Lemma8 :=
  (Task809.lemmas7_and8_of_cited_lemma3
    (Theorem1FromShortSums.bpLemma3SmallTheta_of_short
      UpJ200.PrimeProduct731.leaf_prime_product_mv_short_sums731)).2

end LeanLab.ExceptionalSet.U1539
