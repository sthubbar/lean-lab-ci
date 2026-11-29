import LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher
import LeanLab.ExceptionalSet.Wire1122Lemma55

namespace LeanLab.ExceptionalSet

/-- Brüdern and Perelli 1998 page 354, Theorem 1.
CONDITIONAL ON Karacuba 1971 pages 243 and 244 Lemmas 1 and 2
and Brüdern and Perelli 1998 page 358 Lemma 3.
AI wrote the Lean code. Goldbach is open. -/
theorem brudern_perelli_of_three_inputs732
    (hK1 : U1539.KaracubaSplit.KarLemma1)
    (hK2 : U1539.KaracubaSplit.KarLemma2)
    (hL3 : UpJ200.DQCaseIIbP0082.BPLemma3Hyp) :
    BrudernPerelli1998.Theorem1 :=
  Wire1122Lemma55.theorem1_of_four_inputs hK1 hK2 UpJ200.AbsentSelected732.absent_gallagher_43 hL3

end LeanLab.ExceptionalSet
