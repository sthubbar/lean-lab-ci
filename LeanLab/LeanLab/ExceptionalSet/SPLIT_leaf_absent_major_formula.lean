import LeanLab.ExceptionalSet.SPLIT_leaf_absent_gallagher
import LeanLab.ExceptionalSet.Wire1122Lemma55

namespace LeanLab.ExceptionalSet.UpJ200.AbsentSelected732

/-- Brüdern and Perelli 1998 page 358, Lemma 2 for sufficiently small `δ`.
Montgomery and Vaughan displays 6.17 and 7.1 give the major arc expansion.
AI wrote the Lean code. Goldbach is open. -/
theorem absent_major_formula : Lemma2MVSplit.Lemma2NoExcSmallDelta :=
  LeanLab.ExceptionalSet.Wire1122Lemma55.lemma2NoExcSmallDelta_of_lemma43 absent_gallagher_43

/-- Brüdern and Perelli 1998 page 362, case i.
The exact selected-window lower bound from Lemma 2 and the even singular series estimate.
AI wrote the Lean code. Goldbach is open. -/
theorem absent_selected_of_gallagher : type_of% @Decomp559b.leaf_absent_selected :=
  Lemma2MVSplit.leaf_absent_selected_of_small absent_major_formula
    Prep1121SingSeries.singularSeriesEvenLowerBP_split

end LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
