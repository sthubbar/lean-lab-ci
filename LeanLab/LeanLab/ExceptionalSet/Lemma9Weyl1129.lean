import LeanLab.ExceptionalSet.Prep1121Lemma9Wire
import LeanLab.ExceptionalSet.KaracubaThm1Clean1122
import LeanLab.ExceptionalSet.SPLIT_leaf_karLemma1_mvt
import LeanLab.ExceptionalSet.Lemma6FromKaracuba736
import LeanLab.ExceptionalSet.Lemma8Inputs737

/-! # The Lemma 9 route of Brüdern and Perelli 1998, CONDITIONAL ON `KarLemma2` alone

Wiring unit, burst fable-20261129, step lemma9-weyl. Karacuba 1971 Lemma 1, the Vinogradov mean
value theorem, is now PROVED as `leaf_karLemma1_mvt_split`. This file feeds it into every wiring
theorem on the Lemma 9 route that used to take `KarLemma1` as a hypothesis. What is left is
`KarLemma2`, Karacuba 1971 Lemma 2 on pages 243 to 244, the Weyl sum estimate that Karacuba
cites without proof to Vinogradov.

No new definitions, no new statements about mathematics, nothing left open: each result below is a
composition of theorems already in the lab.

AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Lemma9Weyl1129

open LeanLab.ExceptionalSet.U1539
open LeanLab.ExceptionalSet.U1539.KaracubaSplit

/-- Karacuba 1971 Theorem 1, p. 244, in the named form `KaracubaThm1Named`. Lemma 1 of that
paper is discharged by the proved `leaf_karLemma1_mvt_split`. CONDITIONAL ON KarLemma2, Karacuba
1971 Lemma 2 p. 243 to 244, alone. -/
theorem karacubaThm1Named_of_weyl (h2 : KarLemma2) : DQLemma10.KaracubaThm1Named :=
  karacubaThm1Named_of_vinogradov leaf_karLemma1_mvt_split h2

/-- P0082 Brüdern and Perelli 1998 Lemma 10, p. 370. CONDITIONAL ON KarLemma2 alone. -/
theorem lemma10_of_weyl (h2 : KarLemma2) : Lemma10 :=
  DQLemma10.lemma10_of_karacuba_named (karacubaThm1Named_of_weyl h2)

/-- P0082 Brüdern and Perelli 1998 Theorem 2, p. 354. CONDITIONAL ON KarLemma2 alone. -/
theorem theorem2_of_weyl (h2 : KarLemma2) : Theorem2 :=
  DQLemma10.theorem2_of_karacuba_named (karacubaThm1Named_of_weyl h2)

/-- P0082 Brüdern and Perelli 1998 Lemma 4, p. 359. CONDITIONAL ON KarLemma2 alone. -/
theorem lemma4_of_weyl (h2 : KarLemma2) : Lemma4 :=
  Prep1121Lemma9Wire.lemma4_of_karacuba (karacubaThm1Named_of_weyl h2)

/-- P0082 Brüdern and Perelli 1998 Lemma 9, p. 368. CONDITIONAL ON KarLemma2, Karacuba 1971
Lemma 2 p. 243 to 244, alone. -/
theorem lemma9_of_weyl (h2 : KarLemma2) : Lemma9 :=
  Prep1121Lemma9Wire.lemma9_of_karacuba (karacubaThm1Named_of_weyl h2)

/-- P0082 Brüdern and Perelli 1998 Lemma 6, through `Task736.lemma6_of_lemma10`.
CONDITIONAL ON KarLemma2 alone. -/
theorem lemma6_of_weyl (h2 : KarLemma2) : Lemma6 :=
  Task736.lemma6_of_lemma10 (lemma10_of_weyl h2)

/-- P0082 Brüdern and Perelli 1998 Lemma 8, p. 365, through `Task737.lemma8_of_four_inputs` with
its Karacuba Lemma 1 input discharged. CONDITIONAL ON KarLemma2 and on P0082 Lemmas 2 and 3 in
their named forms `Lemma2NoExcBP` and `BPLemma3Hyp`. -/
theorem lemma8_of_weyl_and_bp (hK2 : KarLemma2)
    (h2 : UpJ200.DQLeafAbsentSelected.Lemma2NoExcBP) (h3 : UpJ200.DQCaseIIbP0082.BPLemma3Hyp) :
    Lemma8 :=
  Task737.lemma8_of_four_inputs leaf_karLemma1_mvt_split hK2 h2 h3

/-! Type twins: the signatures are exactly the advertised ones. -/

example : type_of% @karacubaThm1Named_of_weyl = (KarLemma2 → DQLemma10.KaracubaThm1Named) := rfl
example : type_of% @lemma10_of_weyl = (KarLemma2 → Lemma10) := rfl
example : type_of% @theorem2_of_weyl = (KarLemma2 → Theorem2) := rfl
example : type_of% @lemma4_of_weyl = (KarLemma2 → Lemma4) := rfl
example : type_of% @lemma9_of_weyl = (KarLemma2 → Lemma9) := rfl
example : type_of% @lemma6_of_weyl = (KarLemma2 → Lemma6) := rfl
example : type_of% @lemma8_of_weyl_and_bp =
    (KarLemma2 → UpJ200.DQLeafAbsentSelected.Lemma2NoExcBP →
      UpJ200.DQCaseIIbP0082.BPLemma3Hyp → Lemma8) := rfl

end LeanLab.ExceptionalSet.Lemma9Weyl1129

#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.karacubaThm1Named_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.lemma10_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.theorem2_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.lemma4_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.lemma9_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.lemma6_of_weyl
#print axioms LeanLab.ExceptionalSet.Lemma9Weyl1129.lemma8_of_weyl_and_bp
