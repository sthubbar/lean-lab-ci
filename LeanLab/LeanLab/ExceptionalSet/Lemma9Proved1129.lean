/-
Capstone of burst fable-20261129 session S1, target ExceptionalSet, step lemma9-proved.

Brudern and Perelli, Goldbach numbers in sparse sequences, Ann. Inst. Fourier 48 (1998),
P0082: Lemma 9 p. 368, Lemma 4 p. 359, Lemma 10 p. 370 to 371, Theorem 2 p. 354, Lemma 6.
A. A. Karacuba, Trudy Mat. Inst. Steklov 112 (1971): Theorem 1 p. 244, Lemma 2 p. 243 to 244
for degrees `n ≥ 12`.

Every statement below has NO hypothesis and prints only propext, Classical.choice and
Quot.sound. The chain is: the triangular elimination of Vinogradov 1947 Chapter VI p. 99 to 100,
proved in SPLIT_fable1129_weyl_estimate2; the Weyl estimate for `n ≥ 12` with Karacuba's
explicit constant, re-run with proved inputs in Lemma9EndToEnd1129; the mean value theorem
`leaf_karLemma1_mvt_split`; the padded small case of SmallCasePad1129; and the wiring of
Prep1121Lemma9Wire. The sealed statements `lemma9`, `lemma4`, `lemma10`, `theorem2` and
`lemma6` of State1539 keep their admitted bodies because that file cannot import this one;
the twins below check that the types agree, so a wiring unit can move the proofs.

Karacuba's Lemma 2 for degrees below 12 is NOT proved here and is not needed on this route.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.Lemma9EndToEnd1129
import LeanLab.ExceptionalSet.Lemma6FromKaracuba736

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- PROVED. Karacuba 1971 Lemma 2, p. 243 to 244, for every degree `n ≥ 12`, with the
explicit constant `(8n)^(0.5 n l)`; the statement is the conclusion of
`leaf_karLemma2_from_mvt`. -/
theorem karLemma2From12_proved :
    type_of% (karLemma2From12_of_elimination leaf_karLemma2_elimination) :=
  karLemma2From12_of_elimination leaf_karLemma2_elimination

/-- PROVED. Karacuba 1971 Theorem 1, p. 244, in the lab transcription. -/
theorem karacubaThm1Named_proved : LeanLab.ExceptionalSet.U1539.DQLemma10.KaracubaThm1Named :=
  karacubaThm1Named_of_elimination leaf_karLemma2_elimination

/-- PROVED. P0082 Lemma 10, p. 370 to 371. -/
theorem lemma10_proved : Lemma10 := lemma10_of_elimination leaf_karLemma2_elimination

/-- PROVED. P0082 Theorem 2, p. 354. -/
theorem theorem2_proved : Theorem2 := theorem2_of_elimination leaf_karLemma2_elimination

/-- PROVED. P0082 Lemma 4, p. 359. -/
theorem lemma4_proved : Lemma4 := lemma4_of_elimination leaf_karLemma2_elimination

/-- PROVED. P0082 Lemma 9, p. 368. -/
theorem lemma9_proved : Lemma9 := lemma9_of_elimination leaf_karLemma2_elimination

/-- PROVED. P0082 Lemma 6, through `Task736.lemma6_of_lemma10`. -/
theorem lemma6_proved : Lemma6 :=
  LeanLab.ExceptionalSet.Task736.lemma6_of_lemma10 lemma10_proved

example : type_of% @LeanLab.ExceptionalSet.U1539.lemma9 = type_of% @lemma9_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma4 = type_of% @lemma4_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma10 = type_of% @lemma10_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.theorem2 = type_of% @theorem2_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma6 = type_of% @lemma6_proved := rfl

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2From12_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karacubaThm1Named_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma10_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.theorem2_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma4_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma9_proved
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma6_proved
