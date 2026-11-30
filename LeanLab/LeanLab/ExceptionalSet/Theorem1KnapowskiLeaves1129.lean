import LeanLab.ExceptionalSet.Theorem1FromKnapowski
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.KnapowskiTuran1129
import LeanLab.ExceptionalSet.KnapowskiSec7Small1129
import LeanLab.ExceptionalSet.PrincipalZeroFree1129

/-!
# P0082 Theorem 1 from the three remaining Knapowski 1962 leaves

AI wrote this Lean code. Binary Goldbach is OPEN; nothing here proves it.

Burst fable-20261129, session S13, unit theorem1_knapowski_wire, track T1, pure glue of the
burst branches theorem1-walls-p6, theorem1_knapowski-p3, principal_zero_free-p4,
sec7_small_leaves-p5 and knapowski_turan-p4. No sorry, no new definition; the sorry leaves
appear only inside `type_of%`, to name a statement, never as a term.

Route.
* `KnapowskiTuran1129.knapowski_display64_of_lemma_i_and_sections1129`: Knapowski display 6.4
  page 175 from lemma i page 170 and the coarse sections 3 to 6 leaf.
* `KnapowskiSec7Small1129.knapowski_sections7to8_of_one1129`: sections 7 and 8 pages 176 to
  177 from the single HARD step from display 7.2 to display 2.1.
* `PrincipalZeroFree1129.knapowski_single_modulus_of_two1129`: the single modulus repulsion,
  Gallagher 1970 display 27 page 336 as cited from Knapowski 1962 Theorem II page 168.
* `Theorem1FromKnapowski.bpLemma3SmallTheta_of_knapowski`: P0082 Lemma 3 page 358, small `θ`.
* the body of `Lemma7CasesSmallTheta.theorem1_of_small`, with the PROVED Karacuba 1971
  Theorem 1, `KaracubaSplit.karacubaThm1Named_proved`, in place of
  `karacubaThm1Named_of_vinogradov hK1 hK2`.

Result. P0082 Theorem 1 page 354 is CONDITIONAL ON exactly the three Knapowski leaves. WAITING
COPY caveat of the parents applies: the leaves were written from Knapowski's open archive page
and from Gallagher's citation; they are hypotheses here, not proofs.
-/

namespace LeanLab.ExceptionalSet.Theorem1KnapowskiLeaves1129

open LeanLab.ExceptionalSet.UpJ200

/-- Knapowski 1962 Theorem II page 168 in Gallagher's variables, the exact statement of
`DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129`. CONDITIONAL ON the three
Knapowski leaves: lemma i page 170, sections 3 to 6 pages 171 to 175, and the step from
display 7.2 to display 2.1 pages 176 to 177. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_single_of_leaves1129
    (hi : type_of% @KnapowskiTuran1129.leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129)
    (h21 : type_of% @KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129) :
    type_of% @DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129 :=
  PrincipalZeroFree1129.knapowski_single_modulus_of_two1129
    (KnapowskiTuran1129.knapowski_display64_of_lemma_i_and_sections1129 hi h36)
    (KnapowskiSec7Small1129.knapowski_sections7to8_of_one1129 h21)

/-- P0082 page 354 Theorem 1, CONDITIONAL ON the single modulus Deuring Heilbronn repulsion
`hK` alone, Gallagher 1970 display 27 page 336 as cited from Knapowski 1962. Karacuba 1971
Theorem 1 is the PROVED `karacubaThm1Named_proved`; the absent case is proved; the three
exceptional cases come from `BPLemma3SmallTheta`. AI wrote the Lean code. Binary Goldbach is
open. -/
theorem theorem1_of_knapowski_single1129
    (hK : type_of% @DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129) :
    LeanLab.ExceptionalSet.BrudernPerelli1998.Theorem1 :=
  have H := LeanLab.ExceptionalSet.Theorem1FromKnapowski.bpLemma3SmallTheta_of_knapowski hK
  LeanLab.ExceptionalSet.Integrate1122.theorem1_of_karacuba_and_leaves
    LeanLab.ExceptionalSet.U1539.KaracubaSplit.karacubaThm1Named_proved
    (LeanLab.ExceptionalSet.Integrate1122WallsMV.leaf_absent_selected_of_mv
      LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
      AbsentSelected732.absent_gallagher_43)
    (LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_coprime_selected_of_small H)
    (LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_prime_product_selected_of_small H)
    (LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_near_zero_selected_of_small H)

/-- P0082 page 354 Theorem 1, CONDITIONAL ON exactly three hypotheses, the Knapowski 1962
leaves `leaf_knapowski_lemma_i_1129`, page 170 displays 2.3 and 2.4,
`leaf_knapowski_sections3to6_1129`, pages 171 to 175, and
`leaf_knapowski_display72_to_21_1129`, pages 176 to 177. No Karacuba hypothesis remains. This
is NOT an unconditional proof of Theorem 1. AI wrote the Lean code. Binary Goldbach is open. -/
theorem theorem1_of_knapowski_leaves1129
    (hi : type_of% @KnapowskiTuran1129.leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129)
    (h21 : type_of% @KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129) :
    LeanLab.ExceptionalSet.BrudernPerelli1998.Theorem1 :=
  theorem1_of_knapowski_single1129 (knapowski_single_of_leaves1129 hi h36 h21)

/-- P0082 page 362 case i of Lemma 7, the exact type of `Decomp559b.leaf_absent_selected`.
PROVED, no hypothesis, by the route of `Lemma7CasesSmallTheta.theorem1_of_small`. AI wrote the
Lean code. Binary Goldbach is open. -/
theorem leaf_absent_selected_proved1129 :
    type_of% @Decomp559b.leaf_absent_selected :=
  LeanLab.ExceptionalSet.Integrate1122WallsMV.leaf_absent_selected_of_mv
    LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
    AbsentSelected732.absent_gallagher_43

/-- P0082 page 363 case ii a, the exact type of `Decomp559b.leaf_coprime_selected`.
CONDITIONAL ON the three Knapowski leaves. AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_coprime_selected_of_knapowski_leaves1129
    (hi : type_of% @KnapowskiTuran1129.leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129)
    (h21 : type_of% @KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129) :
    type_of% @Decomp559b.leaf_coprime_selected :=
  LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_coprime_selected_of_small
    (LeanLab.ExceptionalSet.Theorem1FromKnapowski.bpLemma3SmallTheta_of_knapowski
      (knapowski_single_of_leaves1129 hi h36 h21))

/-- P0082 page 363 case ii b, the exact type of `Decomp559b.leaf_prime_product_selected`.
CONDITIONAL ON the three Knapowski leaves. AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_prime_product_selected_of_knapowski_leaves1129
    (hi : type_of% @KnapowskiTuran1129.leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129)
    (h21 : type_of% @KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129) :
    type_of% @Decomp559b.leaf_prime_product_selected :=
  LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_prime_product_selected_of_small
    (LeanLab.ExceptionalSet.Theorem1FromKnapowski.bpLemma3SmallTheta_of_knapowski
      (knapowski_single_of_leaves1129 hi h36 h21))

/-- P0082 page 364 case ii d, the exact type of `Decomp559b.leaf_near_zero_selected`.
CONDITIONAL ON the three Knapowski leaves. AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_near_zero_selected_of_knapowski_leaves1129
    (hi : type_of% @KnapowskiTuran1129.leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @KnapowskiTuran1129.leaf_knapowski_sections3to6_1129)
    (h21 : type_of% @KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129) :
    type_of% @Decomp559b.leaf_near_zero_selected :=
  LeanLab.ExceptionalSet.Lemma7CasesSmallTheta.leaf_near_zero_selected_of_small
    (LeanLab.ExceptionalSet.Theorem1FromKnapowski.bpLemma3SmallTheta_of_knapowski
      (knapowski_single_of_leaves1129 hi h36 h21))

/-! Exact type twins of the seven direct sorry users of the main closure of
`DecompJ200.brudernPerelli_assembly`. -/
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma4 =
    type_of% @LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma4_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma9 =
    type_of% @LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma9_proved := rfl
example : type_of% @LeanLab.ExceptionalSet.U1539.lemma10 =
    type_of% @LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma10_proved := rfl
example : type_of% @Decomp559b.leaf_absent_selected =
    type_of% @leaf_absent_selected_proved1129 := rfl

end LeanLab.ExceptionalSet.Theorem1KnapowskiLeaves1129
