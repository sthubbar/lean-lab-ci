import LeanLab.ExceptionalSet.Theorem1FromShortSums
import LeanLab.ExceptionalSet.GallagherWidth1129
import LeanLab.ExceptionalSet.ShortSumsEffective1129
import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129

/-!
# P0082 Theorem 1 from Karacuba's two lemmas and the single modulus Deuring Heilbronn repulsion

AI wrote this Lean code. Binary Goldbach is OPEN; nothing here proves it.

Burst fable-20261129, session S2, unit theorem1_knapowski-p3, track T1, third wave, final glue.
Pure glue of four parent files of the same burst. No sorry, no new definition, and no sorry
leaf is used as a term: the leaves appear only inside `type_of%`, to name a statement.

* `DeuringHeilbronnSplit1129.deuring_heilbronn_of_knapowski1129`: Gallagher 1970 page 336
  displays 26 and 27 for several moduli, from the single modulus repulsion statement.
* `GallagherWidth1129.zero_sum_width_gallagher30_1129`: Gallagher 1970 display 30, PROVED.
* `ShortSumsEffective1129.siegel_gallagher28_proved1129`: Gallagher 1970 display 28, PROVED.
* `ShortSumsExceptional1129.prime_product_mv_short_sums_of_leaves1129`: the exceptional case
  of P0015, Montgomery and Vaughan 1975, Lemma 4.3 display 4.2, pages 357 and 358, from the
  three displays 27, 30 and 28.
* `Theorem1FromShortSums`: P0082 Lemma 3, Lemma 7 and Theorem 1 from that exceptional case.

Result. P0082, Bruedern and Perelli 1998, Theorem 1 of page 354 is CONDITIONAL ON exactly three
cited inputs, taken as hypotheses: `KarLemma1` and `KarLemma2`, Karacuba 1971 Lemmas 1 and 2,
pages 243 and 244, and `hK`, the single modulus Deuring Heilbronn repulsion, Gallagher 1970
display 27 page 336 as cited there from Knapowski 1962. Lemma 7 of P0082, pages 362 to 364, is
CONDITIONAL ON the Knapowski statement alone.

WAITING COPY. No copy of Knapowski 1962 is in `papers/`. The hypothesis `hK` is the statement
of `DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129`, written from Gallagher's
citation of it, and has not been compared with Knapowski's own page. Nothing here is an
unconditional proof of Theorem 1.
-/

namespace LeanLab.ExceptionalSet.Theorem1FromKnapowski

open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open LeanLab.ExceptionalSet.Lemma7CasesSmallTheta
open LeanLab.ExceptionalSet.Theorem1FromShortSums

/-- Gallagher 1970 page 336 displays 26 and 27, the Deuring Heilbronn repulsion for primitive
characters to several moduli, the exact type of
`ShortSumsExceptional1129.leaf_deuring_heilbronn_gallagher27_1129`. CONDITIONAL ON `hK`, the
single modulus repulsion that Gallagher cites from Knapowski 1962, of which no copy is in
`papers/`, WAITING COPY. Route: Gallagher's printed reduction, page 337 lines 1 to 5,
`DeuringHeilbronnSplit1129.deuring_heilbronn_of_knapowski1129`. AI wrote the Lean code. Binary
Goldbach is open. -/
theorem deuring_heilbronn_gallagher27_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @leaf_deuring_heilbronn_gallagher27_1129 :=
  deuring_heilbronn_of_knapowski1129 hK

/-- P0015, Montgomery and Vaughan 1975, pages 357 and 358, Lemma 4.3 display 4.2 in the
exceptional case, the exact type of `PrimeProduct731.leaf_prime_product_mv_short_sums731`.
CONDITIONAL ON `hK` alone, the single modulus Deuring Heilbronn repulsion, Gallagher 1970
display 27 page 336 as cited from Knapowski 1962, WAITING COPY. The other two inputs of
`prime_product_mv_short_sums_of_leaves1129` are proved in the lab: Gallagher's display 30,
`GallagherWidth1129.zero_sum_width_gallagher30_1129`, and display 28,
`ShortSumsEffective1129.siegel_gallagher28_proved1129`. AI wrote the Lean code. Binary Goldbach
is open. -/
theorem short_sums_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731 :=
  prime_product_mv_short_sums_of_leaves1129
    (deuring_heilbronn_gallagher27_of_knapowski hK)
    GallagherWidth1129.zero_sum_width_gallagher30_1129
    ShortSumsEffective1129.siegel_gallagher28_proved1129

/-- P0082, Bruedern and Perelli 1998, page 358 Lemma 3 in the small `θ` form
`Lemma7CasesSmallTheta.BPLemma3SmallTheta`. CONDITIONAL ON `hK` alone, the single modulus
Deuring Heilbronn repulsion, Gallagher 1970 display 27 page 336 as cited from Knapowski 1962,
WAITING COPY. AI wrote the Lean code. Binary Goldbach is open. -/
theorem bpLemma3SmallTheta_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    BPLemma3SmallTheta :=
  bpLemma3SmallTheta_of_short (short_sums_of_knapowski hK)

/-- P0082 page 363 case ii a of Lemma 7, the exact type of `Decomp559b.leaf_coprime_selected`.
CONDITIONAL ON `hK` alone, the Knapowski 1962 single modulus repulsion as cited in Gallagher
1970 display 27 page 336, WAITING COPY. AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_coprime_selected_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @Decomp559b.leaf_coprime_selected :=
  leaf_coprime_selected_of_short (short_sums_of_knapowski hK)

/-- P0082 page 363 case ii b of Lemma 7, the exact type of
`Decomp559b.leaf_prime_product_selected`. CONDITIONAL ON `hK` alone, the Knapowski 1962 single
modulus repulsion as cited in Gallagher 1970 display 27 page 336, WAITING COPY. AI wrote the
Lean code. Binary Goldbach is open. -/
theorem leaf_prime_product_selected_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @Decomp559b.leaf_prime_product_selected :=
  leaf_prime_product_selected_of_short' (short_sums_of_knapowski hK)

/-- P0082 page 364 case ii d of Lemma 7, the exact type of `Decomp559b.leaf_near_zero_selected`.
CONDITIONAL ON `hK` alone, the Knapowski 1962 single modulus repulsion as cited in Gallagher
1970 display 27 page 336, WAITING COPY. AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_near_zero_selected_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @Decomp559b.leaf_near_zero_selected :=
  leaf_near_zero_selected_of_short (short_sums_of_knapowski hK)

/-- P0082 pages 362 to 364 Lemma 7, the exact type of
`Decomp559b.pointwise_major_character_from_selected_cases`. CONDITIONAL ON the Knapowski
statement `hK` alone: the single modulus Deuring Heilbronn repulsion, Gallagher 1970 display 27
page 336 as cited from Knapowski 1962, of which no copy is in `papers/`, WAITING COPY. AI wrote
the Lean code. Binary Goldbach is open. -/
theorem pointwise_major_character_of_knapowski
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    type_of% @Decomp559b.pointwise_major_character_from_selected_cases :=
  pointwise_major_character_of_short (short_sums_of_knapowski hK)

/-- P0082, Bruedern and Perelli 1998, page 354 Theorem 1. CONDITIONAL ON three cited inputs and
nothing else: `hK1` and `hK2`, Karacuba 1971 Lemmas 1 and 2, pages 243 and 244, and `hK`, the
single modulus Deuring Heilbronn repulsion, Gallagher 1970 display 27 page 336 as cited from
Knapowski 1962. WAITING COPY: no copy of Knapowski 1962 is in `papers/`, so `hK` is stated from
Gallagher's citation and not checked against Knapowski's page. This is not an unconditional
proof of Theorem 1. AI wrote the Lean code. Binary Goldbach stays open. -/
theorem theorem1_of_karacuba_knapowski
    (hK1 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma1)
    (hK2 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma2)
    (hK : type_of% @leaf_knapowski_single_modulus1129) :
    LeanLab.ExceptionalSet.BrudernPerelli1998.Theorem1 :=
  theorem1_of_karacuba_short hK1 hK2 (short_sums_of_knapowski hK)

end LeanLab.ExceptionalSet.Theorem1FromKnapowski
