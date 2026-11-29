import LeanLab.ExceptionalSet.BPLemma3From71
import LeanLab.ExceptionalSet.MV71SmallTheta
import LeanLab.ExceptionalSet.Lemma7CasesSmallTheta

/-!
# P0082 Theorem 1 from Karacuba's two lemmas and one case of Montgomery and Vaughan Lemma 4.3

AI wrote this Lean code. Binary Goldbach is OPEN; nothing here proves it.

Burst fable-20261129, session S2, unit theorem1_short-p2, track T1. Pure glue of three parent
files of the same burst:

* `BPLemma3From71.bpLemma3_of_mean`: P0082, Bruedern and Perelli 1998, page 358 Lemma 3 on a
  range `θ < θ₀ ≤ 6/100` from P0015, Montgomery and Vaughan 1975, page 366 display 7.1 tilde on
  that range.
* `MV71SmallTheta.mv_71_tilde_small`: display 7.1 tilde for small `θ` from the exceptional case
  of P0015 Lemma 4.3, pages 357 and 358, the open leaf
  `PrimeProduct731.leaf_prime_product_mv_short_sums731`.
* `Lemma7CasesSmallTheta`: the three exceptional cases of P0082 Lemma 7, pages 363 and 364, and
  Theorem 1 of page 354, from the small `θ` form `BPLemma3SmallTheta` of Lemma 3.

Result: P0082 Theorem 1 is CONDITIONAL ON exactly three cited inputs, taken as hypotheses:
`KarLemma1` and `KarLemma2`, Karacuba 1971 pages 243 and 244, and `hShort`, the single
exceptional case of Montgomery and Vaughan Lemma 4.3. No sorry and no new definition here.
-/

namespace LeanLab.ExceptionalSet.Theorem1FromShortSums

open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.Lemma7CasesSmallTheta

/-- P0082, Bruedern and Perelli 1998, page 358 Lemma 3 in the small `θ` form
`Lemma7CasesSmallTheta.BPLemma3SmallTheta`. CONDITIONAL ON `hShort`, the exceptional case of
P0015, Montgomery and Vaughan 1975, Lemma 4.3 display 4.2, pages 357 and 358, the open leaf
`PrimeProduct731.leaf_prime_product_mv_short_sums731`. Route: P0015 page 366 display 7.1 tilde
for small `θ`, `MV71SmallTheta.mv_71_tilde_small`, then `BPLemma3From71.bpLemma3_of_mean`. -/
theorem bpLemma3SmallTheta_of_short
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    BPLemma3SmallTheta := by
  intro a ha
  obtain ⟨B, c₆, θ₀, hB, hc₆, hθ₀, hθ₀', hW⟩ := MV71SmallTheta.mv_71_tilde_small hShort a ha
  obtain ⟨C, c₂, hC, hc₂, hL⟩ :=
    BPLemma3From71.bpLemma3_of_mean a ha θ₀ hθ₀ hθ₀' ⟨B, c₆, hB, hc₆, hW⟩
  exact ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀', hL⟩

/-- P0082 page 363 case ii a of Lemma 7, the exact type of `Decomp559b.leaf_coprime_selected`.
CONDITIONAL ON `hShort`, the exceptional case of P0015 Lemma 4.3, pages 357 and 358, only. -/
theorem leaf_coprime_selected_of_short
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    type_of% @Decomp559b.leaf_coprime_selected :=
  leaf_coprime_selected_of_small (bpLemma3SmallTheta_of_short hShort)

/-- P0082 page 363 case ii b of Lemma 7, the exact type of
`Decomp559b.leaf_prime_product_selected`. CONDITIONAL ON `hShort`, the exceptional case of
P0015 Lemma 4.3, pages 357 and 358, only. -/
theorem leaf_prime_product_selected_of_short'
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    type_of% @Decomp559b.leaf_prime_product_selected :=
  leaf_prime_product_selected_of_small (bpLemma3SmallTheta_of_short hShort)

/-- P0082 page 364 case ii d of Lemma 7, the exact type of `Decomp559b.leaf_near_zero_selected`.
CONDITIONAL ON `hShort`, the exceptional case of P0015 Lemma 4.3, pages 357 and 358, only. -/
theorem leaf_near_zero_selected_of_short
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    type_of% @Decomp559b.leaf_near_zero_selected :=
  leaf_near_zero_selected_of_small (bpLemma3SmallTheta_of_short hShort)

/-- P0082 pages 362 to 364 Lemma 7, the exact type of
`Decomp559b.pointwise_major_character_from_selected_cases`. CONDITIONAL ON `hShort`, the
exceptional case of P0015 Lemma 4.3, pages 357 and 358, only. The absent case, page 362 case i,
is `Integrate1122WallsMV.leaf_absent_selected_of_mv` with the proved
`Wire1122Lemma55.rem66_lemma55_proved` and `AbsentSelected732.absent_gallagher_43`; the
assembly of the four cases is `Integrate1122.pointwise_major_character_of_leaves`. -/
theorem pointwise_major_character_of_short
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    type_of% @Decomp559b.pointwise_major_character_from_selected_cases :=
  LeanLab.ExceptionalSet.Integrate1122.pointwise_major_character_of_leaves
    (LeanLab.ExceptionalSet.Integrate1122WallsMV.leaf_absent_selected_of_mv
      LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
      AbsentSelected732.absent_gallagher_43)
    (leaf_coprime_selected_of_short hShort)
    (leaf_prime_product_selected_of_short' hShort)
    (leaf_near_zero_selected_of_short hShort)

/-- P0082, Bruedern and Perelli 1998, page 354 Theorem 1. CONDITIONAL ON three cited inputs and
nothing else: `hK1` and `hK2`, Karacuba 1971 Lemmas 1 and 2, pages 243 and 244, and `hShort`,
the single exceptional case of P0015, Montgomery and Vaughan 1975, Lemma 4.3 display 4.2,
pages 357 and 358. This is not an unconditional proof of Theorem 1, and binary Goldbach stays
open. -/
theorem theorem1_of_karacuba_short
    (hK1 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma1)
    (hK2 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma2)
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    LeanLab.ExceptionalSet.BrudernPerelli1998.Theorem1 :=
  theorem1_of_small hK1 hK2 (bpLemma3SmallTheta_of_short hShort)

end LeanLab.ExceptionalSet.Theorem1FromShortSums
