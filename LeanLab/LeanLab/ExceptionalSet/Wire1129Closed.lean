import LeanLab.ExceptionalSet.PrimeProductRemainder731
import LeanLab.ExceptionalSet.PrimeProductEuler731
import LeanLab.ExceptionalSet.PrimeProductMixed731
import LeanLab.ExceptionalSet.PrimeProductSelected731
import LeanLab.ExceptionalSet.Wire1122Lemma55
import LeanLab.ExceptionalSet.SPLIT_leaf_absent_major_formula
import LeanLab.ExceptionalSet.SPLIT_near_zero_integral_route728
import LeanLab.ExceptionalSet.SPLIT_near_zero_character_bounds728
import LeanLab.ExceptionalSet.ConditionalBrudernPerelli732

/-!
# Wiring audit 2026-11-29: closed twins of sorry leaves of the P0082 Theorem 1 route

Burst fable-20261129, Claude cloud session S2, branch claude/ExceptionalSet-wire1129, unit T1.

A read only audit found that several `sorry` leaves of the route to P0082, Brüdern and Perelli
1998, Theorem 1 page 354, already have proved twins on main, while later files still pass the
`sorry` leaf by name, so that their `#print axioms` shows `sorryAx`. This file closes that
wiring. It contains no new mathematics, no new definition, no `sorry`, and it changes no
existing statement. Every theorem below is a re export or a composition of existing proved
theorems, and each is checked to depend only on `propext`, `Classical.choice`, `Quot.sound`.

Sources: P0015, Montgomery and Vaughan 1975, "The exceptional set in Goldbach's problem",
Acta Arith. 27, pages 353 to 370. P0082, Brüdern and Perelli 1998, pages 354 to 364,
https://doi.org/10.5802/aif.1621 .

Contents.
* `mv_64_tilde_remainder_closed`: P0015 pages 361 to 364, the exceptional arc remainder, PROVED.
* `mv_616_tilde_closed`, `mv_620_closed`, `mv_gallagher_lemma43_closed`: re exports, PROVED.
* `leaf_prime_product_selected_of_short`: P0082 page 363 case ii b, CONDITIONAL ON the single
  leaf `leaf_prime_product_mv_short_sums731`, P0015 Lemma 4.3 in the exceptional case.
* `mv_617_tilde_integral_of_absorption`, `mv_617_tilde_of_absorption`: P0015 display 6.17 tilde,
  CONDITIONAL ON the single leaf `mv_615_absorbed`.
* `bpLemma3Hyp_of_absorption_mean`: P0082 Lemma 3 page 358, CONDITIONAL ON `mv_615_absorbed`
  and `mv_71_tilde`.
* `theorem1_of_karacuba_absorption_mean`: P0082 Theorem 1, CONDITIONAL ON Karacuba Lemmas 1
  and 2, `mv_615_absorbed` and `mv_71_tilde`.

The leaf `mv_615_absorbed` carries a QUESTION in its source file and is suspected unprovable
as stated; the conditional theorems here do not assert it.

AI wrote the Lean code. Binary Goldbach is open; nothing here proves it.
-/

namespace LeanLab.ExceptionalSet.Wire1129Closed

open LeanLab.ExceptionalSet.UpJ200

/-- P0015, Montgomery and Vaughan 1975, pages 361 to 364, displays 6.1 to 6.9 with the
exceptional polynomial, the exact type of the sorry leaf
`Lemma3MV617Integral.mv_64_tilde_remainder`. PROVED: the proof of codex task 731 with its
single input, P0015 Lemma 5.5 display 5.4 page 360, supplied by the proved
`Wire1122Lemma55.rem66_lemma55_proved`. -/
theorem mv_64_tilde_remainder_closed :
    type_of% @Lemma3MV617Integral.mv_64_tilde_remainder :=
  PrimeProduct731.mv_64_tilde_remainder_proved731 Wire1122Lemma55.rem66_lemma55_proved

/-- P0015 page 365 display 6.16 tilde, the exceptional singular series, the exact type of the
sorry leaf `Lemma3MV617Integral.mv_616_tilde`. PROVED: re export of
`PrimeProduct731.excWeight_hasSum731`. -/
theorem mv_616_tilde_closed : type_of% @Lemma3MV617Integral.mv_616_tilde :=
  PrimeProduct731.excWeight_hasSum731

/-- P0015 page 365 display 6.20, the mixed coefficient series, the exact type of the sorry
leaf `Lemma3MV617Integral.mv_620`. PROVED: re export of `PrimeProduct731.mv_620_proved731`. -/
theorem mv_620_closed : type_of% @Lemma3MV617Integral.mv_620 :=
  PrimeProduct731.mv_620_proved731

/-- P0015 pages 357 and 358, Lemma 4.3 display 4.2, Gallagher's Theorem 7 in the no exception
form, the exact type of the sorry leaf `Lemma2MVSplit.mv_gallagher_lemma43`. PROVED: re export
of `AbsentSelected732.absent_gallagher_43`. -/
theorem mv_gallagher_lemma43_closed : type_of% @Lemma2MVSplit.mv_gallagher_lemma43 :=
  AbsentSelected732.absent_gallagher_43

/-- P0082, Brüdern and Perelli 1998, page 363 case ii b, displays 20 and 21, the exact type of
the sorry leaf `Decomp559b.leaf_prime_product_selected`. CONDITIONAL ON `hShort` only, the
statement of the leaf `leaf_prime_product_mv_short_sums731`, P0015 pages 357 and 358 Lemma 4.3
in the exceptional case. The arc remainder is `mv_64_tilde_remainder_closed` and the ordinary
major arc expansion is the proved `AbsentSelected732.absent_major_formula`; the sorry leaf
`mv_gallagher_lemma43` is not used. -/
theorem leaf_prime_product_selected_of_short
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    type_of% @Decomp559b.leaf_prime_product_selected :=
  PrimeProduct731.prime_product_selected_of_estimates731 mv_64_tilde_remainder_closed hShort
    AbsentSelected732.absent_major_formula

/-- P0015 pages 364 and 365, display 6.17 tilde in integral form, the exact type of the leaf
`Lemma3MV617Split.mv_617_tilde_integral`. CONDITIONAL ON `hAbsorption` only, the statement of
the leaf `Lemma3MV617Integral.mv_615_absorbed`, P0015 displays 6.13 to 6.15. The arc remainder
and the mixed series 6.20 are the closed twins above. -/
theorem mv_617_tilde_integral_of_absorption
    (hAbsorption : type_of% @Lemma3MV617Integral.mv_615_absorbed) :
    type_of% @Lemma3MV617Split.mv_617_tilde_integral :=
  NearZeroIntegral728.integral_from_bounds728 mv_64_tilde_remainder_closed hAbsorption
    mv_620_closed

/-- P0015 page 365, display 6.17 tilde, the exact type of the leaf
`Lemma3MVSplit.mv_617_tilde`. CONDITIONAL ON `hAbsorption` only, the statement of the leaf
`Lemma3MV617Integral.mv_615_absorbed`, P0015 displays 6.13 to 6.15. -/
theorem mv_617_tilde_of_absorption
    (hAbsorption : type_of% @Lemma3MV617Integral.mv_615_absorbed) :
    type_of% @Lemma3MVSplit.mv_617_tilde :=
  NearZeroBounds728.expansion_from_integral728 (mv_617_tilde_integral_of_absorption hAbsorption)

/-- P0082, Brüdern and Perelli 1998, page 358 Lemma 3, the hypothesis `BPLemma3Hyp`.
CONDITIONAL ON `hAbsorption`, the statement of the leaf `mv_615_absorbed`, P0015 displays 6.13
to 6.15 pages 364 and 365, and on `hMean`, the statement of the leaf `mv_71_tilde`, P0015
display 7.1 tilde page 366. -/
theorem bpLemma3Hyp_of_absorption_mean
    (hAbsorption : type_of% @Lemma3MV617Integral.mv_615_absorbed)
    (hMean : type_of% @Lemma3MVSplit.mv_71_tilde) :
    DQCaseIIbP0082.BPLemma3Hyp :=
  NearZeroBounds728.bpLemma3Hyp_from_bounds728 (mv_617_tilde_of_absorption hAbsorption) hMean

/-- P0082, Brüdern and Perelli 1998, page 354 Theorem 1. CONDITIONAL ON four inputs: `hK1` and
`hK2`, Karacuba 1971 pages 243 and 244 Lemmas 1 and 2; `hAbsorption`, the statement of the leaf
`mv_615_absorbed`, P0015 displays 6.13 to 6.15, which carries a QUESTION and is suspected
unprovable as stated; `hMean`, the statement of the leaf `mv_71_tilde`, P0015 display 7.1 tilde
page 366. This is a statement about an exceptional set; binary Goldbach is open. -/
theorem theorem1_of_karacuba_absorption_mean
    (hK1 : U1539.KaracubaSplit.KarLemma1)
    (hK2 : U1539.KaracubaSplit.KarLemma2)
    (hAbsorption : type_of% @Lemma3MV617Integral.mv_615_absorbed)
    (hMean : type_of% @Lemma3MVSplit.mv_71_tilde) :
    BrudernPerelli1998.Theorem1 :=
  brudern_perelli_of_three_inputs732 hK1 hK2 (bpLemma3Hyp_of_absorption_mean hAbsorption hMean)

end LeanLab.ExceptionalSet.Wire1129Closed
