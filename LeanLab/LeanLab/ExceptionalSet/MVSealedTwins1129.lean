import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55KSum
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Pi12
import LeanLab.ExceptionalSet.PrimeProductRemainder731

/-!
# Two sealed duplicates of the Montgomery and Vaughan route closed by their proved twins

Burst fable-20261129, Claude cloud session S8, branch claude/ExceptionalSet-audit1129_mv.
Statement audit of the route below Lemma 2 and Lemma 3 of P0082, Brudern and Perelli 1998.
AI wrote the Lean code. Binary Goldbach is OPEN.

The audit found both statements FAITHFUL to P0015, Montgomery and Vaughan 1975, and found that
each still carries a sorry in its home file although the lab holds a full proof of the same type
in pieces. This file composes the pieces, so that each sealed leaf has one sorry free twin with
its exact type. No sorry, no new definition, no existing file changed.

The three other sealed duplicates already have exact type twins on main and are not repeated:
`mv_616_tilde` is `PrimeProduct731.excWeight_hasSum731`, `mv_620` is
`PrimeProduct731.mv_620_proved731`, and `mv_gallagher_lemma43` is
`AbsentSelected732.absent_gallagher_43`.
-/

namespace LeanLab.ExceptionalSet.MVSealedTwins1129

open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (rem66_lemma55 lemma55_of_leaves
  lem55_termwise_split lem55_pi12_proof lem55_prod_combine rem66_of_lemma55)

/-- P0015 Lemma 5.5, display (5.4) page 360, the exact type of the leaf `rem66_lemma55`, from
the four proved steps of pages 360 and 361. Same composition as
`Wire1122Lemma55.rem66_lemma55_proved`, restated here so that this file does not import the
Theorem 1 wiring. PROVED. -/
theorem rem66_lemma55_twin : type_of% @rem66_lemma55 :=
  lemma55_of_leaves lem55_termwise_split Lemma2MVKSum.lem55_ksum_proved
    lem55_pi12_proof lem55_prod_combine

/-- P0015 pages 361 to 363, displays (6.1) to (6.9): the major arc remainder after the first
term of (6.4) is `≪ n φ(n)⁻¹ (W X^{1/2} + W²)`. The exact type of the sealed leaf
`Lemma2MVSplit.mv_remainder_66_68`. PROVED, no sorry on its closure. -/
theorem mv_remainder_66_68_twin : type_of% @Lemma2MVSplit.mv_remainder_66_68 :=
  rem66_of_lemma55 rem66_lemma55_twin

/-- P0015 pages 361 to 364, displays (6.4̃), (6.6̃), (6.7̃) and (6.8): the major arc expansion with
the exceptional polynomial, error `≪ n φ(n)⁻¹ (W X^{1/2} + W²)`. The exact type of the sealed leaf
`Lemma3MV617Integral.mv_64_tilde_remainder`. PROVED, no sorry on its closure. -/
theorem mv_64_tilde_remainder_twin :
    type_of% @Lemma3MV617Integral.mv_64_tilde_remainder :=
  PrimeProduct731.mv_64_tilde_remainder_proved731 rem66_lemma55_twin

end LeanLab.ExceptionalSet.MVSealedTwins1129

#print axioms LeanLab.ExceptionalSet.MVSealedTwins1129.rem66_lemma55_twin
#print axioms LeanLab.ExceptionalSet.MVSealedTwins1129.mv_remainder_66_68_twin
#print axioms LeanLab.ExceptionalSet.MVSealedTwins1129.mv_64_tilde_remainder_twin
