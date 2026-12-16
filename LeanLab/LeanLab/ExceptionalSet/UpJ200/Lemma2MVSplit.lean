import LeanLab.ExceptionalSet.SPLIT_coprime_MV_defs727
import LeanLab.ExceptionalSet.Lu2010Orth
import LeanLab.ExceptionalSet.Decomp1524b
import LeanLab.Perelli1996.PrincipalTail320
import LeanLab.PNTPort.Gallagher.Basic
import LeanLab.ExceptionalSet.MVArithmetic685
import LeanLab.Perelli1996.Series320
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions

/-!
# Split of `Lemma2NoExcBP` into the displays of Montgomery and Vaughan 1975

Burst burst-20261122, unit P1122-0119, run by a Claude cloud session.

Source P0082, Brüdern and Perelli 1998, page 358 Lemma 2, whose whole proof is
"Combine (6.17) and (7.1) of Montgomery & Vaughan". Source P0015, Montgomery and Vaughan,
The exceptional set in Goldbach's problem, Acta Arith. 27 (1975) 353-370, pages 355 to 366,
read from the page images of `papers/P0015.pdf`.

Notation of P0015 section 2: `P = X^{6δ}`, `Q = X^{1-6δ}`, so `1/(qQ) = P/(qX)`; the major arc
`𝔐(q,a) = [a/q - 1/(qQ), a/q + 1/(qQ)]` for `1 ≤ a ≤ q ≤ P`, `(a,q) = 1`. P0082 page 357 says its
`R₁(m)` "coincides exactly with the quantity R₁(m) used by Montgomery & Vaughan"; the lab's
`U1539.R1` is that integral, over `N ∩ [0,1]`, which equals the integral over MV's union by
periodicity.

Structure.
* LEAF `mv_remainder_66_68`: displays (6.1) to (6.9), the remainder of the major arc expansion.
* LEAF `mv_arc_main_611`: display (6.11) for one modulus.
* LEAF `mv_truncation_613`: display (6.13).
* LEAF `mv_singular_series_616`: display (6.16), the series equals the product.
* LEAF `mv_tail_614`: display (6.14).
* LEAF `mv_gallagher_lemma42_step`: the first display of section 7, from Lemma 4.2.
* LEAF `mv_gallagher_lemma43`: Lemma 4.3, Gallagher's Theorem 7, run with zero free constant `a`.
* PROVED from the leaves: `mv_617`, display (6.17); `mv_71`, display (7.1);
  `lemma2NoExcSmallDelta_of_leaves`, P0082 Lemma 2 for small `δ`.
* PROVED sorry free: `lemma2NoExcSmallDelta_of_BP` and `leaf_absent_selected_of_small`, which gives
  the exact type of `Decomp559b.leaf_absent_selected` from the weaker named hypothesis
  `Lemma2NoExcSmallDelta`.

Why the twin `Lemma2NoExcSmallDelta`. `Lemma2NoExcBP` asks for `c₁, K` uniform over every
`0 < δ < 1/100`. P0082 page 357 does state that range, but MV prove (6.17) with (7.1) only through
Lemma 4.3, which needs `P ≤ N^{c₄}` with a small absolute `c₄`, and MV take `δ` "eventually a small
positive absolute constant", P0015 page 354. The leaf only ever uses small `δ`, so the twin asks for
the bound below some `δ₁ > 0`. See the notes file for the QUESTION.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
  (singularSeries NoExceptionalReal Lemma2NoExcBP SingularSeriesEvenLowerBP exp_neg_le_inv
    noExceptionalReal_of_selected_one)

/-- Montgomery and Vaughan page 363 display 6.16, the signed coefficient in the existing natural frequency normalization. -/
theorem mainWeight_eq_coefficient685 (q n : ℕ) : mainWeight q n =
    LeanLab.Perelli1996.Series320.coefficient n q := by
  have hram (q : ℕ) : ramanujan q (-(n : ℤ)) =
      LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n := by
    by_cases hq : q = 0
    · subst q
      simp [ramanujan, LeanLab.Perelli1996.Ramanujan103.ramanujanSum]
    have heq (m : ℤ) : ramanujan q m =
        LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt q m := by
      unfold ramanujan LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt
      apply Finset.sum_congr rfl
      intro a _
      unfold eC LeanLab.Perelli1996.Kernel.e
      congr 1
      push_cast
      ring
    rw [heq, LeanLab.Perelli1996.RamanujanInt400.ramanujanSumInt_eq_natAbs q
      (-(n : ℤ)) (Nat.pos_of_ne_zero hq)]
    simp
  unfold mainWeight LeanLab.Perelli1996.Series320.coefficient
  rw [hram]
  push_cast
  rfl

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

namespace LeanLab.ExceptionalSet.Task694

open Finset
open LeanLab.ExceptionalSet.U1539 (Sp eC)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Schi)

/-- P0015 page 361 display 6.1. The primes above P are coprime to every q at most P. -/
theorem prime_character_expansion {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    (ha : Int.gcd a q = 1) (P X η : ℝ) (hqP : (q : ℝ) ≤ P) :
    Sp P X ((a : ℝ) / q + η) = ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * LeanLab.ExceptionalSet.Decomp1524a.tau χ⁻¹ * Schi P X χ η := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hP : 0 ≤ P := le_trans (Nat.cast_nonneg q) hqP
  have hprime (p : ℕ) (hp : p ∈ (Ioc ⌊P⌋₊ ⌊X⌋₊).filter Nat.Prime) :
      Int.gcd (p : ℤ) q = 1 := by
    obtain ⟨hI, hp⟩ := mem_filter.mp hp
    have hpP : P < (p : ℝ) := (Nat.floor_lt hP).mp (mem_Ioc.mp hI).1
    have hqp : q < p := by exact_mod_cast lt_of_le_of_lt hqP hpP
    have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hqp)
    simpa using hc.gcd_eq_one
  have he (x y : ℝ) : eC (x + y) = eC x * eC y := by
    unfold eC
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold Sp Schi
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hc := LeanLab.ExceptionalSet.Decomp1524b.char_expansion hq a p ha (hprime p hp)
  have heq : eC ((a : ℝ) / q * p) = ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * χ (p : ZMod q) * LeanLab.ExceptionalSet.Decomp1524a.tau χ⁻¹ := by
    convert hc using 1 <;> simp only [Int.cast_natCast]
    unfold eC LeanLab.ExceptionalSet.Decomp1524a.e
    congr 1
    push_cast
    ring
  rw [add_mul, he, heq]
  rw [mul_sum, sum_mul, mul_sum]
  apply sum_congr rfl
  intro χ _
  ring

/-- P0015 page 361 before display 6.2. The principal Gauss sum is the Moebius coefficient. -/
theorem principal_tau {q : ℕ} (hq : 1 ≤ q) :
    LeanLab.ExceptionalSet.Decomp1524a.tau (1 : DirichletCharacter ℂ q) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have he : LeanLab.ExceptionalSet.Decomp1524a.tau (1 : DirichletCharacter ℂ q) =
      ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        LeanLab.ExceptionalSet.Decomp1524a.e ((b : ℝ) / q) := by
    unfold LeanLab.ExceptionalSet.Decomp1524a.tau
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases hb : Nat.Coprime b q
    · rw [if_pos hb, MulChar.one_apply ((ZMod.isUnit_iff_coprime b q).mpr hb), one_mul]
    · rw [if_neg hb, MulChar.map_nonunit _
        (fun h => hb ((ZMod.isUnit_iff_coprime b q).mp h)), zero_mul]
  rw [he]
  simpa using LeanLab.ExceptionalSet.Decomp1524b.ramanujan_coprime hq 1 (by simp)

/-- P0015 page 361 display 6.2 with the unmodified sharp W character sums. -/
theorem prime_character_remainder_expansion {q : ℕ} (hq : 1 ≤ q) (a : ℤ)
    (ha : Int.gcd a q = 1) (P X η : ℝ) (hqP : (q : ℝ) ≤ P) :
    Sp P X ((a : ℝ) / q + η) =
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / q.totient) *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T P X η +
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q) * LeanLab.ExceptionalSet.Decomp1524a.tau χ⁻¹ *
          LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hau : IsUnit (a : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr ha).symm
  have hsplit (χ : DirichletCharacter ℂ q) :
      Schi P X χ η = LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η +
        if χ = 1 then LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T P X η else 0 := by
    by_cases hχ : χ = 1 <;>
      simp [LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi, hχ]
  rw [prime_character_expansion hq a ha P X η hqP]
  simp_rw [hsplit, mul_add]
  rw [sum_add_distrib, mul_add]
  have hmain : (∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * LeanLab.ExceptionalSet.Decomp1524a.tau χ⁻¹ *
        (if χ = 1 then LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T P X η else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T P X η := by
    rw [sum_eq_single (1 : DirichletCharacter ℂ q)]
    · simp only [ite_true, inv_one, MulChar.one_apply hau, one_mul, principal_tau hq]
    · intro χ _ hχ
      rw [if_neg hχ, mul_zero]
    · simp
  rw [hmain]
  ring

/-- P0015 page 361 after display 6.1. The sharp prime sum is unchanged by passage
from a character to its inducing primitive character. -/
theorem schi_eq_primitiveCharacter {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (P X η : ℝ) (hqP : (q : ℝ) ≤ P) :
    Schi P X χ η = Schi P X χ.primitiveCharacter η := by
  classical
  have hP : 0 ≤ P := le_trans (Nat.cast_nonneg q) hqP
  unfold Schi
  apply sum_congr rfl
  intro p hp
  obtain ⟨hI, hp⟩ := mem_filter.mp hp
  have hpP : P < (p : ℝ) := (Nat.floor_lt hP).mp (mem_Ioc.mp hI).1
  have hqp : q < p := by exact_mod_cast lt_of_le_of_lt hqP hpP
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hqp)
  have hv := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
    (Nat.isCoprime_iff_coprime.mpr hc)
  push_cast at hv
  rw [hv]

/-- P0015 page 361 before display 6.2. The unmodified sharp W sum is unchanged
by passage to the inducing primitive character. -/
theorem wchi_eq_primitiveCharacter {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (P X η : ℝ) (hqP : (q : ℝ) ≤ P) :
    LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η =
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ.primitiveCharacter η := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hp : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    simpa only [DirichletCharacter.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff
        (χ := χ.primitiveCharacter) χ.conductor_dvd_level).symm
  simp only [LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi]
  rw [schi_eq_primitiveCharacter hq χ P X η hqP]
  by_cases hχ : χ = 1
  · have hχp := hp.mpr hχ
    simp only [hχ, hχp, ite_true]
  · have hχp : χ.primitiveCharacter ≠ 1 := fun h => hχ (hp.mp h)
    simp only [hχ, hχp, ite_false]

/-- P0015 page 362 display 6.5. The norm over the smaller induced character arc
is bounded by the corresponding primitive conductor norm. -/
theorem wnorm_le_primitiveCharacter {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (P X : ℝ) (hqP : (q : ℝ) ≤ P) (hX : 0 < X) :
    LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X χ ≤
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X χ.primitiveCharacter := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc0 : (0 : ℝ) < χ.conductor :=
    by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : (χ.conductor : ℝ) ≤ q :=
    by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) χ.conductor_dvd_level
  have hP : 0 ≤ P := le_trans hq0.le hqP
  have hw : P / ((q : ℝ) * X) ≤ P / ((χ.conductor : ℝ) * X) := by
    apply div_le_div_of_nonneg_left hP (by positivity)
    exact mul_le_mul_of_nonneg_right hcq hX.le
  have hcont : Continuous (fun η : ℝ =>
      ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ.primitiveCharacter η‖ ^ 2) := by
    unfold LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi
    split_ifs <;> simp only [Schi, LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T, eC] <;> fun_prop
  unfold LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm
  apply Real.sqrt_le_sqrt
  simp_rw [wchi_eq_primitiveCharacter hq χ P X _ hqP]
  exact intervalIntegral.integral_mono_interval (neg_le_neg hw)
    (by have hn : 0 ≤ P / ((q : ℝ) * X) := div_nonneg hP (mul_pos hq0 hX).le
        linarith) hw (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (hcont.intervalIntegrable _ _)

/-- P0015 page 362 displays 6.4 to 6.6. One mixed W integral is bounded by
the product of the inducing primitive character norms. -/
theorem mixed_wchi_integral_le {q : ℕ} (hq : 1 ≤ q)
    (χ ψ : DirichletCharacter ℂ q) (P X : ℝ) (hqP : (q : ℝ) ≤ P)
    (hX : 0 < X) (n : ℤ) :
    ‖∫ η in (-(P / ((q : ℝ) * X)))..(P / ((q : ℝ) * X)),
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η * eC (-(η * n))‖ ≤
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X χ.primitiveCharacter *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X ψ.primitiveCharacter := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hP : 0 ≤ P := le_trans hq0.le hqP
  let A : ℝ := P / ((q : ℝ) * X)
  have hA : -A ≤ A := by
    have h : 0 ≤ A := div_nonneg hP (mul_pos hq0 hX).le
    linarith
  have hc (ρ : DirichletCharacter ℂ q) :
      Continuous (LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ρ) := by
    unfold LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi
    split_ifs <;> simp only [Schi, LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.T, eC] <;> fun_prop
  have hm (ρ : DirichletCharacter ℂ q) :
      MeasureTheory.MemLp (LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ρ) 2
        (MeasureTheory.volume.restrict (Set.Ioc (-A) A)) := by
    apply (MeasureTheory.memLp_two_iff_integrable_sq_norm
      ((hc ρ).aestronglyMeasurable)).mpr
    exact ((hc ρ).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-A) A))
    (f := LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ)
    (g := LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ)
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (by simpa using hm χ) (by simpa using hm ψ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hi : ‖∫ η in (-A)..A,
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η * eC (-(η * n))‖ ≤
      ∫ η in (-A)..A,
        ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η‖ *
          ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η‖ := by
    rw [intervalIntegral.integral_of_le hA, intervalIntegral.integral_of_le hA]
    apply MeasureTheory.norm_integral_le_of_norm_le ((hm χ).norm.integrable_mul (hm ψ).norm)
    exact Filter.Eventually.of_forall (fun η => by
      simp only [norm_mul, LeanLab.ExceptionalSet.U1539.norm_eC, mul_one, Pi.mul_apply]
      exact le_rfl)
  have hbound : ‖∫ η in (-A)..A,
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η * eC (-(η * n))‖ ≤
      LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X χ *
        LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wnorm P X ψ := by
    apply hi.trans
    change (∫ η in (-A)..A,
        ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η‖ *
          ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η‖) ≤
      Real.sqrt (∫ η in (-A)..A,
        ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X χ η‖ ^ 2) *
      Real.sqrt (∫ η in (-A)..A,
        ‖LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.Wchi P X ψ η‖ ^ 2)
    simpa only [intervalIntegral.integral_of_le hA] using hcs
  exact hbound.trans (mul_le_mul (wnorm_le_primitiveCharacter hq χ P X hqP hX)
    (wnorm_le_primitiveCharacter hq ψ P X hqP hX) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))

end LeanLab.ExceptionalSet.Task694

-- Transplant of the proved chain behind `mv_remainder_66_68`.  The lab modules that prove
-- that leaf (`UpJ200/Lemma2MV/Remainder66Split` and its siblings) all import this file, so
-- the one import exception would cycle; the chain is therefore copied below as private
-- declarations of this file.  No statement of this file changes, and no new definition,
-- axiom or sorry is introduced.
namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC Sp majorArcs)
/-! ### Definitions, each a display of P0015 -/

/-! ### Display (6.7), proved -/

/-- `conj e(x) = e(-x)`, used for `|T(η)|²` in P0015 display (6.7), page 362. -/
private lemma rem66_eC_conj (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- `e(x+y) = e(x) e(y)`, used in P0015 displays (6.1) and (6.7), pages 361 and 362. -/
private lemma rem66_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `e` is continuous, for the integrals of P0015 display (6.7), page 362. -/
private lemma rem66_continuous_eC : Continuous eC := by
  unfold eC; fun_prop

/-- `e(m) = 1` for an integer `m`, the periodicity behind P0015 display (6.7), page 362. -/
private lemma rem66_eC_int (m : ℤ) : eC m = 1 := by
  unfold eC
  have : 2 * (π : ℂ) * Complex.I * ((m : ℝ) : ℂ) = m * (2 * π * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- `∫_0^1 e(kη) dη = [k = 0]`, the orthogonality behind P0015 display (6.7), page 362. -/
private lemma rem66_integral_eC_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, eC (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * (π : ℂ) * Complex.I * k) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    have h1 : (fun α : ℝ => eC (k * α)) =
        fun α : ℝ => Complex.exp ((2 * (π : ℂ) * Complex.I * k) * α) := by
      funext α; unfold eC; congr 1; push_cast; ring
    rw [h1, integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * (π : ℂ) * Complex.I * k) = 1 := by
      have := rem66_eC_int k; unfold eC at this; rw [← this]; congr 1
    simp [h2]

/-- `|T(η)|²` has period `1`, P0015 display (6.7), page 362. -/
private lemma rem66_T_periodic (P X : ℝ) : Function.Periodic (fun η => ‖T P X η‖ ^ 2) 1 := by
  intro η
  simp only [T]
  congr 2
  refine sum_congr rfl (fun m _ => ?_)
  rw [add_mul, one_mul, rem66_eC_add]
  rw [show eC (m : ℝ) = 1 from by exact_mod_cast rem66_eC_int (m : ℤ), mul_one]

/-- `T` is continuous, P0015 page 361. -/
private lemma rem66_T_cont (P X : ℝ) : Continuous (fun η => T P X η) := by
  unfold T
  have := rem66_continuous_eC
  fun_prop

/-- Parseval for `T`, P0015 display (6.7), page 362: `∫_0^1 |T(η)|² dη = Σ_{P<n≤X} 1`. -/
private lemma rem66_T_parseval (P X : ℝ) :
    ∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 = ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) := by
  set I := Ioc ⌊P⌋₊ ⌊X⌋₊
  have hpt : ∀ η : ℝ, ((‖T P X η‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ I, ∑ k ∈ I, eC ((((m : ℤ) - k : ℤ) : ℝ) * η) := by
    intro η
    push_cast
    rw [← Complex.mul_conj', T, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun k _ => ?_))
    rw [rem66_eC_conj, ← rem66_eC_add]; congr 1; ring
  have hc : ((∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 : ℝ) : ℂ) = (I.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    have hint : ∀ m k : ℕ, IntervalIntegrable
        (fun η : ℝ => eC ((((m : ℤ) - k : ℤ) : ℝ) * η)) MeasureTheory.volume 0 1 := by
      intro m k
      have := rem66_continuous_eC
      exact (by fun_prop : Continuous (fun η : ℝ => eC ((((m : ℤ) - k : ℤ) : ℝ) * η))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum (fun m _ => by
      have := rem66_continuous_eC
      exact (by fun_prop : Continuous (fun η : ℝ => ∑ k ∈ I, eC ((((m : ℤ) - k : ℤ) : ℝ) * η))).intervalIntegrable 0 1)]
    simp_rw [intervalIntegral.integral_finsetSum (fun k _ => hint _ k), rem66_integral_eC_int]
    simp [sub_eq_zero]
  exact_mod_cast hc

/-- P0015 display (6.7), page 362, PROVED.
`∫_{-1/qQ}^{1/qQ} |T(η)|² dη ≤ ∫_0^1 |T(η)|² dη = Σ_{P<n≤X} 1 ≤ X`, for `2/(qQ) ≤ 1`. -/
private theorem rem66_T_L2 (P X : ℝ) (q : ℕ) (hq : 1 ≤ q) (hP : 0 ≤ P) (hX : 0 < X) (hPX : 2 * P ≤ X) :
    ∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2 ≤ X := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : 0 ≤ P / (q * X) := by positivity
  have ha : P / (q * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcont : Continuous (fun η => ‖T P X η‖ ^ 2) := by
    have := rem66_T_cont P X; fun_prop
  calc ∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2
      ≤ ∫ η in (-(1 / 2 : ℝ))..(1 / 2), ‖T P X η‖ ^ 2 := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ha ?_
          (hcont.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall (fun η => by positivity)
    _ = ∫ η in (0 : ℝ)..1, ‖T P X η‖ ^ 2 := by
        have := (rem66_T_periodic P X).intervalIntegral_add_eq (-(1 / 2)) 0
        norm_num at this ⊢
        exact this
    _ = ((Ioc ⌊P⌋₊ ⌊X⌋₊).card : ℝ) := rem66_T_parseval P X
    _ ≤ X := by
        rw [Nat.card_Ioc]
        calc ((⌊X⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ X := Nat.floor_le hX.le

/-! ### Display (6.6), proved -/

/-- `|e(x)| = 1`, used in the Cauchy Schwarz step of P0015 display (6.6), page 362. -/
private lemma rem66_norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (π : ℂ) * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- P0015 page 361, the harmless condition `p > P`: for `q ≤ P` every prime `p > P` is prime to
`q`, so `W(χ,η) = W(χ*,η)` with `χ*` the primitive character inducing `χ`. PROVED. -/
private lemma rem66_wchi_primitive (P X : ℝ) {q : ℕ} (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P)
    (χ : DirichletCharacter ℂ q) (η : ℝ) :
    Wchi P X χ η = Wchi P X χ.primitiveCharacter η := by
  have : NeZero q := ⟨by omega⟩
  have hone : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    have : NeZero q := ⟨by omega⟩
    exact DirichletCharacter.changeLevel_eq_one_iff _
  have hS : Schi P X χ η = Schi P X χ.primitiveCharacter η := by
    unfold Schi
    refine sum_congr rfl (fun p hp => ?_)
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hPp : ⌊P⌋₊ < p := (mem_Ioc.mp hpI).1
    have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    have hcop : Nat.Coprime p q := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hic : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have := χ.primitiveCharacter_apply_of_isCoprime hic
    push_cast at this
    rw [this]
  unfold Wchi
  rw [hS]
  by_cases h : χ = 1
  · simp only [h, hone.mp h, ite_true]
  · have h' : ¬ χ.primitiveCharacter = 1 := fun h' => h (hone.mpr h')
    simp only [h, h', ite_false]

/-- `W(χ,η)` is continuous in `η`, P0015 page 361. -/
private lemma rem66_wchi_cont (P X : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Continuous (fun η => Wchi P X χ η) := by
  unfold Wchi Schi
  have := rem66_continuous_eC
  have := rem66_T_cont P X
  split_ifs <;> fun_prop

/-- The Cauchy Schwarz inequality on an interval, used in P0015 display (6.6), page 362. -/
private lemma rem66_cs_real (a b : ℝ) (hab : a ≤ b) (u v : ℝ → ℝ) (hu : Continuous u)
    (hv : Continuous v) :
    ∫ x in a..b, u x * v x ≤
      Real.sqrt (∫ x in a..b, u x ^ 2) * Real.sqrt (∫ x in a..b, v x ^ 2) := by
  set A := ∫ x in a..b, u x ^ 2
  set B := ∫ x in a..b, v x ^ 2
  set C := ∫ x in a..b, u x * v x
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, (t * u x - v x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have hexp : ∫ x in a..b, (t * u x - v x) ^ 2 = t ^ 2 * A - 2 * t * C + B := by
      have e : (fun x => (t * u x - v x) ^ 2) =
          fun x => (t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) + v x ^ 2 := by
        funext x; ring
      rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
    linarith [hexp ▸ h0]
  have hC2 : C ^ 2 ≤ A * B := by
    rcases hA.lt_or_eq with hA' | hA'
    · have := hquad (C / A)
      have e : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp; ring
      rw [e, sub_nonneg, div_le_iff₀ hA'] at this
      linarith
    · by_contra hcon
      have hC0 : C ≠ 0 := by
        intro h; rw [h, ← hA'] at hcon; simp at hcon
      have := hquad ((B + 1) / C)
      rw [← hA'] at this
      have e : ((B + 1) / C) ^ 2 * 0 - 2 * ((B + 1) / C) * C + B = -B - 2 := by
        field_simp; ring
      rw [e] at this
      linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- Cauchy Schwarz for `∫ f g e(-nη) dη`, the form used in P0015 display (6.6), page 362. -/
private lemma rem66_cs_complex (a b : ℝ) (hab : a ≤ b) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (n : ℕ) :
    ‖∫ η in a..b, f η * g η * eC (-(η * n))‖ ≤
      Real.sqrt (∫ η in a..b, ‖f η‖ ^ 2) * Real.sqrt (∫ η in a..b, ‖g η‖ ^ 2) := by
  calc ‖∫ η in a..b, f η * g η * eC (-(η * n))‖
      ≤ ∫ η in a..b, ‖f η * g η * eC (-(η * n))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ η in a..b, ‖f η‖ * ‖g η‖ := by
        refine intervalIntegral.integral_congr (fun η _ => ?_)
        simp only [norm_mul, rem66_norm_eC, mul_one]
    _ ≤ _ := rem66_cs_real a b hab _ _ (by fun_prop) (by fun_prop)

/-- P0015 display (6.5) and page 362: for the conductor `r ∣ q`, `1/(qQ) ≤ 1/(rQ)`, so
`(∫_{-1/qQ}^{1/qQ} |W(χ,η)|² dη)^{1/2} ≤ W(χ*)`, using `W(χ,η) = W(χ*,η)`. -/
private lemma rem66_wnorm_mono (P X : ℝ) {q : ℕ} (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X)
    (χ : DirichletCharacter ℂ q) :
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖Wchi P X χ η‖ ^ 2) ≤
      Wnorm P X χ.primitiveCharacter := by
  have : NeZero q := ⟨by omega⟩
  unfold Wnorm
  apply Real.sqrt_le_sqrt
  have hr : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hrq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have hr1 : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast hr
  have hrq' : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hrq
  have ha0 : 0 ≤ P / (q * X) := by positivity
  have hle : P / (q * X) ≤ P / (χ.conductor * X) := by
    apply div_le_div_of_nonneg_left hP.le (by positivity)
    exact mul_le_mul_of_nonneg_right hrq' hX.le
  have hcont : Continuous (fun η => ‖Wchi P X χ.primitiveCharacter η‖ ^ 2) := by
    have := rem66_wchi_cont P X χ.primitiveCharacter; fun_prop
  have heq : (fun η => ‖Wchi P X χ η‖ ^ 2) =
      fun η => ‖Wchi P X χ.primitiveCharacter η‖ ^ 2 := by
    funext η; rw [rem66_wchi_primitive P X hq hqP χ η]
  rw [heq]
  refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) hle ?_
    (hcont.intervalIntegrable _ _)
  exact Filter.Eventually.of_forall (fun η => by positivity)

/-- P0015 display (6.6), page 362, the first sum, PROVED. Cauchy Schwarz on
`∫ T(η) W(χ,η) e(-nη) dη`, together with `W(χ,η) = W(χ*,η)` for primes `p > P ≥ q`,
`1/(qQ) ≤ 1/(rQ)` for the conductor `r ∣ q`, and `|μ(q)| = μ(q)²`. -/
private theorem rem66_cs_second (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X) :
    ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n))))‖ ≤
      2 * Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2) *
        ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) := by
  classical
  have : NeZero q := ⟨by omega⟩
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have ha : -(P / (q * X)) ≤ P / (q * X) := by
    have : 0 ≤ P / (q * X) := by positivity
    linarith
  set T2 := Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2)
  have hT2 : 0 ≤ T2 := Real.sqrt_nonneg _
  have hI : ∀ χ : DirichletCharacter ℂ q,
      ‖∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Wchi P X χ η * eC (-(η * n))‖ ≤
        T2 * Wnorm P X χ.primitiveCharacter := fun χ =>
    (rem66_cs_complex _ _ ha _ _ (rem66_T_cont P X) (rem66_wchi_cont P X χ) n).trans
      (mul_le_mul_of_nonneg_left (rem66_wnorm_mono P X hq hqP hX χ) hT2)
  have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 := by
    rw [← Int.cast_abs, ← Int.cast_pow, ArithmeticFunction.abs_moebius,
      ArithmeticFunction.moebius_sq]
  have hmu : ‖(2 * ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℂ) ^ 2))‖ =
      2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast, habs]
    norm_num
    ring

  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, norm_mul, hmu]
  calc 2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
        ‖∑ χ : DirichletCharacter ℂ q, (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) *
          ∫ η in (-(P / (q * X)))..(P / (q * X)), T P X η * Wchi P X χ η * eC (-(η * n))‖
      ≤ 2 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
        ∑ χ : DirichletCharacter ℂ q, ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ *
          (T2 * Wnorm P X χ.primitiveCharacter) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => ?_))
        rw [norm_mul ((∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))))]
        exact mul_le_mul_of_nonneg_left (hI χ) (norm_nonneg _)
    _ = _ := by
        simp only [mul_sum]
        refine sum_congr rfl (fun χ _ => by ring)

/-- P0015 display (6.6), page 362, the second sum, PROVED. Cauchy Schwarz on
`∫ W(χ,η) W(χ',η) e(-nη) dη`, with `W(χ,η) = W(χ*,η)` and `1/(qQ) ≤ 1/(rQ)`. -/
private theorem rem66_cs_third (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hX : 0 < X) :
    ‖(1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ ≤ (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
  classical
  have : NeZero q := ⟨by omega⟩
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  have hP : 0 < P := lt_of_lt_of_le (by exact_mod_cast hq) hqP
  have ha : -(P / (q * X)) ≤ P / (q * X) := by
    have : 0 ≤ P / (q * X) := by positivity
    linarith
  have hI : ∀ χ χ' : DirichletCharacter ℂ q,
      ‖∫ η in (-(P / (q * X)))..(P / (q * X)), Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))‖ ≤
        Wnorm P X χ.primitiveCharacter * Wnorm P X χ'.primitiveCharacter := fun χ χ' =>
    (rem66_cs_complex _ _ ha _ _ (rem66_wchi_cont P X χ) (rem66_wchi_cont P X χ') n).trans
      (mul_le_mul (rem66_wnorm_mono P X hq hqP hX χ) (rem66_wnorm_mono P X hq hqP hX χ')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hphi : ‖(1 / ((q.totient : ℂ) ^ 2))‖ = 1 / (q.totient : ℝ) ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_one]

  simp only [finsum_eq_sum_of_fintype]
  rw [norm_mul, hphi]
  gcongr
  refine (norm_sum_le _ _).trans (sum_le_sum (fun χ _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun χ' _ => ?_))
  rw [norm_mul ((∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))))]
  exact (mul_le_mul_of_nonneg_left (hI χ χ') (norm_nonneg ((∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) *
    (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))))).trans (le_of_eq (by ring))

/-! ### Displays (6.1) to (6.4) -/

/-- Orthogonality of the characters mod `q`, used for P0015 page 361 before (6.1):
`Σ_χ χ̄(h) χ(b) = φ(q)` if `h = b` and `0` otherwise, for a unit `b`. -/
private lemma rem66_char_orth {q : ℕ} [NeZero q] (h : ZMod q) {b : ZMod q} (hb : IsUnit b) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ h * χ b = if h = b then (q.totient : ℂ) else 0 := by
  by_cases hh : IsUnit h
  · have hinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ h = χ h⁻¹ := by
      intro χ
      rw [MulChar.inv_apply_eq_inv']
      have h1 : χ h * χ h⁻¹ = 1 := by
        rw [← map_mul, ZMod.mul_inv_of_unit h hh, map_one]
      exact inv_eq_of_mul_eq_one_right h1
    simp_rw [hinv]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hh b
  · have h0 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ h = 0 := by
      intro χ; rw [MulChar.inv_apply_eq_inv', χ.map_nonunit hh, inv_zero]
    simp only [h0, zero_mul, sum_const_zero]
    rw [ite_eq_right_iff.mpr]; rintro rfl; exact absurd hb hh

/-- P0015 page 361, the display before (6.1), PROVED: for `b` prime to `q`,
`e(b/q) = φ(q)⁻¹ Σ_χ χ(b) τ(χ̄)`, used with `b = pa`. -/
private theorem rem66_expand_61 (q : ℕ) (hq : 1 ≤ q) (b : ℕ) (hb : Nat.Coprime b q) :
    eC ((b : ℝ) / q) =
      1 / (q.totient : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hφ : (q.totient : ℂ) ≠ 0 := by
    have := Nat.totient_pos.mpr (show 0 < q by omega); exact_mod_cast this.ne'
  have hbu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb

  have hin : ∀ h ∈ range q, ∑ χ : DirichletCharacter ℂ q,
      χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q)) =
      (if h = b % q then (q.totient : ℂ) else 0) * eC ((h : ℝ) / q) := by
    intro h hh
    have hlt : h < q := mem_range.mp hh
    rw [show (fun χ : DirichletCharacter ℂ q =>
        χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q))) =
        fun χ => (χ⁻¹ (h : ZMod q) * χ (b : ZMod q)) * eC ((h : ℝ) / q) by
      funext χ; push_cast; ring_nf]
    rw [← sum_mul, rem66_char_orth _ hbu]
    congr 1
    have : ((h : ZMod q) = (b : ZMod q)) ↔ h = b % q := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt]
    simp only [this]
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) *
      ∑ h ∈ range q, χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) =
      ∑ h ∈ range q, ∑ χ : DirichletCharacter ℂ q,
        χ (b : ZMod q) * (χ⁻¹ (h : ZMod q) * eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q)) := by
    simp_rw [mul_sum]; exact sum_comm
  rw [hsum, sum_congr rfl hin]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq' (range q) (b % q)]
  simp only [mem_range, Nat.mod_lt b (show 0 < q by omega), ite_true]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hφ, one_mul]
  have hdiv : (b : ℝ) / q = ((b / q : ℕ) : ℝ) + ((b % q : ℕ) : ℝ) / q := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hb' : (b : ℝ) = ((b / q : ℕ) : ℝ) * q + ((b % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' b q).symm
    rw [hb']
    field_simp
  rw [hdiv, rem66_eC_add]
  rw [show eC ((b / q : ℕ) : ℝ) = 1 from by exact_mod_cast rem66_eC_int ((b / q : ℕ) : ℤ), one_mul]

/-- `Σ_{k<m} e(k/m) = [m = 1]`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_geom (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, eC ((k : ℝ) / m) = if m = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1; simp [eC]
  · have hm0 : m ≠ 0 := by omega
    have hz := Complex.isPrimitiveRoot_exp m hm0
    have hk : ∀ k : ℕ, eC ((k : ℝ) / m) = (Complex.exp (2 * π * Complex.I / m)) ^ k := by
      intro k
      rw [← Complex.exp_nat_mul]; unfold eC; congr 1; push_cast; ring
    simp_rw [hk]
    exact hz.geom_sum_eq_zero (by omega)

/-- `Σ_{d ∣ g} μ(d) = [g = 1]`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_sum_moebius (g : ℕ) :
    ∑ d ∈ g.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 : ((∑ d ∈ g.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ((if g = 1 then 1 else 0 : ℤ) : ℂ) := by rw [h]
  push_cast at h2
  exact h2

/-- `Σ_{h<q, d ∣ h} e(h/q) = [d = q]` for `d ∣ q`, used for Lemma 5.2 of P0015, page 358. -/
private lemma rem66_dvd_sum (q d : ℕ) (hq : 1 ≤ q) (hd : d ∣ q) :
    ∑ h ∈ (range q).filter (fun h => d ∣ h), eC ((h : ℝ) / q) = if d = q then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hm0 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have e1 : ∑ h ∈ (range (d * m)).filter (fun h => d ∣ h), eC ((h : ℝ) / (d * m : ℕ)) =
      ∑ k ∈ range m, eC ((k : ℝ) / m) := by
    symm
    refine Finset.sum_nbij (fun k => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_filter, mem_range]
      rw [mem_range] at hk
      exact ⟨Nat.mul_lt_mul_of_pos_left hk hd0, dvd_mul_right d k⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hd0 hab
    · intro h hh
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hh
      obtain ⟨hlt, k, rfl⟩ := hh
      refine ⟨k, ?_, rfl⟩
      simp only [mem_coe, mem_range]
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro k _
      congr 1
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast; field_simp
  rw [e1, rem66_geom m hm0]
  congr 1
  apply propext
  constructor
  · rintro rfl; simp
  · intro h; exact (Nat.mul_eq_left hd0.ne').mp h.symm |> fun h' => by omega

/-- P0015 Lemma 5.2, page 358, for the principal character, PROVED.
`τ(χ̄₀) = c_q(1) = μ(q)`, the case `r = 1` of Lemma 5.2, equally (5.2) with `m = 1`; by
`Σ_{d ∣ (h,q)} μ(d) = [(h,q) = 1]` and `Σ_{k<m} e(k/m) = [m = 1]`. -/
private theorem rem66_tau_principal (q : ℕ) (hq : 1 ≤ q) :
    (∑ hr66 ∈ Finset.range (q), ((1 : DirichletCharacter ℂ q)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  rw [inv_one]

  have h1 : ∀ h ∈ range q, (1 : DirichletCharacter ℂ q) (h : ZMod q) *
      eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) =
      ∑ d ∈ (Nat.gcd h q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * eC ((h : ℝ) / q) := by
    intro h _
    rw [← sum_mul, rem66_sum_moebius]
    have e : eC ((h : ℝ) * ((1 : ℤ) : ℝ) / q) = eC ((h : ℝ) / q) := by push_cast; rw [mul_one]
    rw [e]
    by_cases hc : Nat.Coprime h q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime h q).mpr hc)]
      have hc' : Nat.gcd h q = 1 := hc
      simp [hc']
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      have hc' : Nat.gcd h q ≠ 1 := hc
      simp [hc']
  rw [sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (fun h => d ∣ h))]
  · simp_rw [← mul_sum]
    rw [sum_congr rfl (fun d hd => by rw [rem66_dvd_sum q d hq (Nat.dvd_of_mem_divisors hd)])]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' q.divisors q]
    simp only [Nat.mem_divisors, dvd_refl, ne_eq, true_and]
    rw [if_pos (by omega)]
  · intro h d
    simp only [mem_range, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hg : Nat.gcd h q ≠ 0 := (Nat.gcd_pos_of_pos_right h (by omega)).ne'
    constructor
    · rintro ⟨hh, ⟨hdh, hdq⟩, _⟩; exact ⟨⟨hh, hdh⟩, hdq, by omega⟩
    · rintro ⟨⟨hh, hdh⟩, hdq, _⟩; exact ⟨hh, ⟨hdh, hdq⟩, hg⟩

/-- P0015 displays (6.1) and (6.2), page 361, PROVED from the expansion of `e(pa/q)` and
Lemma 5.2. Since every prime `p > P ≥ q` is prime to `q`,
`S(a/q + η) = φ(q)⁻¹ Σ_χ χ(a) τ(χ̄) S(χ,η)`, (6.1); then `S(χ₀,η) = T(η) + W(χ₀,η)` and
`τ(χ̄₀) = μ(q)` give (6.2). No exceptional term is split off, as `W(χ,η)` here keeps it. -/
private theorem rem66_expand_62 (P X : ℝ) (q : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (a : ℕ)
    (ha : Nat.Coprime a q) (η : ℝ) :
    Sp P X ((a : ℝ) / q + η) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) * T P X η +
        1 / (q.totient : ℂ) *
          ∑ᶠ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Wchi P X χ η := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hqf : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
  rw [finsum_eq_sum_of_fintype]
  have hstep : Sp P X ((a : ℝ) / q + η) = 1 / (q.totient : ℂ) *
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Schi P X χ η := by
    unfold Sp Schi
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
    have hPp : ⌊P⌋₊ < p := (mem_Ioc.mp hpI).1
    have hcop : Nat.Coprime p q := by
      rw [Nat.Prime.coprime_iff_not_dvd hpp]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have he : eC (((a : ℝ) / q + η) * p) = eC (((p * a : ℕ) : ℝ) / q) * eC (η * p) := by
      rw [← rem66_eC_add]; congr 1; push_cast; ring
    rw [he, rem66_expand_61 q hq (p * a) (Nat.coprime_mul_iff_left.mpr ⟨hcop, ha⟩), mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl (fun χ _ => ?_)
    push_cast
    rw [map_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hstep]
  have hS : ∀ χ : DirichletCharacter ℂ q,
      Schi P X χ η = Wchi P X χ η + if χ = 1 then T P X η else 0 := by
    intro χ; unfold Wchi; ring
  simp_rw [hS, mul_add, sum_add_distrib]
  have hone : ∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (if χ = 1 then T P X η else 0) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * T P X η := by
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq' univ (1 : DirichletCharacter ℂ q)]
    simp only [mem_univ, ite_true]
    have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [MulChar.one_apply hu, rem66_tau_principal q hq, one_mul]
  rw [hone]
  ring

/-- `S(α)` of P0015 display (2.2) is continuous. -/
private lemma rem66_Sp_cont (P X : ℝ) : Continuous (fun α => Sp P X α) := by
  unfold Sp
  have := rem66_continuous_eC
  fun_prop

/-- `e(-(a/q + η)n) = e(-an/q) e(-ηn)`, P0015 display (6.4), page 362. -/
private lemma rem66_eC_split (a q : ℕ) (n : ℕ) (η : ℝ) :
    eC (-(((a : ℝ) / q + η) * n)) = eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q) * eC (-(η * n)) := by
  rw [← rem66_eC_add]; congr 1; push_cast; ring

/-- `Σ'_a χ(a) e(am/q) = c_χ(m)`, the sum over `a` in P0015 display (6.4), page 362, since
`χ(a) = 0` off the reduced residues. -/
private lemma rem66_coprime_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℤ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        χ (a : ZMod q) * eC ((a : ℝ) * m / q) = (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) := by

  refine Finset.sum_filter_of_ne (fun a _ h => ?_)
  by_contra hc
  apply h
  have : ¬ IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]; exact hc
  rw [χ.map_nonunit this, zero_mul]

/-- P0015 displays (6.3) and (6.4), page 362, PROVED from (6.2): square (6.2), multiply by
`e(-nα) = e(-na/q) e(-nη)`, integrate over `|η| ≤ 1/(qQ)` and sum over reduced `a`. -/
private theorem rem66_expand_64 (P X : ℝ) (q n : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
    (∑ a ∈ (range (q)).filter (fun a => Nat.Coprime a (q)),
    ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))),
      Sp (P) (X) ((a : ℝ) / (q) + η) ^ 2 * eC (-(((a : ℝ) / (q) + η) * (n)))) =
      mainWeight q n * arcIntegral P X q n + (2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n)))) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set c := P / (q * X)
  set A := (range q).filter (fun a => Nat.Coprime a q)
  set μq : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ)
  set φq : ℂ := (q.totient : ℂ)
  set E : ℕ → ℂ := fun a => eC ((a : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / q)
  set τ : DirichletCharacter ℂ q → ℂ := fun χ => (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))
  have hTc := rem66_T_cont P X
  have hWc := fun χ : DirichletCharacter ℂ q => rem66_wchi_cont P X χ
  have hec := rem66_continuous_eC
  have key : ∀ a ∈ A, ∫ η in (-c)..c, Sp P X ((a : ℝ) / q + η) ^ 2 * eC (-(((a : ℝ) / q + η) * n)) =
      μq ^ 2 / φq ^ 2 * E a * (∫ η in (-c)..c, T P X η ^ 2 * eC (-(η * n))) +
      2 * μq / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q) * E a) * τ χ *
        (∫ η in (-c)..c, T P X η * Wchi P X χ η * eC (-(η * n))) +
      1 / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' *
          (∫ η in (-c)..c, Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))) := by
    intro a ha
    have hcop : Nat.Coprime a q := (mem_filter.mp ha).2
    have hpt : ∀ η : ℝ, Sp P X ((a : ℝ) / q + η) ^ 2 * eC (-(((a : ℝ) / q + η) * n)) =
        μq ^ 2 / φq ^ 2 * E a * (T P X η ^ 2 * eC (-(η * n))) +
        2 * μq / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, (χ (a : ZMod q) * E a) * τ χ *
          (T P X η * Wchi P X χ η * eC (-(η * n))) +
        1 / φq ^ 2 * ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' *
            (Wchi P X χ η * Wchi P X χ' η * eC (-(η * n))) := by
      intro η
      rw [rem66_expand_62 P X q hq hqP a hcop η, finsum_eq_sum_of_fintype, rem66_eC_split]
      set B := ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * Wchi P X χ η
      set e := eC (-(η * n))
      have h1 : (μq / φq * T P X η + 1 / φq * B) ^ 2 * (E a * e) =
          μq ^ 2 / φq ^ 2 * E a * (T P X η ^ 2 * e) + 2 * μq / φq ^ 2 * (B * (T P X η * E a * e)) +
            1 / φq ^ 2 * (B * B * (E a * e)) := by ring
      have h2 : B * (T P X η * E a * e) = ∑ χ : DirichletCharacter ℂ q,
          (χ (a : ZMod q) * E a) * τ χ * (T P X η * Wchi P X χ η * e) := by
        rw [sum_mul]; refine sum_congr rfl (fun χ _ => by simp only [τ]; ring)
      have h3 : B * B * (E a * e) = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
          ((χ * χ') (a : ZMod q) * E a) * τ χ * τ χ' * (Wchi P X χ η * Wchi P X χ' η * e) := by
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl (fun χ _ => ?_)
        rw [sum_mul]
        refine sum_congr rfl (fun χ' _ => ?_)
        simp only [τ, MulChar.mul_apply]; ring
      rw [h1, h2, h3]
    have hi : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable f MeasureTheory.volume (-c) c :=
      fun f hf => hf.intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun η _ => hpt η)]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun χ _ => hi _ (by fun_prop)),
      intervalIntegral.integral_finsetSum (fun χ _ => hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul]
    congr 2
    refine sum_congr rfl (fun χ _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun χ' _ => hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul]
  unfold mainWeight arcIntegral ramanujan
  simp only [finsum_eq_sum_of_fintype]
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib]
  congr 1
  congr 1
  · rw [← sum_mul, ← mul_sum]
    congr 2
    simp only [μq, φq]
    push_cast
    ring
  · rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl (fun χ _ => ?_)
    rw [← sum_mul, ← sum_mul, rem66_coprime_sum]
  · rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl (fun χ _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun χ' _ => ?_)
    rw [← sum_mul, ← sum_mul, ← sum_mul, rem66_coprime_sum]

/-! ### The arc decomposition, page 355 and (6.4) -/

/-- The major arcs are even mod 1, P0015 page 355: `α ∈ 𝔐` iff `α + 1 ∈ 𝔐`. -/
private lemma rem66_majorArcs_add_one (P X α : ℝ) : α ∈ majorArcs P X ↔ α + 1 ∈ majorArcs P X := by
  constructor
  · rintro ⟨q, a, h1, h2, h3, h4⟩
    refine ⟨q, a + q, h1, h2, ?_, ?_⟩
    · rw [Int.gcd_comm] at h3 ⊢
      simpa [Int.gcd_comm] using h3
    · convert h4 using 2; push_cast; ring
  · rintro ⟨q, a, h1, h2, h3, h4⟩
    refine ⟨q, a - q, h1, h2, ?_, ?_⟩
    · simpa [Int.gcd_comm] using h3
    · convert h4 using 2; push_cast; ring

/-- The union `𝔐` of P0015 page 355 is measurable. -/
private lemma rem66_majorArcs_meas (P X : ℝ) : MeasurableSet (majorArcs P X) := by
  have : majorArcs P X = ⋃ q : ℕ, ⋃ a : ℤ,
      {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} := by
    ext α; simp [majorArcs]
  rw [this]
  refine MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_))
  by_cases h : 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1
  · have e : {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} =
        {α : ℝ | |q * α - a| ≤ P / X} := by
      ext α; simp [h.1, h.2.1, h.2.2]
    rw [e]
    exact measurableSet_le (by fun_prop) measurable_const
  · have e : {α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a q = 1 ∧ |q * α - a| ≤ P / X} = ∅ := by
      ext α; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h'; exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    rw [e]; exact MeasurableSet.empty

/-- `α ∈ 𝔐(q,a)` iff `|qα - a| ≤ P/X`, P0015 page 355. -/
private lemma rem66_arc_iff (P X : ℝ) (q a : ℕ) (hq : 1 ≤ q) (α : ℝ) :
    α ∈ (Set.Icc (((a) : ℝ) / (q) - (P) / ((q) * (X))) (((a) : ℝ) / (q) + (P) / ((q) * (X)))) ↔ |(q : ℝ) * α - a| ≤ P / X := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (a : ℝ) / q - P / (q * X) = ((a : ℝ) - P / X) / q := by
    rw [sub_div, div_div, mul_comm X]
  have e2 : (a : ℝ) / q + P / (q * X) = ((a : ℝ) + P / X) / q := by
    rw [add_div, div_div, mul_comm X]

  rw [Set.mem_Icc, e1, e2, div_le_iff₀ hq0, le_div_iff₀ hq0, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- P0015 page 355, PROVED: the major arcs are non overlapping, since for distinct reduced
fractions `|a/q - a'/q'| ≥ 1/(qq') > 1/(qQ) + 1/(q'Q)` once `8P² ≤ X`. -/
private lemma rem66_arc_disjoint (P X : ℝ) (hP : 1 ≤ P) (hX : 8 * P ^ 2 ≤ X) :
    Set.Pairwise (↑(((Icc 1 ⌊(P)⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q)))))
      (Function.onFun Disjoint (fun i : (Σ _ : ℕ, ℕ) => (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X)))))) := by
  have hX0 : 0 < X := by nlinarith
  rintro ⟨q, a⟩ hi ⟨q', a'⟩ hj hij
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc, mem_filter,
    mem_range] at hi hj
  obtain ⟨⟨hq1, hqN⟩, ha, hca⟩ := hi
  obtain ⟨⟨hq1', hqN'⟩, ha', hca'⟩ := hj
  rw [Function.onFun, Set.disjoint_left]
  intro α h1 h2
  rw [rem66_arc_iff P X q a hq1] at h1
  rw [rem66_arc_iff P X q' a' hq1'] at h2
  have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqN) (Nat.floor_le (by linarith))
  have hqP' : (q' : ℝ) ≤ P := le_trans (by exact_mod_cast hqN') (Nat.floor_le (by linarith))
  set u := P / X with hu
  have hu0 : 0 < u := by positivity
  have hPu : P * u ≤ 1 / 8 := by
    rw [hu, mul_div_assoc', div_le_iff₀ hX0]; nlinarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hq0' : (0 : ℝ) ≤ q' := by positivity
  rw [abs_le] at h1 h2
  have hlt : |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| < 1 := by
    push_cast
    have e : (a : ℝ) * q' - a' * q = q * (q' * α - a') - q' * (q * α - a) := by ring
    rw [e, abs_lt]
    have b1 : (q : ℝ) * (q' * α - a') ≤ q * u := mul_le_mul_of_nonneg_left h2.2 hq0
    have b2 : -(q * u) ≤ (q : ℝ) * (q' * α - a') := by nlinarith [h2.1]
    have b3 : (q' : ℝ) * (q * α - a) ≤ q' * u := mul_le_mul_of_nonneg_left h1.2 hq0'
    have b4 : -(q' * u) ≤ (q' : ℝ) * (q * α - a) := by nlinarith [h1.1]
    have b5 : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have b6 : (q' : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP' hu0.le
    constructor <;> linarith
  have heq : a * q' = a' * q := by
    have hz : ((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) = 0 := by
      have : |(((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) : ℤ)| < 1 := by
        have := hlt
        exact_mod_cast this
      exact Int.abs_lt_one_iff.mp this
    omega
  have hd1 : q ∣ q' := by
    have : q ∣ q' * a := ⟨a', by rw [mul_comm q' a, heq, mul_comm]⟩
    exact (Nat.Coprime.symm hca).dvd_of_dvd_mul_right this
  have hd2 : q' ∣ q := by
    have : q' ∣ q * a' := ⟨a, by rw [mul_comm q a', ← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hca').dvd_of_dvd_mul_right this
  have hqq : q = q' := Nat.dvd_antisymm hd1 hd2
  subst hqq
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) heq
  subst haa
  exact hij rfl

/-- P0015 page 355: on the shifted unit interval `(-2P/X, 1 - 2P/X]` the set `𝔐` is exactly
the union of the arcs `𝔐(q,a)` with `0 ≤ a < q`, once `8P² ≤ X`. PROVED. -/
private lemma rem66_arcs_union (P X : ℝ) (hP : 1 ≤ P) (hX : 8 * P ^ 2 ≤ X) :
    majorArcs P X ∩ Set.Ioc (-(2 * P / X)) (-(2 * P / X) + 1) =
      ⋃ i ∈ ((Icc 1 ⌊(P)⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))), (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X)))) := by
  have hX0 : 0 < X := by nlinarith
  set u := P / X with hu
  have hu0 : 0 < u := by positivity
  have hPu : P * u ≤ 1 / 8 := by
    rw [hu, mul_div_assoc', div_le_iff₀ hX0]; nlinarith
  have h2u : 2 * P / X = 2 * u := by rw [hu]; ring
  rw [h2u]
  ext α
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_iUnion, mem_sigma, mem_Icc,
    mem_filter, mem_range, exists_prop]
  constructor
  · rintro ⟨⟨q, a, hq1, hqP, hg, hb⟩, hlo, hhi⟩
    rw [abs_le, ← hu] at hb
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqu : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have huP : u ≤ P * u := by nlinarith
    have hm1 : (q : ℝ) * (-(2 * u)) < q * α := mul_lt_mul_of_pos_left hlo hq0
    have hm2 : (q : ℝ) * α ≤ q * (-(2 * u) + 1) := mul_le_mul_of_nonneg_left hhi hq0.le
    have hqu1 : u ≤ (q : ℝ) * u := by nlinarith
    have ha0 : (-1 : ℝ) < a := by nlinarith
    have haq : (a : ℝ) < q := by nlinarith
    have ha0' : 0 ≤ a := by
      have : (-1 : ℤ) < a := by exact_mod_cast ha0
      omega
    have haq' : a < q := by exact_mod_cast haq
    refine ⟨⟨q, a.toNat⟩, ⟨⟨hq1, Nat.le_floor hqP⟩, show a.toNat < q by omega, ?_⟩, ?_⟩
    · have : Int.gcd (a.toNat : ℤ) (q : ℤ) = 1 := by rwa [Int.toNat_of_nonneg ha0']
      rwa [Int.gcd_natCast_natCast] at this
    · rw [rem66_arc_iff P X q a.toNat hq1, abs_le]
      have : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
        rw [show ((a.toNat : ℕ) : ℝ) = ((a.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg ha0']
      rw [this, ← hu]; exact hb
  · rintro ⟨⟨q, a⟩, ⟨⟨hq1, hqN⟩, ha, hca⟩, hα⟩
    simp only at hq1 hqN ha hca hα
    rw [rem66_arc_iff P X q a hq1] at hα
    have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqN) (Nat.floor_le (by linarith))
    have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqu : (q : ℝ) * u ≤ P * u := mul_le_mul_of_nonneg_right hqP hu0.le
    have ha1 : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha
    have ha0 : (0 : ℝ) ≤ a := by positivity
    rw [abs_le, ← hu] at hα
    have hq0' : (0 : ℝ) < q := by linarith
    refine ⟨⟨q, a, hq1, hqP, ?_, ?_⟩, ?_, ?_⟩
    · rw [Int.gcd_natCast_natCast]; exact hca
    · rw [abs_le, ← hu]; exact_mod_cast hα
    · by_contra hc
      push_neg at hc
      have : (q : ℝ) * α ≤ q * (-(2 * u)) := mul_le_mul_of_nonneg_left hc hq0'.le
      nlinarith
    · by_contra hc
      push_neg at hc
      have : (q : ℝ) * (-(2 * u) + 1) < q * α := mul_lt_mul_of_pos_left hc hq0'
      nlinarith

/-- For `δ < 1/100` and `X ≥ 64`, `1 ≤ P` and `8P² ≤ X`, with `P = X^{6δ}` of P0015 (2.4). -/
private lemma rem66_P_bounds (δ X : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) (hX : 64 ≤ X) :
    1 ≤ X ^ (6 * δ) ∧ 8 * (X ^ (6 * δ)) ^ 2 ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  refine ⟨Real.one_le_rpow hX1 (by positivity), ?_⟩
  have h1 : X ^ (6 * δ) ≤ X ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : (X ^ (6 * δ)) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h1 2
  have h3 : (X ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]; norm_num
  have h4 : 8 ≤ Real.sqrt X := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have h5 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- `S(α)² e(-nα)` has period `1`, P0015 page 355: the sets are even mod 1. -/
private lemma rem66_Sp_periodic (P X : ℝ) (n : ℕ) :
    Function.Periodic (fun α => Sp P X α ^ 2 * eC (-(α * n))) 1 := by
  intro α
  have hS : Sp P X (α + 1) = Sp P X α := by
    unfold Sp
    refine sum_congr rfl (fun p _ => ?_)
    rw [add_mul, one_mul, rem66_eC_add,
      show eC (p : ℝ) = 1 from by exact_mod_cast rem66_eC_int (p : ℤ), mul_one]
  have he : eC (-((α + 1) * n)) = eC (-(α * n)) := by
    rw [show -((α + 1) * n) = -(α * n) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, rem66_eC_add,
      rem66_eC_int, mul_one]
  simp only [hS, he]

/-- P0015 page 355 and the left side of display (6.4), page 362, PROVED. For `X ≥ 64`,
`R₁(n)` is the sum over `q ≤ P` of the arc sums: by periodicity the integral over
`𝔐 ∩ [0,1]` equals that over `𝔐 ∩ (-2P/X, 1 - 2P/X]`, which is the disjoint union of the
arcs; the arc at `0/1` cut by `[0,1]` is thereby glued. -/
private theorem rem66_arc_decomp : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ,
      R1 (X ^ (6 * δ)) X (n : ℤ) =
        ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, (∑ a ∈ (range (q)).filter (fun a => Nat.Coprime a (q)),
    ∫ η in (-((((X) ^ (6 * δ))) / ((q) * (X))))..((((X) ^ (6 * δ))) / ((q) * (X))),
      Sp (((X) ^ (6 * δ))) (X) ((a : ℝ) / (q) + η) ^ 2 * eC (-(((a : ℝ) / (q) + η) * (n)))) := by
  intro δ hδ hδ1
  refine ⟨64, fun X hX n => ?_⟩
  obtain ⟨hP1, h8⟩ := rem66_P_bounds δ X hδ hδ1 hX
  set P := X ^ (6 * δ) with hP
  have hX0 : 0 < X := by linarith
  set f : ℝ → ℂ := fun α => Sp P X α ^ 2 * eC (-(α * n)) with hf
  have hfc : Continuous f := by
    have := rem66_Sp_cont P X
    have := rem66_continuous_eC
    simp only [hf]; fun_prop
  have hM := rem66_majorArcs_meas P X
  have hper : Function.Periodic ((majorArcs P X).indicator f) 1 := by
    intro α
    by_cases h : α ∈ majorArcs P X
    · have h' := (rem66_majorArcs_add_one P X α).mp h
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem h']
      exact rem66_Sp_periodic P X n α
    · have h' : α + 1 ∉ majorArcs P X := fun h' => h ((rem66_majorArcs_add_one P X α).mpr h')
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  set c := -(2 * P / X) with hc
  have hc0 : c ≤ c + 1 := by linarith
  unfold R1
  have hR : (∫ α in majorArcs P X ∩ Set.Icc 0 1, Sp P X α ^ 2 * eC (-(α * ((n : ℤ) : ℝ)))) =
      ∫ α in majorArcs P X ∩ Set.Icc 0 1, f α := by
    simp only [hf]; push_cast; rfl
  rw [hR, Set.inter_comm, ← MeasureTheory.setIntegral_indicator hM, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsh := hper.intervalIntegral_add_eq 0 c
  rw [zero_add] at hsh
  rw [hsh, intervalIntegral.integral_of_le hc0, MeasureTheory.setIntegral_indicator hM, Set.inter_comm,
    hc, rem66_arcs_union P X hP1 h8,
    MeasureTheory.integral_biUnion_finset (s := fun i : (Σ _ : ℕ, ℕ) => (Set.Icc (((i.2) : ℝ) / (i.1) - (P) / ((i.1) * (X))) (((i.2) : ℝ) / (i.1) + (P) / ((i.1) * (X))))) _
      (fun i _ => by exact measurableSet_Icc)
      (rem66_arc_disjoint P X hP1 h8) (fun i _ => by exact hfc.integrableOn_Icc)]
  rw [sum_sigma]
  refine sum_congr rfl (fun q hq => ?_)

  refine sum_congr rfl (fun a _ => ?_)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hε : 0 ≤ P / (q * X) := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_left f ((a : ℝ) / q)
    (a := -(P / (q * X))) (b := P / (q * X))
  simp only [hf] at hcomp ⊢
  rw [hcomp, ← sub_eq_add_neg]

/-! ### Display (6.8) -/

open DirichletCharacter in
/-- P0015 page 362, before (6.8), grouping the characters mod `q` by the primitive character
inducing them, PROVED. Each `χ` mod `q` is induced by exactly one primitive `χ*` mod `r` with
`r ∣ q`, namely `r` its conductor and `χ*` its primitive character, and every primitive `ψ` mod
`r ∣ q` induces one `χ`. -/
private theorem rem66_group_by_primitive {q : ℕ} (hq : 1 ≤ q) (F : DirichletCharacter ℂ q → ℝ)
    (H : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    ∑ᶠ χ : DirichletCharacter ℂ q, F χ * H χ.conductor χ.primitiveCharacter =
      ∑ r ∈ Icc 1 q, if h : r ∣ q then
        ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, F (changeLevel h ψ.1) * H r ψ.1
      else 0 := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := Icc 1 q)
    (g := fun χ : DirichletCharacter ℂ q => χ.conductor)]
  swap
  · intro χ _
    rw [mem_Icc]
    exact ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,
      Nat.le_of_dvd (by omega) χ.conductor_dvd_level⟩
  refine sum_congr rfl (fun r _ => ?_)
  by_cases h : r ∣ q
  · rw [dif_pos h, finsum_eq_sum_of_fintype]
    symm
    refine Finset.sum_bij (fun ψ _ => changeLevel h ψ.1) ?_ ?_ ?_ ?_
    · intro ψ _
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [conductor_changeLevel]
      exact ψ.2
    · intro ψ₁ _ ψ₂ _ he
      exact Subtype.ext (changeLevel_injective h he)
    · intro χ hχ
      have hc : χ.conductor = r := (mem_filter.mp hχ).2
      have key : ∀ (c : ℕ) (φ : DirichletCharacter ℂ c) (hcq : c ∣ q), c = r → φ.IsPrimitive →
          changeLevel hcq φ = χ →
          ∃ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, changeLevel h ψ.1 = χ := by
        rintro c φ hcq rfl hp he
        exact ⟨⟨φ, hp⟩, he⟩
      obtain ⟨ψ, hψ⟩ := key χ.conductor χ.primitiveCharacter χ.conductor_dvd_level hc
        χ.primitiveCharacter_isPrimitive χ.changeLevel_primitiveCharacter
      exact ⟨ψ, mem_univ _, hψ⟩
    · intro ψ _
      congr 1
      have key : ∀ (c : ℕ) (φ : DirichletCharacter ℂ c) (hcq : c ∣ q), c = r →
          changeLevel hcq φ = changeLevel h ψ.1 →
          (⟨c, φ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨r, ψ.1⟩ := by
        rintro c φ hcq rfl he
        rw [changeLevel_injective h he]
      have hs := key (changeLevel h ψ.1).conductor (changeLevel h ψ.1).primitiveCharacter
        (changeLevel h ψ.1).conductor_dvd_level
        (by rw [conductor_changeLevel]; exact ψ.2)
        (changeLevel h ψ.1).changeLevel_primitiveCharacter
      exact (congrArg (fun s : Σ r : ℕ, DirichletCharacter ℂ r => H s.1 s.2) hs).symm
  · rw [dif_neg h]
    refine sum_eq_zero (fun χ hχ => ?_)
    exfalso
    have hc : χ.conductor = r := (mem_filter.mp hχ).2
    exact h (hc ▸ χ.conductor_dvd_level)

/-- Euler's product formula gives `∏_{p ∣ k} (p - 1) ≤ φ(k)` for `k ≥ 1`. -/
private theorem prod_primeFactors_sub_one_le_totient (k : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)) ≤ (k.totient : ℝ) := by
  have hprod_dvd : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
  have hprod_pos : 0 < ∏ p ∈ k.primeFactors, p := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hle : (∏ p ∈ k.primeFactors, p) ≤ k := Nat.le_of_dvd (by omega) hprod_dvd
  have hdiv : (1 : ℕ) ≤ k / ∏ p ∈ k.primeFactors, p :=
    (Nat.le_div_iff_mul_le hprod_pos).mpr (by simpa [mul_comm] using hle)
  have h := Nat.totient_eq_div_primeFactors_mul k
  have hcast : ((k.totient : ℕ) : ℝ) =
      ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) * ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [h]; push_cast; ring
  rw [hcast]
  have hsub : ((∏ p ∈ k.primeFactors, (p - 1) : ℕ) : ℝ) =
      ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)]
    norm_num
  rw [hsub]
  have : (1 : ℝ) ≤ ((k / ∏ p ∈ k.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hnn : (0 : ℝ) ≤ ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have := Nat.pos_of_mem_primeFactors hp
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
  nlinarith [this, hnn]

/-- The primes of `k` that do not divide `M` contribute `∏ (p - 1) ≤ φ(k / (k, M))`. -/
private theorem prod_filter_le_totient_div_gcd (k M : ℕ) (hk : 1 ≤ k) :
    (∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1))
      ≤ ((k / Nat.gcd k M).totient : ℝ) := by
  classical
  set g := Nat.gcd k M with hg
  set n := k / g with hn
  have hkey : g * n = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Nat.mul_zero] at hkey; omega
    · exact hpos
  have hsub : k.primeFactors.filter (fun p => ¬ p ∣ M) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpm, hnot⟩ := Finset.mem_filter.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hpm
    have hpn : p ∣ n := by
      have h1 : p ∣ g * n := by rw [hkey]; exact hpk
      rcases hpprime.dvd_mul.mp h1 with h | h
      · exfalso
        exact hnot (dvd_trans h (Nat.gcd_dvd_right k M))
      · exact h
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpn, by omega⟩
  set sf := k.primeFactors.filter (fun p => ¬ p ∣ M) with hsf
  set t : Finset ℕ := n.primeFactors \ sf with ht
  have hone_nat : 1 ≤ ∏ p ∈ t, (p - 1) := by
    refine Finset.one_le_prod fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    have := hpprime.two_le
    omega
  have hcast : ((∏ p ∈ t, (p - 1) : ℕ) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (ht ▸ hp)).1
    rw [Nat.cast_sub (by have := hpprime.two_le; omega)]
    norm_num
  have hone : (1 : ℝ) ≤ ∏ p ∈ t, ((p : ℝ) - 1) := by
    rw [← hcast]
    exact_mod_cast hone_nat
  have h0 : (0 : ℝ) ≤ ∏ p ∈ sf, ((p : ℝ) - 1) :=
    prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      linarith
  have hsplit : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1)
      = (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
    rw [ht]
    exact (Finset.prod_sdiff hsub).symm
  calc ∏ p ∈ sf, ((p : ℝ) - 1)
      ≤ (∏ p ∈ t, ((p : ℝ) - 1)) * (∏ p ∈ sf, ((p : ℝ) - 1)) := by
        nlinarith [hone, h0]
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := hsplit.symm
    _ ≤ (n.totient : ℝ) := prod_primeFactors_sub_one_le_totient n hn1
/-- The leaf's term is at most the weight product. -/
private theorem term_le_prod_weight (k M : ℕ) (hk : 1 ≤ k) :
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ ∏ p ∈ k.primeFactors,
          (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) := by
  classical
  set A := ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) with hAeq
  set B := ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1) with hBeq
  have hApos : 0 < A := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hBpos : 0 < B := prod_pos fun p hp => by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    linarith
  have hAle := prod_primeFactors_sub_one_le_totient k hk
  have hBle := prod_filter_le_totient_div_gcd k M hk
  have hphi : (0 : ℝ) < (k.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphin : (0 : ℝ) < ((k / Nat.gcd k M).totient : ℝ) := by
    have hpos : 0 < k / Nat.gcd k M := by
      rcases Nat.eq_zero_or_pos (k / Nat.gcd k M) with h0 | hpos
      · have hk' : k = Nat.gcd k M * (k / Nat.gcd k M) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k M)).symm
        rw [h0, Nat.mul_zero] at hk'; omega
      · exact hpos
    exact_mod_cast Nat.totient_pos.mpr hpos
  have hsplitprod :
      ∏ p ∈ k.primeFactors, (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ := by
    have h1 : ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => p ∣ M), (1 : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
    have h2 : ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M),
        (if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
        = ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ M), ((p : ℝ) - 1)⁻¹ :=
      Finset.prod_congr rfl fun p hp => by rw [if_neg (Finset.mem_filter.mp hp).2]
    have h3 := Finset.prod_filter_mul_prod_filter_not k.primeFactors (fun p => p ∣ M)
      (fun p => if p ∣ M then (1 : ℝ) else ((p : ℝ) - 1)⁻¹)
    rw [h1, h2, Finset.prod_const_one, one_mul] at h3
    exact h3.symm
  have hkey : ∏ p ∈ k.primeFactors,
      (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹)) = A⁻¹ * B⁻¹ := by
    rw [Finset.prod_mul_distrib, hsplitprod, hAeq, hBeq, Finset.prod_inv_distrib,
      Finset.prod_inv_distrib]
  rw [hkey]
  have hAB : A * B ≤ (k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ) :=
    mul_le_mul hAle hBle hBpos.le (le_of_lt hphi)
  have hpos : (0 : ℝ) < A * B := mul_pos hApos hBpos
  calc 1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ))
      ≤ 1 / (A * B) := one_div_le_one_div_of_le hpos hAB
    _ = A⁻¹ * B⁻¹ := by rw [one_div, mul_inv]
/-- The subset expansion: a sum over squarefree `k` of a multiplicative weight is at most
the Euler product over the primes at most `N` that do not divide `r₄`. -/
private theorem sum_prod_le_prod (N r₄ : ℕ) (c : ℕ → ℝ)
    (hc : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ c p) :
    (∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k),
        ∏ p ∈ k.primeFactors, c p)
      ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + c p) := by
  classical
  set s := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  have hsub : ∀ k ∈ s, k.primeFactors ⊆ P := by
    intro k hk p hp
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, hcop, -⟩ := hk
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpk_le : p ≤ k := Nat.le_of_dvd (by omega) hpk
    have hnot : ¬ p ∣ r₄ := by
      intro hpr
      have hgcd : p ∣ Nat.gcd k r₄ := Nat.dvd_gcd hpk hpr
      rw [hcop] at hgcd
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hgcd
      have := hpprime.two_le
      omega
    rw [hP, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpprime.two_le, le_trans hpk_le hkN⟩, hpprime, hnot⟩
  have hinj : ∀ k ∈ s, ∀ l ∈ s, k.primeFactors = l.primeFactors → k = l := by
    intro k hk l hl heq
    rw [hs, Finset.mem_filter] at hk hl
    rw [← Nat.prod_primeFactors_of_squarefree hk.2.2,
      ← Nat.prod_primeFactors_of_squarefree hl.2.2, heq]
  calc ∑ k ∈ s, ∏ p ∈ k.primeFactors, c p
      = ∑ T ∈ s.image (fun k => k.primeFactors), ∏ p ∈ T, c p := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ T ∈ P.powerset, ∏ p ∈ T, c p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro T hT
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hT
          exact Finset.mem_powerset.mpr (hsub k hk)
        · intro T hT _
          exact Finset.prod_nonneg fun p hp =>
            hc p (by rw [hP]; exact Finset.mem_powerset.mp hT hp)
    _ = ∏ p ∈ P, (1 + c p) := by rw [Finset.prod_one_add]

/-- `1 ≤ ∏ f` over a finset on which every value is at least `1`. -/
private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    nlinarith [h1, h2]

/-- On the primes dividing `M`, the weight is exactly the target's Euler factor. -/
private theorem one_add_inv_eq (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) + ((p : ℝ) - 1)⁻¹ = (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ne_of_gt this
  field_simp
  ring

/-- Every target Euler factor is at least `1`. -/
private theorem one_le_euler_factor (p : ℕ) (hp : p.Prime) :
    (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hle : 1 - 1 / (p : ℝ) ≤ 1 := by
    have h : (0 : ℝ) < 1 / (p : ℝ) := by positivity
    linarith
  calc (1 : ℝ) = (1 : ℝ)⁻¹ := (inv_one).symm
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ := (inv_le_inv₀ one_pos hpos).mpr hle

/-- The product over the primes at most `N` is at most a constant times the target's
Euler product. -/
private theorem prod_weight_le (N r₄ M : ℕ) (hM : M ≠ 0) :
    (∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄),
        (1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))))
      ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set P : Finset ℕ := (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄) with hP
  set g : ℕ → ℝ := fun p => 1 + (((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹))
    with hg
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hnot : ∀ p ∈ P, ¬ p ∣ r₄ := fun p hp => (Finset.mem_filter.mp hp).2.2
  have hleN : ∀ p ∈ P, p ≤ N := by
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set P1 : Finset ℕ := P.filter (fun p => p ∣ M) with hP1def
  set P2 : Finset ℕ := P.filter (fun p => ¬ p ∣ M) with hP2def
  have hsplit : ∏ p ∈ P, g p = (∏ p ∈ P1, g p) * (∏ p ∈ P2, g p) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ M) g).symm
  have hP1 : ∏ p ∈ P1, g p = ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_pos hdvd, mul_one]
    exact one_add_inv_eq p (hprime p hpP)
  have hP2eq : ∏ p ∈ P2, g p = ∏ p ∈ P2, (1 + ((p : ℝ) - 1)⁻¹ ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnd : ¬ p ∣ M := (Finset.mem_filter.mp hp).2
    simp only [hg]
    rw [if_neg hnd]
    ring
  have hsum42 : ∀ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hpP).two_le
    have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h1' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ h1 h1']
    nlinarith
  have hsub2 : P2 ⊆ Finset.range (N + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := hleN p (Finset.mem_filter.mp hp).1
    omega
  have hsum12 : ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 12 := by
    have key : ∀ Mi : ℕ, 1 ≤ Mi →
        ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 - 2 / (Mi : ℝ) := by
      intro Mi hMi
      induction Mi with
      | zero => omega
      | succ Mi ih =>
        rcases Nat.eq_zero_or_pos Mi with h0 | h1
        · subst h0; norm_num
        · have ih' : ∑ m ∈ Finset.range Mi, (1 : ℝ) / (m : ℝ) ^ 2
              ≤ 3 - 2 / (Mi : ℝ) := ih (by omega)
          rw [Finset.sum_range_succ]
          have hstep2 : (1 : ℝ) / (Mi : ℝ) ^ 2 ≤ 2 / (Mi : ℝ) - 2 / ((Mi : ℝ) + 1) := by
            have h1' : (0 : ℝ) < (Mi : ℝ) := by positivity
            have h2' : (0 : ℝ) < (Mi : ℝ) + 1 := by positivity
            rw [div_sub_div _ _ h1'.ne' h2'.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hMi1 : (1 : ℝ) ≤ (Mi : ℝ) := by exact_mod_cast h1
            nlinarith
          have hcast : ((Mi + 1 : ℕ) : ℝ) = (Mi : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    have hbound : ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 3 := by
      refine le_trans (key (N + 1) (by omega)) ?_
      have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
      push_cast
      linarith
    have h4 : ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2
        = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    calc ∑ p ∈ P2, ((p : ℝ) - 1)⁻¹ ^ 2
        ≤ ∑ p ∈ P2, (4 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hsum42
      _ ≤ ∑ m ∈ Finset.range (N + 1), (4 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun x _ _ => by positivity)
      _ = 4 * ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2 := h4
      _ ≤ 4 * 3 := by
          exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ 12 := by norm_num
  have hP2 : ∏ p ∈ P2, g p ≤ Real.exp 12 := by
    rw [hP2eq]
    refine le_trans (Real.prod_one_add_le_exp_sum P2 fun i => by positivity) ?_
    refine Real.exp_le_exp.mpr ?_
    exact hsum12
  have hsubP1 : P1 ⊆ M.primeFactors.filter (fun p => ¬ p ∣ r₄) := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hdvd : p ∣ M := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime p hpP, hdvd, hM⟩, hnot p hpP⟩
  have hsubprod : ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    have hone2' : (1 : ℝ) ≤
        ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄) \ P1, (1 - 1 / (p : ℝ))⁻¹ := by
      refine one_le_prod_of_one_le _ fun p hp => ?_
      exact one_le_euler_factor p
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
    have hsp := Finset.prod_sdiff (s₁ := P1)
      (s₂ := M.primeFactors.filter (fun p => ¬ p ∣ r₄)) hsubP1
      (f := fun p => (1 - 1 / (p : ℝ))⁻¹)
    have h0 : (0 : ℝ) ≤ ∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹ :=
      prod_nonneg fun p hp => by
        exact le_trans zero_le_one (one_le_euler_factor p (hprime p (Finset.mem_filter.mp hp).1))
    nlinarith [hsp, hone2', h0]
  have hnonnegP2 : (0 : ℝ) ≤ ∏ p ∈ P2, g p := by
    rw [hP2eq]
    exact prod_nonneg fun p _ => by positivity
  have hnonnegR : (0 : ℝ) ≤ ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄),
      (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one
      (one_le_euler_factor p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  rw [hsplit, hP1]
  calc (∏ p ∈ P1, (1 - 1 / (p : ℝ))⁻¹) * (∏ p ∈ P2, g p)
      ≤ (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) * Real.exp 12 :=
        mul_le_mul hsubprod hP2 hnonnegP2 hnonnegR
    _ = Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
        ring
/-- P0015 display (5.5): the `k`-sum is at most a constant times the Euler product over
the primes dividing `m` but not `r₄`. -/
private theorem ksum_master (r₄ : ℕ) (hr₄ : 1 ≤ r₄) (m : ℤ) (hm : m ≠ 0) (N : ℕ) :
    (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0)) ≤
      Real.exp 12 * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  set M := m.natAbs with hMdef
  have hM : M ≠ 0 := by
    rw [hMdef]
    exact Int.natAbs_ne_zero.mpr hm
  set w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹ * (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) with hw
  have hw0 : ∀ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), 0 ≤ w p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0 : ℝ) ≤ ((p : ℝ) - 1)⁻¹ := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have h2' : (0 : ℝ) ≤ (if p ∣ M then 1 else ((p : ℝ) - 1)⁻¹) := by
      by_cases hd : p ∣ M
      · rw [if_pos hd]; norm_num
      · rw [if_neg hd]; positivity
    exact mul_nonneg h1 h2'
  set f : ℕ → ℝ := fun k =>
    1 / ((k.totient : ℝ) * ((k / Nat.gcd k M).totient : ℝ)) with hf
  set h : ℕ → ℝ := fun k => if Nat.Coprime k r₄ ∧ Squarefree k then f k else 0 with hh
  set s1 : Finset ℕ := (Finset.Icc 1 N).filter (fun q => r₄ ∣ q) with hs1
  set s : Finset ℕ := (Finset.Icc 1 N).filter (fun k => Nat.Coprime k r₄ ∧ Squarefree k) with hs
  have hLHS : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) M).totient : ℝ))
        else 0) else 0))
      = ∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hd : r₄ ∣ q
    · simp [hh, hf, hd]
    · simp [hd]
  have hLHS2 : (∑ q ∈ Finset.Icc 1 N, (if r₄ ∣ q then h (q / r₄) else 0))
      = ∑ q ∈ s1, h (q / r₄) := by
    rw [hs1, Finset.sum_filter]
  have hinj : ∀ q ∈ s1, ∀ q' ∈ s1, q / r₄ = q' / r₄ → q = q' := by
    intro q hq q' hq' he
    have hd : r₄ ∣ q := (Finset.mem_filter.mp hq).2
    have hd' : r₄ ∣ q' := (Finset.mem_filter.mp hq').2
    calc q = q / r₄ * r₄ := (Nat.div_mul_cancel hd).symm
      _ = q' / r₄ * r₄ := by rw [he]
      _ = q' := Nat.div_mul_cancel hd'
  have himage : ∀ k ∈ s1.image (fun q => q / r₄), k ∈ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqI, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hqI
    have hqd : r₄ * (q / r₄) = q := Nat.mul_div_cancel' hd
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos (q / r₄) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hqd; omega
      · exact hpos
    · have hmul : r₄ * (q / r₄) ≤ r₄ * N := by
        rw [hqd]
        calc q ≤ N := hqN
          _ = 1 * N := (one_mul N).symm
          _ ≤ r₄ * N := Nat.mul_le_mul_right N hr₄
      exact Nat.le_of_mul_le_mul_left hmul (lt_of_lt_of_le Nat.zero_lt_one hr₄)
  have hzero : ∀ k ∈ Finset.Icc 1 N, k ∉ s → h k = 0 := by
    intro k hk hks
    rw [hh]
    by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
    · exact absurd (by rw [hs]; exact Finset.mem_filter.mpr ⟨hk, hc⟩) hks
    · simp [hc]
  have hsubst : s ⊆ Finset.Icc 1 N := fun k hk => (Finset.mem_filter.mp hk).1
  have hEq : ∑ k ∈ Finset.Icc 1 N, h k = ∑ k ∈ s, h k :=
    (Finset.sum_subset hsubst hzero).symm
  have hfs : ∀ k ∈ s, h k = f k := by
    intro k hk
    have hc := (Finset.mem_filter.mp hk).2
    simp only [hh]
    rw [if_pos hc]
  have hterm : ∀ k ∈ s, f k ≤ ∏ p ∈ k.primeFactors, w p := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    exact term_le_prod_weight k M hk1
  have hmain : ∑ k ∈ s, f k ≤ Real.exp 12 *
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
    calc ∑ k ∈ s, f k
        ≤ ∑ k ∈ s, ∏ p ∈ k.primeFactors, w p := Finset.sum_le_sum hterm
      _ ≤ ∏ p ∈ (Finset.Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ r₄), (1 + w p) :=
          sum_prod_le_prod N r₄ w hw0
      _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ :=
          prod_weight_le N r₄ M hM
  rw [hLHS, hLHS2]
  calc ∑ q ∈ s1, h (q / r₄)
      = ∑ k ∈ s1.image (fun q => q / r₄), h k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun k _ _ => by
          simp only [hh]
          by_cases hc : Nat.Coprime k r₄ ∧ Squarefree k
          · rw [if_pos hc]; positivity
          · rw [if_neg hc])
    _ = ∑ k ∈ s, h k := hEq
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl hfs
    _ ≤ Real.exp 12 * ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := hmain

/-- PROVED: P0015 Lemma 5.5 proof, the Euler product bound after display (5.5), page 360, class
MEDIUM. The sum over `k = q/r₄` with `(k, r₄) = 1` of `μ(k)² φ(k)⁻¹ φ(k/(k,m))⁻¹` equals
`∏_{p ∤ r₄m} (1 + (p-1)⁻²) ∏_{p | m, p ∤ r₄} (1 + (p-1)⁻¹) ≪ ∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹`;
here truncated to `q ≤ N` and written over `q = r₄ k`. -/
private theorem lem55_ksum : ∃ C : ℝ, 0 < C ∧ ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 → ∀ N : ℕ,
    ∑ q ∈ Icc 1 N, (if r₄ ∣ q then
        (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
          1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
        else 0) else 0) ≤
      C * ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹ := by
  refine ⟨Real.exp 12, Real.exp_pos 12, ?_⟩
  intro r₄ hr₄ m hm N
  exact ksum_master r₄ hr₄ m hm N

/-- LEAF: P0015 Lemma 5.5 proof, the bound `Π₁ Π₂` of the other factor of display (5.5),
pages 360 and 361, class MEDIUM. With `r₄ = [r₁, r₂]` and `r₅ = (r₄, |m|)`,
`(r₁r₂r₄/r₅)^{1/2} φ(r₄)⁻¹ φ(r₄/r₅)⁻¹ = Π₁ Π₂` with `Π₁ ≪ 1` and
`Π₂ ≤ ∏_{p | r₅} (1 - 1/p)⁻¹`. -/
private theorem lem55_pi12 : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ), 1 ≤ r₁ → 1 ≤ r₂ → ∀ m : ℤ, m ≠ 0 →
    Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
        (((Nat.lcm r₁ r₂).totient : ℝ) *
          ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ)) ≤
      C * ∏ p ∈ (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  have lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
      (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
          (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
        (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
    classical
    intro r₄ hr₄ m hm
    set n := m.natAbs with hn'
    have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
    have hr : r₄ ≠ 0 := by omega
    have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
      rw [Nat.primeFactors_gcd hr hn]
      ext p
      simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact ⟨⟨h4, h5, h6⟩, h2⟩
      · rintro ⟨⟨h4, h5, h6⟩, h2⟩
        exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
    rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
    have hq := Nat.totient_eq_mul_prod_factors n
    have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hq
      push_cast at this
      exact this
    have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      refine prod_ne_zero_iff.mpr (fun p hp => ?_)
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact ne_of_gt (by linarith)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [hR]
    simp only [one_div]
    rw [prod_inv_distrib]
    field_simp

  have pi12_coprime6 : ∀ n : ℕ, Nat.Coprime n 6 → n ^ 3 ≤ n.totient ^ 4 := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro hc
      have hp' : p.Prime := hp
      have h2 : ¬ p ∣ 6 := by
        intro hd
        have : p ∣ Nat.gcd (p ^ k) 6 := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
        rw [hc] at this
        exact hp'.one_lt.ne' (Nat.dvd_one.mp this)
      have h5 : 5 ≤ p := by
        have := hp'.two_le
        by_contra hlt
        interval_cases p <;> first | (simp_all; done) | exact absurd hp' (by decide)
      rw [Nat.totient_prime_pow hp' hk]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 4 := ⟨p - 4, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hb : (q + 4) ^ 3 ≤ (q + 3) ^ 4 := by nlinarith [sq_nonneg (q : ℕ), sq_nonneg (q * q)]
      have hj : (q + 4) ^ (3 * j) ≤ (q + 4) ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      calc ((q + 4) ^ (j + 1)) ^ 3 = (q + 4) ^ 3 * (q + 4) ^ (3 * j) := by ring
        _ ≤ (q + 3) ^ 4 * (q + 4) ^ (4 * j) := Nat.mul_le_mul hb hj
        _ = ((q + 4) ^ j * (q + 4 - 1)) ^ 4 := by
          rw [show q + 4 - 1 = q + 3 by omega]; ring
    | zero => intro _; simp
    | one => intro _; simp
    | coprime a b _ _ hab ha hb =>
      intro hc
      have hca : Nat.Coprime a 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right a b) hc
      have hcb : Nat.Coprime b 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left b a) hc
      rw [Nat.totient_mul hab, mul_pow, mul_pow]
      exact Nat.mul_le_mul (ha hca) (hb hcb)

  have pi12_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * (2 ^ a).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rw [Nat.totient_prime_pow Nat.prime_two ha]
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 2 ^ (3 * j) ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (2 ^ (j + 1)) ^ 3 = 8 * 2 ^ (3 * j) := by ring
      _ ≤ 8 * 2 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 8 * (2 ^ j * (2 - 1)) ^ 4 := by norm_num; ring

  have pi12_three_pow (b : ℕ) : 16 * (3 ^ b) ^ 3 ≤ 27 * (3 ^ b).totient ^ 4 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    rw [Nat.totient_prime_pow Nat.prime_three hb]
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 3 ^ (3 * j) ≤ 3 ^ (4 * j) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 16 * (3 ^ (j + 1)) ^ 3 = 16 * 27 * 3 ^ (3 * j) := by ring
      _ ≤ 16 * 27 * 3 ^ (4 * j) := Nat.mul_le_mul_left _ this
      _ = 27 * (3 ^ j * (3 - 1)) ^ 4 := by norm_num; ring

  have pi12_combine (x y z u v w : ℕ)
      (h : x ^ 3 * (16 * y ^ 3) * z ^ 3 ≤ 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4) :
      2 * (x * (y * z)) ^ 3 ≤ 27 * (u * (v * w)) ^ 4 := by
    have e1 : 2 * (x * (y * z)) ^ 3 * 8 = x ^ 3 * (16 * y ^ 3) * z ^ 3 := by ring
    have e2 : 27 * (u * (v * w)) ^ 4 * 8 = 8 * u ^ 4 * (27 * v ^ 4) * w ^ 4 := by ring
    refine Nat.le_of_mul_le_mul_right (c := 8) ?_ (by norm_num)
    rw [e1, e2]; exact h

  have pi12_totient_pow4 (n : ℕ) : 2 * n ^ 3 ≤ 27 * n.totient ^ 4 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨a, k, hk2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk2
    obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 3 (by norm_num)
    have hm2 : ¬ 2 ∣ m := fun h => hk2 (dvd_mul_of_dvd_right h _)
    have hm6 : Nat.Coprime m 6 := by
      have e6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [e6, Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)),
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3))⟩
    have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk2)
    have hc2 : Nat.Coprime (3 ^ b) m :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3)
    rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
    have h1 := pi12_two_pow a
    have h2 := pi12_three_pow b
    have h3 := pi12_coprime6 m hm6
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    exact pi12_combine _ _ _ _ _ _ this

  have pi12_euler (r : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) / (r.totient : ℝ) = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    have h := lem55_prod_combine r hr (r : ℤ) (by exact_mod_cast (by omega : r ≠ 0))
    simp only [Int.natAbs_natCast, Nat.gcd_self] at h
    have he : r.primeFactors.filter (fun p => ¬ p ∣ r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p hp hnd => hnd (Nat.dvd_of_mem_primeFactors hp))
    rw [he, prod_empty, one_mul] at h
    exact h.symm

  refine ⟨4, by norm_num, ?_⟩
  intro r₁ r₂ hr₁ hr₂ m hm
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set r₅ := Nat.gcd r₄ m.natAbs with hr₅def
  set s := r₄ / r₅ with hsdef
  have hr₄ : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hr₅ : 1 ≤ r₅ := Nat.gcd_pos_of_pos_left _ hr₄
  have hdiv : r₅ ∣ r₄ := Nat.gcd_dvd_left _ _
  have hr₄eq : r₄ = r₅ * s := (Nat.mul_div_cancel' hdiv).symm
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hr₄eq; omega
    · exact h
  have hgl : Nat.gcd r₁ r₂ ≤ r₄ :=
    Nat.le_of_dvd hr₄ (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _))
  have hprodN : r₁ * r₂ ≤ r₄ * r₄ := by
    rw [← Nat.gcd_mul_lcm r₁ r₂]; exact Nat.mul_le_mul_right _ hgl
  have hsup : r₅.totient * s.totient ≤ r₄.totient := by
    rw [hr₄eq]; exact Nat.totient_super_multiplicative _ _
  have hφ5 : 0 < r₅.totient := Nat.totient_pos.mpr hr₅
  have hφs : 0 < s.totient := Nat.totient_pos.mpr hs
  have hkey := pi12_totient_pow4 s
  -- real casts
  have R4 : (r₄ : ℝ) = r₅ * s := by exact_mod_cast hr₄eq
  have R5 : (0 : ℝ) < r₅ := by exact_mod_cast hr₅
  have RS : (0 : ℝ) < s := by exact_mod_cast hs
  have F5 : (0 : ℝ) < r₅.totient := by exact_mod_cast hφ5
  have FS : (0 : ℝ) < s.totient := by exact_mod_cast hφs
  have F4 : (r₅.totient : ℝ) * s.totient ≤ r₄.totient := by exact_mod_cast hsup
  have P12 : (r₁ : ℝ) * r₂ ≤ r₄ * r₄ := by exact_mod_cast hprodN
  have KEY : (2 : ℝ) * s ^ 3 ≤ 27 * (s.totient : ℝ) ^ 4 := by exact_mod_cast hkey
  rw [← pi12_euler r₅ hr₅]
  -- the numerator
  have hnum : Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) ≤ r₄ * Real.sqrt s := by
    rw [show (r₄ : ℝ) * Real.sqrt s = Real.sqrt ((r₄ : ℝ) ^ 2 * s) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ R5]
    calc (r₁ : ℝ) * r₂ * r₄ ≤ r₄ * r₄ * r₄ := by
          exact mul_le_mul_of_nonneg_right P12 (by positivity)
      _ = (r₄ : ℝ) ^ 2 * s * r₅ := by rw [R4]; ring
  -- the factor s^{3/2}/φ(s)² ≤ 4
  have hsq : Real.sqrt s * s ≤ 4 * (s.totient : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt s * s := by positivity
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (s.totient : ℝ) ^ 2)]
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt RS.le]
    nlinarith [KEY, pow_pos FS 4]
  have hden : (r₅.totient : ℝ) * s.totient * s.totient ≤ r₄.totient * s.totient :=
    mul_le_mul_of_nonneg_right F4 FS.le
  have hdpos : (0 : ℝ) < r₅.totient * s.totient * s.totient := by positivity
  calc Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / r₅) / ((r₄.totient : ℝ) * s.totient)
      ≤ (r₄ * Real.sqrt s) / ((r₅.totient : ℝ) * s.totient * s.totient) :=
        div_le_div₀ (by positivity) hnum hdpos hden
    _ = (r₅ : ℝ) / r₅.totient * ((Real.sqrt s * s) / (s.totient : ℝ) ^ 2) := by
        rw [R4]; field_simp
    _ ≤ (r₅ : ℝ) / r₅.totient * 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity)]; exact hsq
    _ = 4 * ((r₅ : ℝ) / r₅.totient) := by ring

/-- P0015 Lemma 5.5 proof, page 361, "we combine these three estimates", PROVED.
With `r₅ = (r₄, |m|)`, `∏_{p | m, p ∤ r₄} (1 - 1/p)⁻¹ ∏_{p | r₅} (1 - 1/p)⁻¹ = |m|/φ(|m|)`. -/
private theorem lem55_prod_combine : ∀ (r₄ : ℕ), 1 ≤ r₄ → ∀ m : ℤ, m ≠ 0 →
    (∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
      (m.natAbs : ℝ) / (m.natAbs.totient : ℝ) := by
  classical
  intro r₄ hr₄ m hm
  set n := m.natAbs with hn'
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hr : r₄ ≠ 0 := by omega
  have hset : (Nat.gcd r₄ n).primeFactors = n.primeFactors.filter (fun p => p ∣ r₄) := by
    rw [Nat.primeFactors_gcd hr hn]
    ext p
    simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨⟨h4, h5, h6⟩, h2⟩
    · rintro ⟨⟨h4, h5, h6⟩, h2⟩
      exact ⟨⟨h4, h2, hr⟩, h4, h5, h6⟩
  rw [hset, mul_comm, prod_filter_mul_prod_filter_not]
  have hq := Nat.totient_eq_mul_prod_factors n
  have hR : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at this
    exact this
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    refine prod_ne_zero_iff.mpr (fun p hp => ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ne_of_gt (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [hR]
  simp only [one_div]
  rw [prod_inv_distrib]
  field_simp

private lemma lem55_euler_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  refine prod_nonneg (fun p hp => inv_nonneg.mpr ?_)
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]
  exact h1

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.U1539 (eC)

/-! ### Lemmas 5.1 to 5.4 of Section 5 -/

/-- P0015 display (2.1): the lab's `c_χ(m) = rem66_cchi χ m` is Mathlib's Gauss sum
`gaussSum χ (ZMod.stdAddChar.mulShift m)`, PROVED. -/
private theorem rem66_cchi_eq_gaussSum_mulShift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (m : ℤ) : (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
  unfold gaussSum
  symm
  refine Finset.sum_nbij' (fun a : ZMod q => a.val) (fun h => (h : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro h _; exact Finset.mem_univ _
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro h hh; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hh)
  · intro a _
    have e : (ZMod.stdAddChar.mulShift (m : ZMod q)) a =
        Complex.exp (2 * π * Complex.I * (((m * a.val : ℤ)) : ℂ) / q) := by
      rw [AddChar.mulShift_apply, ← ZMod.stdAddChar_coe]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [e, ZMod.natCast_zmod_val]
    congr 1
    unfold eC
    congr 1
    push_cast
    ring

/-- P0015 display (2.1) at `m = 1`: `τ(χ) = c_χ(1)` is Mathlib's
`gaussSum χ ZMod.stdAddChar`, PROVED. -/
private theorem rem66_cchi_one_eq_gaussSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) = gaussSum χ ZMod.stdAddChar := by
  rw [rem66_cchi_eq_gaussSum_mulShift, Int.cast_one, AddChar.mulShift_one]

/-- P0015 Lemma 5.1, first sentence, page 358, the upper half, PROVED: `|τ(χ)| ≤ q^{1/2}` for
every character `χ` mod `q`; for primitive `χ` Lemma 5.1 gives equality, and only this upper
bound is used on page 360. The proof is the energy identity `Σ_a |τ(χ, e_a)|² = q φ(q)`,
copied from the lab's `DERZ1997.Decomp1529c.gaussSum_norm_le`, a Mathlib only proof. -/
private theorem mv_lemma51_norm_le : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ‖(∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ)))‖ ≤ Real.sqrt r := by
  classical
  intro q χ hq1
  have : NeZero q := ⟨by omega⟩
  rw [rem66_cchi_one_eq_gaussSum]
  let e136 : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let G : ZMod q → ℂ := fun a => gaussSum χ (e136.mulShift a)
  have hortho (t : ZMod q) : ∑ a : ZMod q, e136 (t * a) = if t = 0 then (q : ℂ) else 0 := by
    by_cases ht : t = 0
    · simp [ht, e136]
    · rw [ite_eq_right ht]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)
  have hstar (x : ZMod q) : star (e136 x) = e136 (-x) := by
    simpa [e136, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv] using
      (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle x))).symm
  have henergy : (∑ a : ZMod q, G a * star (G a)) =
      q * ∑ x : ZMod q, χ x * star (χ x) := by
    simp only [G, gaussSum, star_sum, star_mul, AddChar.mulShift_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hterm (a y : ZMod q) :
        χ x * e136 (a * x) * (star (e136 (a * y)) * star (χ y)) =
          (χ x * star (χ y)) * e136 ((x - y) * a) := by
      rw [hstar]
      calc
        _ = (χ x * star (χ y)) * (e136 (a * x) * e136 (-(a * y))) := by ring
        _ = _ := by rw [← AddChar.map_add_eq_mul]; congr 2 <;> ring
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum, hortho]
    simp [sub_eq_zero, mul_ite]
    ring
  have hchars : (∑ x : ZMod q, χ x * star (χ x)) = (q.totient : ℂ) := by
    have ht (x : ZMod q) : χ x * star (χ x) = (1 : DirichletCharacter ℂ q) x := by
      by_cases hx : IsUnit x
      · change χ x * (starRingEnd ℂ) (χ x) = _
        rw [Complex.mul_conj', ← hx.unit_spec, χ.unit_norm_eq_one]
        simp [MulChar.one_apply hx]
      · simp [MulChar.map_nonunit _ hx]
    simp_rw [ht]
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  rw [hchars] at henergy
  change (∑ a : ZMod q, G a * (starRingEnd ℂ) (G a)) = _ at henergy
  simp_rw [Complex.mul_conj'] at henergy
  have hreal : (∑ a : ZMod q, ‖G a‖ ^ 2) = (q : ℝ) * q.totient := by
    exact_mod_cast henergy
  have hunit (u : (ZMod q)ˣ) : ‖G u‖ = ‖gaussSum χ e136‖ := by
    dsimp [G]
    rw [gaussSum_mulShift_eq, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have htriv : (∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re) = (q.totient : ℝ) := by
    have h := MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    have hh := congrArg (fun z : ℂ => Complex.reCLM z) h
    rw [map_sum] at hh
    simpa using hh
  have hlow : (q.totient : ℝ) * ‖gaussSum χ e136‖ ^ 2 ≤ ∑ a : ZMod q, ‖G a‖ ^ 2 := by
    calc
      _ = ∑ a : ZMod q, ((1 : DirichletCharacter ℂ q) a).re * ‖gaussSum χ e136‖ ^ 2 := by
        rw [← Finset.sum_mul, htriv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : IsUnit a
        · rw [← ha.unit_spec, MulChar.one_apply (Units.isUnit ha.unit), Complex.one_re, one_mul,
            hunit]
        · rw [MulChar.map_nonunit _ ha, Complex.zero_re, zero_mul]
          positivity
  have hpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  change ‖gaussSum χ e136‖ ^ 2 ≤ (q : ℝ)
  rw [hreal] at hlow
  nlinarith

/-- Splitting `j < r s` as `j = r i + j₀`, used for Lemma 5.2 of P0015, page 358, PROVED. -/
private theorem mv52_block (r : ℕ) (F : ℕ → ℂ) : ∀ s : ℕ,
    ∑ j ∈ range (r * s), F j = ∑ i ∈ range s, ∑ j ∈ range r, F (r * i + j) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- For `ψ` mod `r` and `s > 1`, `Σ_{j < rs} ψ(j) e(j/(rs)) = 0`, since `Σ_{i<s} e(i/s) = 0`;
used for Lemma 5.2 of P0015, page 358, PROVED. -/
private theorem mv52_vanish {r : ℕ} (ψ : DirichletCharacter ℂ r) (s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hs1 : s ≠ 1) :
    ∑ j ∈ range (r * s), ψ (j : ZMod r) * eC ((j : ℝ) / (r * s : ℕ)) = 0 := by
  rw [mv52_block r _ s]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have e : ∀ i j : ℕ, ψ ((r * i + j : ℕ) : ZMod r) * eC (((r * i + j : ℕ) : ℝ) / (r * s : ℕ)) =
      (ψ (j : ZMod r) * eC ((j : ℝ) / (r * s : ℕ))) * eC ((i : ℝ) / s) := by
    intro i j
    have h1 : ((r * i + j : ℕ) : ZMod r) = (j : ZMod r) := by
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
    have h2 : ((r * i + j : ℕ) : ℝ) / (r * s : ℕ) = (j : ℝ) / (r * s : ℕ) + (i : ℝ) / s := by
      push_cast; field_simp; ring
    rw [h1, h2, rem66_eC_add]; ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [rem66_geom s hs, ite_eq_right_of_eq_false _ _ (eq_false hs1)]
  simp

/-- P0015 Lemma 5.2, page 358, cited there from Davenport p. 148, PROVED. Let `χ` be
a character mod `k` induced by the primitive character `χ*` mod `r`, so `r | k`; then
`τ(χ) = μ(k/r) χ*(k/r) τ(χ*)`. Here `χ = changeLevel h χ*`. -/
private theorem mv_lemma52 : ∀ (r k : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ k), 1 ≤ k →
    ψ.IsPrimitive →
    (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((k : ℕ) : ℝ))) =
      ((ArithmeticFunction.moebius (k / r) : ℤ) : ℂ) * ψ ((k / r : ℕ) : ZMod r) *
        (∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ))) := by
  intro r k ψ h hk _
  have : NeZero k := ⟨by omega⟩
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)

  -- step 1: insert Σ_{d | (h,k)} μ(d)
  have h1 : ∀ x ∈ range k, (changeLevel h ψ) (x : ZMod k) * eC ((x : ℝ) * ((1 : ℤ) : ℝ) / k) =
      ∑ d ∈ (Nat.gcd x k).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ψ (x : ZMod r) * eC ((x : ℝ) / k)) := by
    intro x _
    rw [← sum_mul, rem66_sum_moebius]
    have e : eC ((x : ℝ) * ((1 : ℤ) : ℝ) / k) = eC ((x : ℝ) / k) := by push_cast; rw [mul_one]
    rw [e]
    by_cases hc : Nat.Coprime x k
    · have hc' : Nat.gcd x k = 1 := hc
      have hic : IsCoprime (x : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      have := changeLevel_eq_cast_of_dvd' ψ h hic
      push_cast at this
      rw [this]
      simp [hc']
    · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      have hc' : Nat.gcd x k ≠ 1 := hc
      simp [hc']
  rw [sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := k.divisors) (s' := fun d => (range k).filter (fun x => d ∣ x))]
  swap
  · intro x d
    simp only [mem_range, Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    have hg : Nat.gcd x k ≠ 0 := (Nat.gcd_pos_of_pos_right x (by omega)).ne'
    constructor
    · rintro ⟨hh, ⟨hdh, hdq⟩, _⟩; exact ⟨⟨hh, hdh⟩, hdq, by omega⟩
    · rintro ⟨⟨hh, hdh⟩, hdq, _⟩; exact ⟨hh, ⟨hdh, hdq⟩, hg⟩
  simp_rw [← mul_sum]
  -- step 3: the inner sums
  have h3 : ∀ d ∈ k.divisors, ∑ x ∈ (range k).filter (fun x => d ∣ x),
      ψ (x : ZMod r) * eC ((x : ℝ) / k) =
      ψ (d : ZMod r) * ∑ j ∈ range (k / d), ψ (j : ZMod r) * eC ((j : ℝ) / (k / d : ℕ)) := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    obtain ⟨n, hn⟩ := hdk
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; omega)
    have hkd : k / d = n := by rw [hn]; exact Nat.mul_div_cancel_left n hd0
    rw [hkd, mul_sum]
    symm
    refine Finset.sum_nbij (fun j => d * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_filter, mem_range]
      rw [mem_range] at hj
      exact ⟨hn ▸ Nat.mul_lt_mul_of_pos_left hj hd0, dvd_mul_right d j⟩
    · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hd0 hab
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      obtain ⟨hlt, j, rfl⟩ := hx
      refine ⟨j, ?_, rfl⟩
      simp only [mem_coe, mem_range]
      rw [hn] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro j _
      rw [Nat.cast_mul, map_mul, mul_assoc]
      congr 2
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [hn]
      push_cast; field_simp
  rw [sum_congr rfl (fun d hd => by rw [h3 d hd])]
  -- step 4: only d = k/r survives
  have hkr : k / r ∈ k.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h, by omega⟩
  have h4 : ∀ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (ψ (d : ZMod r) * ∑ j ∈ range (k / d), ψ (j : ZMod r) * eC ((j : ℝ) / (k / d : ℕ))) =
      if d = k / r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (d : ZMod r) *
        ∑ j ∈ range r, ψ (j : ZMod r) * eC ((j : ℝ) * ((1 : ℤ) : ℝ) / r) else 0 := by
    intro d hd
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hc : Nat.Coprime d r
    · have hrkd : r ∣ k / d := by
        have hk' : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
        exact hc.symm.dvd_of_dvd_mul_left (hk' ▸ h)
      obtain ⟨s, hs⟩ := hrkd
      have hspos : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · rw [h0, mul_zero] at hs
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) hd0
          omega
        · exact h0
      by_cases hs1 : s = 1
      · have hdr : d = k / r := by
          subst hs1
          rw [mul_one] at hs
          rw [← hs, Nat.div_div_self hdk (by omega)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdr), hs, hs1, mul_one]
        push_cast
        simp_rw [mul_one]
        ring
      · have hdr : d ≠ k / r := by
          intro hdr
          apply hs1
          have : k / d = r := by rw [hdr, Nat.div_div_self h (by omega)]
          rw [this] at hs
          have := (Nat.mul_eq_left (by omega : r ≠ 0)).mp hs.symm
          exact this
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdr), hs, mv52_vanish ψ s hr hspos hs1]
        simp
    · have hz : ψ (d : ZMod r) = 0 :=
        MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
      rw [hz]; simp
  rw [sum_congr rfl h4, sum_ite_eq' k.divisors (k / r), ite_eq_left_of_eq_true _ _ (eq_true hkr)]

/-- P0015 Lemma 5.3 proof, page 358, PROVED: "Clearly `χ*(m) c_χ(m) = χ(m) c_χ(m) =
c_χ(1)`", the substitution `h ↦ hm` in display (2.1) for `(m, k) = 1`; here for any character
`χ` mod `k`, the second equality. -/
private theorem mv_lemma53_shift : ∀ (k : ℕ) (χ : DirichletCharacter ℂ k), 1 ≤ k → ∀ m : ℤ,
    IsCoprime m k → χ (m : ZMod k) * (∑ hr66 ∈ Finset.range (k), (χ) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ))) = (∑ hr66 ∈ Finset.range (k), (χ) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((k : ℕ) : ℝ))) := by
  intro k χ hk m hm
  have : NeZero k := ⟨by omega⟩
  rw [rem66_cchi_eq_gaussSum_mulShift, rem66_cchi_one_eq_gaussSum,
    ← ZMod.coe_unitOfIsCoprime m hm, gaussSum_mulShift_eq, ← mul_assoc,
    MulChar.inv_apply_eq_inv']
  have h0 : χ ((ZMod.unitOfIsCoprime m hm : (ZMod k)ˣ) : ZMod k) ≠ 0 := by
    intro h0
    have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfIsCoprime m hm)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [mul_inv_cancel₀ h0, one_mul]

/-- P0015 Lemma 5.3, page 358, PROVED from its one line proof `mv_lemma53_shift` and Lemma 5.2:
for `χ` mod `k` induced by the primitive `χ*` mod `r` and `(m, k) = 1`,
`c_χ(m) = χ̄*(m) μ(k/r) χ*(k/r) τ(χ*)`. -/
private theorem mv_lemma53 (H52 : type_of% @mv_lemma52)
    (r k : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ k) (hk : 1 ≤ k) (hp : ψ.IsPrimitive)
    (m : ℤ) (hm : IsCoprime m k) :
    (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ))) =
      ψ⁻¹ (m : ZMod r) * ((ArithmeticFunction.moebius (k / r) : ℤ) : ℂ) *
        ψ ((k / r : ℕ) : ZMod r) * (∑ hr66 ∈ Finset.range (r), (ψ) (hr66 : ZMod (r)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((r : ℕ) : ℝ))) := by
  have s := mv_lemma53_shift k (changeLevel h ψ) hk m hm
  rw [changeLevel_eq_cast_of_dvd' ψ h hm, H52 r k ψ h hk hp] at s
  have hmr : IsCoprime m (r : ℤ) := hm.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr h)
  have hu : IsUnit ((m : ℤ) : ZMod r) := by
    rw [← ZMod.coe_unitOfIsCoprime m hmr]; exact Units.isUnit _
  have hinv : ψ⁻¹ (m : ZMod r) * ψ (m : ZMod r) = 1 := by
    rw [MulChar.inv_apply_eq_inv']
    have : ψ (m : ZMod r) ≠ 0 := by
      intro h0
      have := DirichletCharacter.unit_norm_eq_one ψ hu.unit
      rw [IsUnit.unit_spec, h0, norm_zero] at this
      exact zero_ne_one this
    exact inv_mul_cancel₀ this
  calc (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ)))
      = ψ⁻¹ (m : ZMod r) * (ψ (m : ZMod r) * (∑ hr66 ∈ Finset.range (k), ((changeLevel h ψ)) (hr66 : ZMod (k)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((k : ℕ) : ℝ)))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [s]; ring

/-- P0015 Lemma 5.4 proof, Case 1, page 359, PROVED through Mathlib's
`factorsThrough_of_gaussSum_ne_zero`, the argument of the paper. With `q₁ = q/(q,|m|)` and `χ`
mod `q` induced by the primitive `χ*` mod `r`, here `r = χ.conductor`: if `r ∤ q₁` then
`S(b) = 0` for every `(b, q₁) = 1` in (5.3), so `c_χ(m) = 0`. -/
private theorem mv_lemma54_case1 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    ¬ χ.conductor ∣ q / Nat.gcd q m.natAbs → (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = 0 := by
  intro q χ hq m hnd
  have : NeZero q := ⟨by omega⟩
  rw [rem66_cchi_eq_gaussSum_mulShift]
  by_contra hne
  apply hnd
  set g := Nat.gcd q m.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq1dvd : q / g ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have he : (ZMod.stdAddChar.mulShift (m : ZMod q)).mulShift ((q / g : ℕ) : ZMod q) = 1 := by
    rw [AddChar.mulShift_mulShift]
    have hz : (m : ZMod q) * ((q / g : ℕ) : ZMod q) = 0 := by
      obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hgq : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgq' : (g : ℤ) * ((q / g : ℕ) : ℤ) = q := by exact_mod_cast hgq
      rw [← Int.cast_natCast (R := ZMod q) (q / g), ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd, ht]
      exact ⟨t, by linear_combination t * hgq'⟩
    rw [hz, AddChar.mulShift_zero]
  have hf := factorsThrough_of_gaussSum_ne_zero _ hq1dvd he hne
  exact conductor_dvd_of_mem_conductorSet χ ((mem_conductorSet_iff χ).mpr hf)

/-- P0015 Lemma 5.4 proof, Case 2, page 359, the count behind `S(b) = χ*(b) φ(q)/φ(q₁)`,
PROVED: summing over the reduced residues mod `q` a function of the residue mod `q₁ | q`
gives the number of reduced residues mod `q` above `1` times the sum over reduced residues
mod `q₁`, since the reduction map on units is onto and its fibres are cosets. -/
private theorem mv_case2_fiber_sum {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hdvd : q₁ ∣ q) (H : ZMod q₁ → ℂ) :
    ∑ a : ZMod q, (if IsUnit a then H (ZMod.castHom hdvd (ZMod q₁) a) else 0) =
      ((univ.filter (fun a : ZMod q => IsUnit a ∧ ZMod.castHom hdvd (ZMod q₁) a = 1)).card : ℂ) *
        ∑ b : ZMod q₁, (if IsUnit b then H b else 0) := by
  classical
  set pr := ZMod.castHom hdvd (ZMod q₁) with hpr
  rw [← Finset.sum_fiberwise univ pr, mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  have hin : ∑ a ∈ univ.filter (fun a => pr a = b), (if IsUnit a then H (pr a) else 0) =
      ∑ a ∈ univ.filter (fun a => pr a = b), (if IsUnit a then H b else 0) := by
    refine sum_congr rfl (fun a ha => ?_)
    rw [(mem_filter.mp ha).2]
  rw [hin, ← sum_filter, filter_filter]
  by_cases hb : IsUnit b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), sum_const, nsmul_eq_mul]
    congr 2
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hdvd hb.unit
    have hu' : pr (u : ZMod q) = b := by
      have := congrArg (fun v : (ZMod q₁)ˣ => (v : ZMod q₁)) hu
      simpa [ZMod.unitsMap_def, hpr] using this
    refine Finset.card_nbij' (fun a => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * a) (fun a => (u : ZMod q) * a)
      ?_ ?_ ?_ ?_
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha ⊢
      refine ⟨(Units.isUnit _).mul ha.2, ?_⟩
      rw [map_mul, ha.1]
      have : pr ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * pr (u : ZMod q) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [hu'] at this; exact this
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha ⊢
      refine ⟨by rw [map_mul, ha.2, hu', mul_one], (Units.isUnit _).mul ha.1⟩
    · intro a _
      simp only [← mul_assoc, Units.mul_inv, one_mul]
    · intro a _
      simp only [← mul_assoc, Units.inv_mul, one_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [show (univ.filter (fun a : ZMod q => pr a = b ∧ IsUnit a)) = ∅ from ?_]
    · simp
    · ext a
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hab ha
      exact hb (hab ▸ ha.map pr)

/-- P0015 Lemma 5.4 proof, Case 2, pages 359 and 360, PROVED. With
`q₁ = q/(q,|m|)`, `m/q = m₁/q₁`, and `χ` mod `q` induced by the primitive `χ*` mod `r`: if
`r | q₁` then `S(b) = χ*(b) φ(q)/φ(q₁)` and `c_χ(m) = φ(q)/φ(q₁) c_{χ₁}(m₁)`, where `χ₁` is the
character mod `q₁` induced by `χ*`, here `changeLevel hd χ.primitiveCharacter`. -/
private theorem mv_lemma54_case2 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    ∀ hd : χ.conductor ∣ q / Nat.gcd q m.natAbs,
    (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) =
      ((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ)) *
        (∑ hr66 ∈ Finset.range ((q / Nat.gcd q m.natAbs)), ((changeLevel hd χ.primitiveCharacter)) (hr66 : ZMod ((q / Nat.gcd q m.natAbs))) * eC ((hr66 : ℝ) * (((m / (Nat.gcd q m.natAbs : ℤ))) : ℤ) / (((q / Nat.gcd q m.natAbs) : ℕ) : ℝ))) := by
  classical
  intro q χ hq m hd
  set g := Nat.gcd q m.natAbs with hg
  set q₁ := q / g with hq₁def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgq : g * q₁ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq₁pos : 0 < q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hgpos
  have : NeZero q := ⟨by omega⟩
  have : NeZero q₁ := ⟨by omega⟩
  have hq₁q : q₁ ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hmt : m / (g : ℤ) = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by exact_mod_cast hgpos.ne')
  rw [hmt]
  set ψ := χ.primitiveCharacter
  set χ₁ := changeLevel hd ψ with hχ₁
  have hχ : χ = changeLevel hq₁q χ₁ := by
    rw [hχ₁, ← changeLevel_trans]; exact (changeLevel_primitiveCharacter χ).symm
  set pr := ZMod.castHom hq₁q (ZMod q₁) with hpr
  set G : ZMod q₁ → ℂ := fun b => χ₁ b * (ZMod.stdAddChar.mulShift (t : ZMod q₁)) b with hG
  have hterm : ∀ a : ZMod q, χ a * (ZMod.stdAddChar.mulShift (m : ZMod q)) a =
      if IsUnit a then G (pr a) else 0 := by
    intro a
    by_cases ha : IsUnit a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), hG]
      simp only
      congr 1
      · rw [hχ, ← ha.unit_spec, changeLevel_eq_cast_of_dvd, hpr, ZMod.castHom_apply]
      · rw [AddChar.mulShift_apply, AddChar.mulShift_apply, hpr, ZMod.castHom_apply,
          ZMod.cast_eq_val]
        have e1 : (m : ZMod q) * a = ((m * a.val : ℤ) : ZMod q) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have e2 : (t : ZMod q₁) * ((a.val : ℕ) : ZMod q₁) = ((t * a.val : ℤ) : ZMod q₁) := by
          push_cast; rfl
        rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
        have hq0 : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁pos.ne'
        have hqC : (q : ℂ) = (g : ℂ) * q₁ := by exact_mod_cast hgq.symm
        rw [ht, hqC]
        push_cast
        field_simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), MulChar.map_nonunit _ ha, zero_mul]
  have hN := mv_case2_fiber_sum hq₁q G
  have hφ := mv_case2_fiber_sum hq₁q (fun _ => (1 : ℂ))
  have hcount : ∀ n : ℕ, [NeZero n] →
      ∑ a : ZMod n, (if IsUnit a then (1 : ℂ) else 0) = (n.totient : ℂ) := by
    intro n _
    have h := MulChar.sum_one_eq_card_units (R := ZMod n) (R' := ℂ)
    rw [ZMod.card_units_eq_totient] at h
    rw [← h]
    refine sum_congr rfl (fun a _ => ?_)
    by_cases ha : IsUnit a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), MulChar.one_apply ha]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), MulChar.map_nonunit _ ha]
  rw [hcount q, hcount q₁] at hφ
  set N := ((univ.filter (fun a : ZMod q => IsUnit a ∧ pr a = 1)).card : ℂ)
  have hφ1 : (q₁.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq₁pos).ne'
  have hNval : N = (q.totient : ℂ) / (q₁.totient : ℂ) := by
    rw [hφ]; field_simp
  have hG0 : ∑ b : ZMod q₁, (if IsUnit b then G b else 0) = ∑ b : ZMod q₁, G b := by
    refine sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsUnit b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), hG]; simp only; rw [MulChar.map_nonunit _ hb, zero_mul]
  rw [rem66_cchi_eq_gaussSum_mulShift, rem66_cchi_eq_gaussSum_mulShift]
  unfold gaussSum
  rw [sum_congr rfl (fun a _ => hterm a), hN, hG0, hNval]

/-- P0015 Lemma 5.4, display (5.1), pages 358 to 360, PROVED from Case 1, Case 2 and
Lemma 5.3, "But `(m₁, q₁) = 1`, so (5.1) now follows from Lemma 5.3". Let `χ` be a character
mod `q` induced by the primitive character `χ*` mod `r`, here `χ*` is `χ.primitiveCharacter`
and `r` is `χ.conductor`. For an arbitrary integer `m` put `q₁ = q/(q, |m|)`. If `r ∤ q₁` then
`c_χ(m) = 0`. If `r | q₁` then `c_χ(m) = χ̄*(m/(q,|m|)) φ(q)/φ(q₁) μ(q₁/r) χ*(q₁/r) τ(χ*)`. -/
private theorem mv_lemma54_of (H52 : type_of% @mv_lemma52)
    :
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → ∀ m : ℤ,
    (¬ χ.conductor ∣ q / Nat.gcd q m.natAbs → (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) = 0) ∧
    (χ.conductor ∣ q / Nat.gcd q m.natAbs →
      (∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) =
        χ.primitiveCharacter⁻¹ (((m / (Nat.gcd q m.natAbs : ℤ) : ℤ)) : ZMod χ.conductor) *
          ((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ)) *
          ((ArithmeticFunction.moebius (q / Nat.gcd q m.natAbs / χ.conductor) : ℤ) : ℂ) *
          χ.primitiveCharacter ((q / Nat.gcd q m.natAbs / χ.conductor : ℕ) : ZMod χ.conductor) *
          (∑ hr66 ∈ Finset.range (χ.conductor), (χ.primitiveCharacter) (hr66 : ZMod (χ.conductor)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((χ.conductor : ℕ) : ℝ)))) := by
  intro q χ hq m
  refine ⟨mv_lemma54_case1 q χ hq m, fun hd => ?_⟩
  set g := Nat.gcd q m.natAbs with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq₁ : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hgpos
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hmt : m / (g : ℤ) = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t (by exact_mod_cast hgpos.ne')
  have hcop : IsCoprime (m / (g : ℤ)) ((q / g : ℕ) : ℤ) := by
    rw [hmt, Int.isCoprime_iff_gcd_eq_one]
    have hna : m.natAbs = g * t.natAbs := by rw [ht, Int.natAbs_mul]; rfl
    have ht' : t.natAbs = m.natAbs / g := by
      rw [hna]; exact (Nat.mul_div_cancel_left _ hgpos).symm
    change Nat.gcd t.natAbs (q / g) = 1
    rw [ht', Nat.gcd_comm]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  rw [mv_lemma54_case2 q χ hq m hd, mv_lemma53 H52 χ.conductor (q / g) χ.primitiveCharacter hd hq₁
    (primitiveCharacter_isPrimitive χ) _ hcop]
  ring

/-! ### Consequences in norm form -/

/-- From Lemmas 5.1 and 5.2, PROVED: `|τ(χ̄χ₀)| ≤ r^{1/2}`, and `τ(χ̄χ₀) = 0` unless
`(q/r, r) = 1` and `μ(q/r)² = 1`, as used on page 360. -/
private theorem mv_tau_bound (H52 : type_of% @mv_lemma52)
    (r q : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ q) (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hp : ψ.IsPrimitive) :
    ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h ψ)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ ≤
      (if Nat.Coprime (q / r) r ∧ Squarefree (q / r) then Real.sqrt r else 0) := by
  have hinv : (changeLevel h ψ)⁻¹ = changeLevel h ψ⁻¹ := (map_inv _ _).symm
  have hpi : ψ⁻¹.IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]; exact hp
  rw [hinv, H52 r q ψ⁻¹ h hq hpi, norm_mul, norm_mul]
  have h51 := mv_lemma51_norm_le r ψ⁻¹ hr
  split_ifs with hc
  · have h1 : ‖((ArithmeticFunction.moebius (q / r) : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 : ‖ψ⁻¹ ((q / r : ℕ) : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    calc _ ≤ 1 * 1 * Real.sqrt r := by gcongr
      _ = _ := by ring
  · rw [not_and_or] at hc
    rcases hc with hc | hc
    · have : ψ⁻¹ ((q / r : ℕ) : ZMod r) = 0 :=
        MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime _ _).mp hu))
      simp [this]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hc]

/-- From Lemmas 5.1 and 5.4, PROVED: with `q₁ = q/(q,|m|)` and `r₃` the conductor of `χ`,
`|c_χ(m)| ≤ r₃^{1/2} φ(q)/φ(q₁)` if `r₃ | q₁`, and `c_χ(m) = 0` otherwise. -/
private theorem mv_cchi_bound (H52 : type_of% @mv_lemma52)
   
    (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (m : ℤ) :
    ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ)))‖ ≤
      (if χ.conductor ∣ q / Nat.gcd q m.natAbs then
        Real.sqrt χ.conductor * ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ))
      else 0) := by
  obtain ⟨h0, h1⟩ := mv_lemma54_of H52 q χ hq m
  split_ifs with hc
  · rw [h1 hc]
    have hc1 : 1 ≤ χ.conductor := by
      rcases Nat.eq_zero_or_pos χ.conductor with h | h
      · exact absurd (conductor_eq_zero_iff_level_eq_zero.mp h) (by omega)
      · exact h
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have h51 := mv_lemma51_norm_le _ χ.primitiveCharacter hc1
    have e1 : ‖χ.primitiveCharacter⁻¹ (((m / (Nat.gcd q m.natAbs : ℤ) : ℤ)) :
        ZMod χ.conductor)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have e2 : ‖((ArithmeticFunction.moebius (q / Nat.gcd q m.natAbs / χ.conductor) : ℤ) :
        ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have e3 : ‖χ.primitiveCharacter ((q / Nat.gcd q m.natAbs / χ.conductor : ℕ) :
        ZMod χ.conductor)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have e4 : ‖((q.totient : ℂ) / ((q / Nat.gcd q m.natAbs).totient : ℂ))‖ =
        (q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ) := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    rw [e4]
    have h5 : 0 ≤ (q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ) := by positivity
    calc _ ≤ 1 * ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ)) * 1 * 1 *
          Real.sqrt χ.conductor := by gcongr
      _ = _ := by ring
  · rw [h0 hc, norm_zero]

/-! ### The arithmetic of page 360, PROVED -/

/-- P0015 page 360, PROVED: "If `q` gives rise to a non-zero term in the sum then
`(q/rᵢ, rᵢ) = 1` and `μ(q/rᵢ)² = 1`, `i = 1, 2`, from which we deduce that `(k, r₄) = 1` and
`μ(k)² = 1`", with `q = r₄ k`, `r₄ = [r₁, r₂]`. -/
private theorem mv_p360_k_coprime (r₁ r₂ q : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : r₁ ∣ q) (h₂ : r₂ ∣ q)
    (c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁))
    (c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)) :
    Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) := by
  set r₄ := Nat.lcm r₁ r₂
  have h4 : r₄ ∣ q := Nat.lcm_dvd h₁ h₂
  obtain ⟨k, hk⟩ := h4
  have hr₄ : 0 < r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hqk : q / r₄ = k := by rw [hk]; exact Nat.mul_div_cancel_left k hr₄
  obtain ⟨t₁, ht₁⟩ := Nat.dvd_lcm_left r₁ r₂
  obtain ⟨t₂, ht₂⟩ := Nat.dvd_lcm_right r₁ r₂
  have hq₁ : q / r₁ = t₁ * k := by
    rw [hk, show r₄ = r₁ * t₁ from ht₁, mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  have hq₂ : q / r₂ = t₂ * k := by
    rw [hk, show r₄ = r₂ * t₂ from ht₂, mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [hqk]
  have hd₁ : k ∣ q / r₁ := hq₁ ▸ dvd_mul_left k t₁
  have hd₂ : k ∣ q / r₂ := hq₂ ▸ dvd_mul_left k t₂
  refine ⟨?_, c₁.2.squarefree_of_dvd hd₁⟩
  have k1 : Nat.Coprime k r₁ := Nat.Coprime.coprime_dvd_left hd₁ c₁.1
  have k2 : Nat.Coprime k r₂ := Nat.Coprime.coprime_dvd_left hd₂ c₂.1
  exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul r₁ r₂) (Nat.Coprime.mul_right k1 k2)

/-- P0015 page 360, PROVED: for `q = r₄ k` with `(k, r₄) = 1`,
`q/(q,m) = (r₄/r₅)(k/(k,m))` with `r₅ = (r₄, m)`, and the two factors are coprime; so
`φ(q/(q,m)) = φ(k/(k,m)) φ(r₄/r₅)`. -/
private theorem mv_p360_q1 (r₄ k n : ℕ) (hc : Nat.Coprime k r₄) :
    (r₄ * k) / Nat.gcd (r₄ * k) n = (r₄ / Nat.gcd r₄ n) * (k / Nat.gcd k n) ∧
      Nat.Coprime (r₄ / Nat.gcd r₄ n) (k / Nat.gcd k n) := by
  have hg : Nat.gcd (r₄ * k) n = Nat.gcd r₄ n * Nat.gcd k n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hc.symm, Nat.gcd_comm n r₄, Nat.gcd_comm n k]
  refine ⟨?_, ?_⟩
  · rw [hg, Nat.div_mul_div_comm (Nat.gcd_dvd_left r₄ n) (Nat.gcd_dvd_left k n)]
  · exact Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r₄ n))
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n)) hc.symm)

/-- P0015 page 360, PROVED: "Clearly `r₃ | r₄`": the conductor of `χ₁χ₂χ₀` divides `[r₁, r₂]`. -/
private theorem mv_p360_r3_dvd (r₁ r₂ q : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂) (hq : 1 ≤ q) (h : r₁ ∣ q ∧ r₂ ∣ q) :
    (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂).conductor ∣ Nat.lcm r₁ r₂ := by
  have : NeZero q := ⟨by omega⟩
  have h4 : Nat.lcm r₁ r₂ ∣ q := Nat.lcm_dvd h.1 h.2
  have e : changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂ = changeLevel h4
      (changeLevel (Nat.dvd_lcm_left r₁ r₂) ψ₁ * changeLevel (Nat.dvd_lcm_right r₁ r₂) ψ₂) := by
    rw [map_mul, ← changeLevel_trans, ← changeLevel_trans]
  rw [e]
  exact conductor_dvd_of_mem_conductorSet _ ((mem_conductorSet_iff _).mpr
    (changeLevel_factorsThrough _ _))

/-! ### Assembly of display (5.5) termwise -/

/-- P0015 Lemma 5.5 proof, display (5.5) termwise, page 360, PROVED sorry free from
Lemmas 5.1, 5.3 and 5.4, proved here, and Lemma 5.2 as a hypothesis: the exact statement of
`lem55_termwise`, with the absolute constant `C = 1`. -/
private theorem lem55_termwise_of_leaves (H52 : type_of% @mv_lemma52)
    :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq h
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set n := m.natAbs with hn
  set χ := changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂ with hχ
  have hr₄ : 0 < r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hb₁ := mv_tau_bound H52 r₁ q ψ₁ h.1 hr₁ hq hp₁
  have hb₂ := mv_tau_bound H52 r₂ q ψ₂ h.2 hr₂ hq hp₂
  have hcb := mv_cchi_bound H52 q χ hq m
  rw [← hn] at hcb
  rw [norm_mul, norm_mul]
  set X := ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ)))‖
  set Y := ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖
  set Z := ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hZ0 : 0 ≤ Z := norm_nonneg _
  set k := q / r₄ with hkdef
  have hqk : q = r₄ * k := (Nat.mul_div_cancel' (Nat.lcm_dvd h.1 h.2)).symm
  have hRHS : 0 ≤ (1 : ℝ) * (Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) /
      ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ n).totient : ℝ))) *
      (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else 0) := by
    have : 0 ≤ (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else (0 : ℝ)) := by
      split_ifs <;> positivity
    positivity
  by_cases c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₁)] at hb₁
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₁ hY0]; ring, zero_div]; exact hRHS
  by_cases c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₂)] at hb₂
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₂ hZ0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₁)] at hb₁
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₂)] at hb₂
  have hk := mv_p360_k_coprime r₁ r₂ q hr₁ hr₂ h.1 h.2 c₁ c₂
  rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hRHS ⊢
  by_cases c₃ : χ.conductor ∣ q / Nat.gcd q n
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₃)] at hcb
    rw [show X * Y * Z = 0 by rw [le_antisymm hcb hX0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₃)] at hcb
  -- the arithmetic of page 360
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hqk; omega
    · exact h0
  obtain ⟨hq1, hcop⟩ := mv_p360_q1 r₄ k n hk.1
  set A := r₄ / Nat.gcd r₄ n with hA
  set B := k / Nat.gcd k n with hB
  have hApos : 0 < A := Nat.div_pos (Nat.le_of_dvd hr₄ (Nat.gcd_dvd_left r₄ n))
    (Nat.gcd_pos_of_pos_left _ hr₄)
  have hBpos : 0 < B := Nat.div_pos (Nat.le_of_dvd hkpos (Nat.gcd_dvd_left k n))
    (Nat.gcd_pos_of_pos_left _ hkpos)
  have hq1' : q / Nat.gcd q n = A * B := by rw [hqk]; exact hq1
  have hφq : q.totient = r₄.totient * k.totient := by
    rw [hqk]; exact Nat.totient_mul hk.1.symm
  have hφq1 : (q / Nat.gcd q n).totient = A.totient * B.totient := by
    rw [hq1']; exact Nat.totient_mul hcop
  have hr3 : χ.conductor ∣ r₄ := mv_p360_r3_dvd r₁ r₂ q ψ₁ ψ₂ hq h
  have hr3B : Nat.Coprime χ.conductor B :=
    Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
      (Nat.Coprime.coprime_dvd_left hr3 hk.1.symm)
  have hr3A : χ.conductor ∣ A := by
    rw [hq1'] at c₃; exact hr3B.dvd_of_dvd_mul_right c₃
  have hr3le : (χ.conductor : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd hApos hr3A
  have hAR : ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) = (r₁ : ℝ) * r₂ * A := by
    have hg0 : ((Nat.gcd r₄ n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₄).ne'
    rw [hA, Nat.cast_div (Nat.gcd_dvd_left r₄ n) hg0, mul_div_assoc]
  rw [hAR]
  rw [hφq1] at hcb
  rw [hφq] at hcb ⊢
  have ha : 0 < (r₄.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₄
  have hb : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hkpos
  have hc : 0 < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hApos
  have hd : 0 < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hBpos
  push_cast at hcb ⊢
  set a := (r₄.totient : ℝ)
  set b := (k.totient : ℝ)
  set c := (A.totient : ℝ)
  set d := (B.totient : ℝ)
  have hS : Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂ ≤
      Real.sqrt ((r₁ : ℝ) * r₂ * A) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [show (0 : ℝ) ≤ (r₁ : ℝ) * r₂ by positivity]
  have hS0 : 0 ≤ Real.sqrt χ.conductor := Real.sqrt_nonneg _
  calc X * Y * Z / (a * b) ^ 2
      ≤ Real.sqrt χ.conductor * (a * b / (c * d)) * Real.sqrt r₁ * Real.sqrt r₂ /
          (a * b) ^ 2 := by gcongr
    _ = (Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂) / (a * c * (b * d)) := by
          field_simp
    _ ≤ Real.sqrt ((r₁ : ℝ) * r₂ * A) / (a * c * (b * d)) := by gcongr
    _ = _ := by field_simp

/-- The exact statement of `lem55_termwise`, PROVED sorry free, from Lemma 5.2 `mv_lemma52`,
proved above. -/
private theorem lem55_termwise_split :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) :=
  lem55_termwise_of_leaves mv_lemma52

open DirichletCharacter in
private theorem lem55_termwise :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0)
    ) := lem55_termwise_split

open DirichletCharacter in
/-- P0015 Lemma 5.5, display (5.4), page 360: the exact statement of `rem66_lemma55`, PROVED
sorry free from the four leaves of its proof on pages 360 and 361. -/
private theorem lemma55_of_leaves (H1 : type_of% @lem55_termwise) (H2 : type_of% @lem55_ksum)
    (H3 : type_of% @lem55_pi12) (H4 : type_of% @lem55_prod_combine) :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), ψ₁.IsPrimitive → ψ₂.IsPrimitive → ∀ m : ℤ, m ≠ 0 →
    ∀ N : ℕ, ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0) ≤ C * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ))
    ) := by
  classical
  obtain ⟨C1, hC1, h1⟩ := H1
  obtain ⟨C2, hC2, h2⟩ := H2
  obtain ⟨C3, hC3, h3⟩ := H3
  refine ⟨C1 * C2 * C3, by positivity, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hp₁ hp₂ m hm N
  have hρ : 0 ≤ C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨h, -⟩
    have := (mem_Icc.mp hq).1
    rw [hr₁, zero_dvd_iff] at h
    omega
  rcases Nat.eq_zero_or_pos r₂ with hr₂ | hr₂
  · refine le_trans (le_of_eq (sum_eq_zero fun q hq => dif_neg ?_)) hρ
    rintro ⟨-, h⟩
    have := (mem_Icc.mp hq).1
    rw [hr₂, zero_dvd_iff] at h
    omega
  set r₄ := Nat.lcm r₁ r₂ with hr₄
  have hr₄1 : 1 ≤ r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  set A := Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ m.natAbs)) /
    ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ m.natAbs).totient : ℝ)) with hA
  have hA0 : 0 ≤ A := by positivity
  set g : ℕ → ℝ := fun q => if r₄ ∣ q then
      (if Nat.Coprime (q / r₄) r₄ ∧ Squarefree (q / r₄) then
        1 / (((q / r₄).totient : ℝ) * (((q / r₄) / Nat.gcd (q / r₄) m.natAbs).totient : ℝ))
      else 0) else 0 with hg
  set P1 := ∏ p ∈ m.natAbs.primeFactors.filter (fun p => ¬ p ∣ r₄), (1 - 1 / (p : ℝ))⁻¹
  set P2 := ∏ p ∈ (Nat.gcd r₄ m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹
  have hP1 : 0 ≤ P1 := lem55_euler_nonneg _ (fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  have hP2 : 0 ≤ P2 := lem55_euler_nonneg _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  calc ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0)
        ≤ ∑ q ∈ Icc 1 N, C1 * A * g q := by
          refine sum_le_sum (fun q hq => ?_)
          have hq1 := (mem_Icc.mp hq).1
          by_cases h : r₁ ∣ q ∧ r₂ ∣ q
          · rw [dif_pos h]
            have hd : r₄ ∣ q := Nat.lcm_dvd h.1 h.2
            have := h1 r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq1 h
            simp only [hg, if_pos hd]
            exact this
          · rw [dif_neg h]
            have : 0 ≤ g q := by
              simp only [hg]
              split_ifs <;> positivity
            positivity
    _ = C1 * A * ∑ q ∈ Icc 1 N, g q := by rw [mul_sum]
    _ ≤ C1 * A * (C2 * P1) := mul_le_mul_of_nonneg_left (h2 r₄ hr₄1 m hm N) (by positivity)
    _ ≤ C1 * (C3 * P2) * (C2 * P1) := by
          gcongr
          exact h3 r₁ r₂ hr₁ hr₂ m hm
    _ = C1 * C2 * C3 * (P1 * P2) := by ring
    _ = C1 * C2 * C3 * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ)) := by
          rw [H4 r₄ hr₄1 m hm]

open DirichletCharacter in
private theorem rem66_lemma55 :
    (
∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), ψ₁.IsPrimitive → ψ₂.IsPrimitive → ∀ m : ℤ, m ≠ 0 →
    ∀ N : ℕ, ∑ q ∈ Icc 1 N, (if h : r₁ ∣ q ∧ r₂ ∣ q then
        ‖(∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((m) : ℤ) / ((q : ℕ) : ℝ))) *
          (∑ hr66 ∈ Finset.range (q), ((changeLevel h.1 ψ₁)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), ((changeLevel h.2 ψ₂)⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
          (q.totient : ℝ) ^ 2
      else 0) ≤ C * ((m.natAbs : ℝ) / (m.natAbs.totient : ℝ))
    ) :=
  lemma55_of_leaves lem55_termwise lem55_ksum lem55_pi12 lem55_prod_combine

open DirichletCharacter in
/-- P0015 display (6.8), page 362, the first sum, PROVED from the grouping lemma, Lemma 5.5 with
`χ₂` the character mod `1`, and Lemma 5.2 `τ(χ̄₀) = μ(q)`:
`Σ_{q≤P} μ(q)²φ(q)⁻² Σ_χ |c_χ(-n) τ(χ̄)| W(χ*) ≪ n φ(n)⁻¹ W`. -/
private theorem rem66_group_second_of (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ P X : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ q ∈ Icc 1 ⌊P⌋₊, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) ≤ C * ((n : ℝ) / (n.totient : ℝ)) * mvW P X := by
  classical
  obtain ⟨C, hC, h55⟩ := hL
  refine ⟨C, hC, fun P X n hn => ?_⟩
  set N := ⌊P⌋₊
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set F : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q χ =>
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 *
      ‖(∑ hr66 ∈ Finset.range (q), (χ) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ with hF
  set D : ℕ → ℕ → ℝ := fun q r => if h : r ∣ q then
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        F q (changeLevel h ψ.1) * Wnorm P X ψ.1 else 0 with hD
  have step1 : ∀ q ∈ Icc 1 N, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) = ∑ r ∈ Icc 1 N, D q r := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    have e1 : ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) = ∑ᶠ χ : DirichletCharacter ℂ q,
        F q χ * (fun r (ψ : DirichletCharacter ℂ r) => Wnorm P X ψ) χ.conductor
          χ.primitiveCharacter := by

      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
      refine sum_congr rfl (fun χ _ => ?_)
      simp only [hF]; ring
    rw [e1, rem66_group_by_primitive hq1 (F q) (fun r ψ => Wnorm P X ψ)]
    refine sum_subset (Icc_subset_Icc le_rfl hqN) (fun r hrN hrq => ?_)
    have : ¬ r ∣ q := by
      intro h; apply hrq; rw [mem_Icc] at hrN ⊢
      exact ⟨hrN.1, Nat.le_of_dvd (by omega) h⟩
    simp only [dif_neg this]
  rw [sum_congr rfl step1, sum_comm]
  unfold mvW
  rw [mul_sum]
  refine sum_le_sum (fun r hr => ?_)
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hW : ∀ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, 0 ≤ Wnorm P X ψ.1 :=
    fun ψ => Real.sqrt_nonneg _
  have e2 : ∑ q ∈ Icc 1 N, D q r = ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
      (∑ q ∈ Icc 1 N, if h : r ∣ q then F q (changeLevel h ψ.1) else 0) * Wnorm P X ψ.1 := by
    simp only [hD, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun q _ => ?_)
    by_cases h : r ∣ q
    · simp only [dif_pos h, finsum_eq_sum_of_fintype]
    · simp only [dif_neg h, zero_mul, sum_const_zero]
  rw [e2, finsum_eq_sum_of_fintype, mul_sum]
  refine sum_le_sum (fun ψ _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (hW ψ)
  have h1 := h55 r 1 ψ.1 1 ψ.2 isPrimitive_one_level_one (-(n : ℤ)) (by omega) N
  have hnat : (-(n : ℤ)).natAbs = n := by simp
  rw [hnat] at h1
  refine le_trans (le_of_eq (sum_congr rfl (fun q hq => ?_))) h1
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  by_cases h : r ∣ q
  · rw [dif_pos h, dif_pos ⟨h, one_dvd q⟩]
    have ht : (∑ hr66 ∈ Finset.range (q), ((1 : DirichletCharacter ℂ q)) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) =
        ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
      have := rem66_tau_principal q hq1; rwa [inv_one] at this
    simp only [hF, changeLevel_one, mul_one, inv_one, ht]
    rw [norm_mul _ (((ArithmeticFunction.moebius q : ℤ) : ℂ)), Complex.norm_intCast]
    have habs : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 := by
      rw [← Int.cast_abs, ← Int.cast_pow, ArithmeticFunction.abs_moebius,
        ArithmeticFunction.moebius_sq]
    rw [habs]; ring
  · rw [dif_neg h, dif_neg (fun h' => h h'.1)]

open Classical DirichletCharacter in
/-- The grouping of P0015 page 362 before (6.8) with finite sums and the range of `r` widened
to `1 ≤ r ≤ N` for `q ≤ N`. -/
private lemma rem66_group_sum {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (hqN : q ≤ N)
    (F : DirichletCharacter ℂ q → ℝ) (H : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    ∑ χ : DirichletCharacter ℂ q, F χ * H χ.conductor χ.primitiveCharacter =
      ∑ r ∈ Icc 1 N, if h : r ∣ q then
        ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, F (changeLevel h ψ.1) * H r ψ.1
      else 0 := by
  classical
  rw [← finsum_eq_sum_of_fintype, rem66_group_by_primitive hq F H]
  refine sum_subset (Icc_subset_Icc le_rfl hqN) (fun r hrN hrq => ?_) |>.trans ?_
  · have : ¬ r ∣ q := by
      intro h; apply hrq; rw [mem_Icc] at hrN ⊢
      exact ⟨hrN.1, Nat.le_of_dvd (by omega) h⟩
    simp only [dif_neg this]
  · refine sum_congr rfl (fun r _ => ?_)
    by_cases h : r ∣ q
    · simp only [dif_pos h, finsum_eq_sum_of_fintype]
    · simp only [dif_neg h]

open DirichletCharacter in
/-- P0015 display (6.8), page 362, the second sum, PROVED from the grouping lemma twice and
Lemma 5.5: `Σ_{q≤P} φ(q)⁻² Σ_{χ,χ'} |c_{χχ'}(-n) τ(χ̄) τ(χ̄')| W(χ*) W(χ'*) ≪ n φ(n)⁻¹ W²`. -/
private theorem rem66_group_third_of (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ P X : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∑ q ∈ Icc 1 ⌊P⌋₊, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) ≤ C * ((n : ℝ) / (n.totient : ℝ)) * mvW P X ^ 2 := by
  classical
  obtain ⟨C, hC, h55⟩ := hL
  refine ⟨C, hC, fun P X n hn => ?_⟩
  set N := ⌊P⌋₊
  set ρ := (n : ℝ) / (n.totient : ℝ)
  set G : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℝ := fun q χ χ' =>
    ‖(∑ hr66 ∈ Finset.range (q), ((χ * χ')) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * (((-(n : ℤ))) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range (q), (χ'⁻¹) (hr66 : ZMod (q)) * eC ((hr66 : ℝ) * ((1) : ℤ) / ((q : ℕ) : ℝ)))‖ /
      (q.totient : ℝ) ^ 2 with hG
  set Wf : (r : ℕ) → DirichletCharacter ℂ r → ℝ := fun r ψ => Wnorm P X ψ with hWf
  set E : ℕ → ℕ → ℕ → ℝ := fun q r₁ r₂ => if h : r₁ ∣ q ∧ r₂ ∣ q then
      ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) * Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1
      else 0 with hE
  have step1 : ∀ q ∈ Icc 1 N, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) = ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, E q r₁ r₂ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqN : q ≤ N := (mem_Icc.mp hq).2
    have e1 : (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        (G q χ χ' * Wf χ.conductor χ.primitiveCharacter) *
          Wf χ'.conductor χ'.primitiveCharacter := by

      simp only [finsum_eq_sum_of_fintype]
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun χ _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun χ' _ => ?_)
      simp only [hG, hWf]; ring
    rw [e1]
    simp_rw [rem66_group_sum hq1 N hqN _ Wf]
    rw [sum_comm]
    have e2 : ∀ r₂ ∈ Icc 1 N, (∑ χ : DirichletCharacter ℂ q, if h : r₂ ∣ q then
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          G q χ (changeLevel h ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Wf r₂ ψ₂.1
        else 0) = ∑ r₁ ∈ Icc 1 N, E q r₁ r₂ := by
      intro r₂ _
      by_cases h2 : r₂ ∣ q
      · simp only [dif_pos h2]
        have e3 : ∀ χ : DirichletCharacter ℂ q, ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            G q χ (changeLevel h2 ψ₂.1) * Wf χ.conductor χ.primitiveCharacter * Wf r₂ ψ₂.1 =
            (∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
              G q χ (changeLevel h2 ψ₂.1) * Wf r₂ ψ₂.1) * Wf χ.conductor χ.primitiveCharacter := by
          intro χ; rw [sum_mul]; refine sum_congr rfl (fun ψ₂ _ => by ring)
        simp_rw [e3]
        rw [rem66_group_sum hq1 N hqN _ Wf]
        refine sum_congr rfl (fun r₁ _ => ?_)
        by_cases h1 : r₁ ∣ q
        · simp only [hE, dif_pos h1, dif_pos (And.intro h1 h2), sum_mul]
          refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => ?_))
          simp only [hWf]; ring
        · simp only [hE, dif_neg h1]
          rw [dif_neg (fun h => h1 h.1)]
      · simp only [dif_neg h2, sum_const_zero]
        refine (sum_eq_zero (fun r₁ _ => ?_)).symm
        simp only [hE]; rw [dif_neg (fun h => h2 h.2)]
    rw [sum_congr rfl e2, sum_comm]
  rw [sum_congr rfl step1, sum_comm]
  rw [sum_congr rfl (fun r₁ _ => sum_comm)]
  -- now Σ_{r₁} Σ_{r₂} Σ_q E q r₁ r₂
  set w : ℕ → ℝ := fun r => ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}, Wnorm P X ψ.1
    with hw
  have hmv : mvW P X = ∑ r ∈ Icc 1 N, w r := by
    unfold mvW; refine sum_congr rfl (fun r _ => ?_); rw [finsum_eq_sum_of_fintype]
  have hbound : ∀ r₁ ∈ Icc 1 N, ∀ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂ ≤ C * ρ * (w r₁ * w r₂) := by
    intro r₁ _ r₂ _
    set K : ℕ → {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive} →
        {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive} → ℝ := fun q ψ₁ ψ₂ =>
      if h : r₁ ∣ q ∧ r₂ ∣ q then G q (changeLevel h.1 ψ₁.1) (changeLevel h.2 ψ₂.1) else 0
      with hK
    have eq1 : ∑ q ∈ Icc 1 N, E q r₁ r₂ =
        ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
          ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
            (∑ q ∈ Icc 1 N, K q ψ₁ ψ₂) * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := by
      calc ∑ q ∈ Icc 1 N, E q r₁ r₂
          = ∑ q ∈ Icc 1 N, ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := by
            refine sum_congr rfl (fun q _ => ?_)
            by_cases h : r₁ ∣ q ∧ r₂ ∣ q
            · simp only [hE, hK, dif_pos h]
              refine sum_congr rfl (fun ψ₁ _ => sum_congr rfl (fun ψ₂ _ => by ring))
            · simp only [hE, hK, dif_neg h, zero_mul, sum_const_zero]
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) := sum_comm
        _ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
              ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive}, ∑ q ∈ Icc 1 N,
                K q ψ₁ ψ₂ * (Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1) :=
            sum_congr rfl (fun ψ₁ _ => sum_comm)
        _ = _ := by simp only [sum_mul]
    rw [eq1]
    have hw1 : w r₁ * w r₂ = ∑ ψ₁ : {ψ : DirichletCharacter ℂ r₁ // ψ.IsPrimitive},
        ∑ ψ₂ : {ψ : DirichletCharacter ℂ r₂ // ψ.IsPrimitive},
          Wnorm P X ψ₁.1 * Wnorm P X ψ₂.1 := by
      simp only [hw]; rw [sum_mul_sum]
    rw [hw1, mul_sum]
    refine sum_le_sum (fun ψ₁ _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun ψ₂ _ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h1 := h55 r₁ r₂ ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 (-(n : ℤ)) (by omega) N
    have hnat : (-(n : ℤ)).natAbs = n := by simp
    rw [hnat] at h1
    exact h1
  have hw0 : ∀ r, 0 ≤ w r := fun r => sum_nonneg (fun ψ _ => Real.sqrt_nonneg _)
  calc ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, ∑ q ∈ Icc 1 N, E q r₁ r₂
      ≤ ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, C * ρ * (w r₁ * w r₂) :=
        sum_le_sum (fun r₁ h1 => sum_le_sum (fun r₂ h2 => hbound r₁ h1 r₂ h2))
    _ = C * ρ * mvW P X ^ 2 := by
        rw [hmv, sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun r₁ _ => ?_)
        rw [mul_sum]

/-! ### Assembly -/

/-- `A₂ ≥ 0`, the first sum of P0015 display (6.6) has nonnegative terms. -/
private lemma rem66_A2_nonneg (P X : ℝ) (q n : ℕ) : 0 ≤ ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) := by

  refine mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (finsum_nonneg (fun χ => ?_))
  exact mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- For `δ < 1/100` and `X ≥ 4`, `2P ≤ X` with `P = X^{6δ}`, the range where P0015 display (6.7)
applies. -/
private lemma rem66_two_P_le (δ X : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) (hX : 4 ≤ X) :
    2 * X ^ (6 * δ) ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have h1 : X ^ (6 * δ) ≤ X ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : X ^ ((1 : ℝ) / 2) = Real.sqrt X := (Real.sqrt_eq_rpow X).symm
  have h3 : 2 ≤ Real.sqrt X := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX
  have h4 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  rw [h2] at h1
  nlinarith

/-- P0015 displays (6.1) to (6.9), pages 361 to 363, the statement of `mv_remainder_66_68`,
PROVED sorry free CONDITIONAL ON Lemma 5.5 of page 360, passed as the hypothesis `hL`. -/
private theorem rem66_of_lemma55 (hL : type_of% @rem66_lemma55) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) -
          ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, mainWeight q n * arcIntegral (X ^ (6 * δ)) X q n‖ ≤
        C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  obtain ⟨C2, hC2, h2⟩ := rem66_group_second_of hL
  obtain ⟨C3, hC3, h3⟩ := rem66_group_third_of hL
  refine ⟨2 * C2 + C3, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨X₁, hX₁⟩ := rem66_arc_decomp δ hδ hδ1
  refine ⟨max X₁ 4, ?_⟩
  intro X hX n hn hnX
  have hXa : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX4 : (4 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX0.le _
  have hPX : 2 * P ≤ X := rem66_two_P_le δ X hδ hδ1 hX4
  set s := Icc 1 ⌊P⌋₊ with hs
  have hqs : ∀ q ∈ s, 1 ≤ q ∧ (q : ℝ) ≤ P := fun q hq =>
    ⟨(mem_Icc.mp hq).1, le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (Nat.floor_le hP0)⟩
  have hdiff : R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n =
      ∑ q ∈ s, ((2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))) := by
    rw [hX₁ X hXa n, ← sum_sub_distrib]
    refine sum_congr rfl (fun q hq => ?_)
    rw [rem66_expand_64 P X q n (hqs q hq).1 (hqs q hq).2]
    ring
  rw [hdiff]
  set W := mvW P X
  set ρ := (n : ℝ) / (n.totient : ℝ)
  have hρ0 : 0 ≤ ρ := by positivity
  have hW0 : 0 ≤ W := sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hterm : ∀ q ∈ s, ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ ≤
      2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
    intro q hq
    obtain ⟨hq1, hqP⟩ := hqs q hq
    have hT := rem66_T_L2 P X q hq1 hP0 hX0 hPX
    have hsT := Real.sqrt_le_sqrt hT
    have hA := rem66_A2_nonneg P X q n
    calc ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖
        ≤ ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n))))‖ + ‖(1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ := norm_add_le _ _
      _ ≤ 2 * Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)), ‖T P X η‖ ^ 2) *
            ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) :=
          add_le_add (rem66_cs_second P X q n hq1 hqP hX0) (rem66_cs_third P X q n hq1 hqP hX0)
      _ ≤ 2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
          gcongr
  calc ‖∑ q ∈ s, ((2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n)))))‖
      ≤ ∑ q ∈ s, ‖(2 * ((ArithmeticFunction.moebius (q) : ℤ) : ℂ) / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), (∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
      ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), T (P) (X) η * Wchi (P) (X) χ η * eC (-(η * (n)))) + (1 / (((q).totient : ℂ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      (∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) *
        ∫ η in (-((P) / ((q) * (X))))..((P) / ((q) * (X))), Wchi (P) (X) χ η * Wchi (P) (X) χ' η * eC (-(η * (n))))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ s, (2 * Real.sqrt X * ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter)) := sum_le_sum hterm
    _ = 2 * Real.sqrt X * ∑ q ∈ s, ((((ArithmeticFunction.moebius (q) : ℤ) : ℝ) ^ 2 / ((q).totient : ℝ) ^ 2) *
    ∑ᶠ χ : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), (χ) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ * Wnorm (P) (X) χ.primitiveCharacter) + ∑ q ∈ s, (1 / ((q).totient : ℝ) ^ 2 *
    ∑ᶠ χ : DirichletCharacter ℂ (q), ∑ᶠ χ' : DirichletCharacter ℂ (q),
      ‖(∑ hr66 ∈ Finset.range ((q)), ((χ * χ')) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * (((-((n) : ℤ))) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ))) * (∑ hr66 ∈ Finset.range ((q)), (χ'⁻¹) (hr66 : ZMod ((q))) * eC ((hr66 : ℝ) * ((1) : ℤ) / (((q) : ℕ) : ℝ)))‖ *
        Wnorm (P) (X) χ.primitiveCharacter * Wnorm (P) (X) χ'.primitiveCharacter) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * Real.sqrt X * (C2 * ρ * W) + C3 * ρ * W ^ 2 := by
        gcongr
        · exact h2 P X n hn
        · exact h3 P X n hn
    _ ≤ (2 * C2 + C3) * ρ * (W * Real.sqrt X + W ^ 2) := by
        have h1 : 0 ≤ C3 * ρ * (W * Real.sqrt X) := by positivity
        have h2' : 0 ≤ 2 * C2 * ρ * W ^ 2 := by positivity
        nlinarith

/-- P0015 displays (6.1) to (6.9), pages 361 to 363: the exact statement of
`mv_remainder_66_68`. PROVED from the leaves above; the only leaf left is `rem66_lemma55`. -/
private theorem rem66_of_leaves : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) -
          ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, mainWeight q n * arcIntegral (X ^ (6 * δ)) X q n‖ ≤
        C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) :=
  rem66_of_lemma55 rem66_lemma55

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 eC nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
  (singularSeries NoExceptionalReal Lemma2NoExcBP SingularSeriesEvenLowerBP exp_neg_le_inv
    noExceptionalReal_of_selected_one)

/-! ### The leaves -/

/-- LEAF: P0015 displays (6.1) to (6.9), pages 361 to 363, class HARD.
For `α ∈ 𝔐(q,a)` expand `S(α)` by characters, (6.1) and (6.2); square, (6.3); integrate over the
arcs of modulus `q`, (6.4); bound the second and third terms by Cauchy Schwarz with (6.7)
`∫|T|² ≤ X`, giving (6.6); group by primitive characters and apply Lemma 5.5, giving (6.8):
the remainder is `≪ n φ(n)⁻¹ (W X^{1/2} + W²)` with `W` of (6.9). Constants absolute, P0015 page
354. No zero free hypothesis is used, since `W(χ,η)` is defined without the exceptional term. -/
theorem mv_remainder_66_68 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) -
          ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, mainWeight q n * arcIntegral (X ^ (6 * δ)) X q n‖ ≤
        C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  exact rem66_of_lemma55 rem66_lemma55

/-- LEAF: P0015 displays (6.10) and (6.11), page 363, class MEDIUM.
`T(η) ≪ ‖η‖⁻¹` gives `∫_{1/qQ}^{1/2} |T|² ≪ qQ`, so the arc integral is
`∫_0^1 T(η)² e(-nη) dη + O(qQ) = n + O(qQ)` for `n ≤ X`, with `qQ = qX/P`. -/
theorem mv_arc_main_611 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ (6 * δ) →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
        ‖arcIntegral (X ^ (6 * δ)) X q n - (n : ℂ)‖ ≤ C * q * (X / X ^ (6 * δ)) := by
  classical
  have coefficient_cut685 (A B n : ℕ) (hn : n ≤ B) :
      (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
          (((n - A - 1 - A : ℕ) : ℕ) : ℂ) := by
    classical
    have hterm (p q : ℕ) :
        (∫ α in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) =
        if p + q = n then 1 else 0 := by
      have heq (α : ℝ) :
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
          LeanLab.ExceptionalSet.Lu2010Orth.ee ((((p : ℤ) + q - n : ℤ) : ℝ) * α) := by
        rw [← LeanLab.Perelli1996.Parseval103.e_add, ← LeanLab.Perelli1996.Parseval103.e_add]
        unfold LeanLab.Perelli1996.Kernel.e LeanLab.ExceptionalSet.Lu2010Orth.ee
        congr 1
        push_cast
        ring
      simp_rw [heq]
      have h := LeanLab.ExceptionalSet.Lu2010Orth.integral_ee ((p : ℤ) + q - n) (-1 / 2)
      norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
      rw [neg_div, h]
      have hz : ((p : ℤ) + q - n = 0) ↔ p + q = n := by omega
      rw [if_congr hz rfl rfl]
    have hexpand (α : ℝ) :
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) =
        ∑ p ∈ Ioc A B, ∑ q ∈ Ioc A B,
          LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hint (p q : ℕ) : IntervalIntegrable (fun α : ℝ =>
        LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) * LeanLab.Perelli1996.Kernel.e ((q : ℝ) * α) * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α))
        MeasureTheory.volume (-1 / 2) (1 / 2) := by
      apply Continuous.intervalIntegrable
      unfold LeanLab.Perelli1996.Kernel.e
      fun_prop
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum (fun p _ =>
      (Continuous.intervalIntegrable (by unfold LeanLab.Perelli1996.Kernel.e; fun_prop)) (-1 / 2) (1 / 2))]
    simp_rw [intervalIntegral.integral_finsetSum (fun q _ => hint _ q), hterm]
    have hinner (p : ℕ) (hp : p ∈ Ioc A B) :
        (∑ q ∈ Ioc A B, if p + q = n then (1 : ℂ) else 0) =
          if p + A < n then 1 else 0 := by
      simp only [mem_Ioc] at hp
      by_cases h : p + A < n
      · rw [if_pos h, Finset.sum_eq_single (n - p)]
        · simp [Nat.add_sub_of_le (show p ≤ n by omega)]
        · intro q hq hne
          rw [if_neg (by omega)]
        · intro hnot
          have hmem : n - p ∈ Ioc A B := by simp only [mem_Ioc]; omega
          exact (hnot hmem).elim
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro q hq
        simp only [mem_Ioc] at hq
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner]
    have hsub : Ioc A (n - A - 1) ⊆ Ioc A B := by
      intro p hp
      simp only [mem_Ioc] at hp ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have heq : (∑ p ∈ Ioc A (n - A - 1), if p + A < n then (1 : ℂ) else 0) =
          ∑ _p ∈ Ioc A (n - A - 1), (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [mem_Ioc] at hp
        rw [if_pos (by omega)]
      rw [heq]
      simp
    · intro p hp hpnot
      simp only [mem_Ioc] at hp hpnot
      rw [if_neg (by omega)]

  have kernel_form685 (A B : ℕ) (α : ℝ) :
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) = LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α := by
    have hset : Ioc A B = Ico (A + 1) (B + 1) := by ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    have hlen : B + 1 - (A + 1) = B - A := by omega
    rw [hlen]
    rfl

  have arc_cut_error685 (A B n : ℕ) (hn : n ≤ B) (δ : ℝ)
      (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
      ‖(∫ α in (-δ)..δ,
        (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤
          2 * A + 1 + 1 / (2 * δ) := by
    let f : ℝ → ℂ := fun α =>
      (∑ p ∈ Ioc A B, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 * LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)
    have hcont : Continuous f := by dsimp [f]; unfold LeanLab.Perelli1996.Kernel.e; fun_prop
    have hnorm (α : ℝ) : ‖f α‖ = ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2 := by
      dsimp [f]
      rw [kernel_form685, norm_mul, norm_pow]
      simp [LeanLab.Perelli1996.Kernel.e, Complex.norm_exp]
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) (-δ)) (hcont.intervalIntegrable (-δ) δ)
    have h23 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-1 / 2) δ) (hcont.intervalIntegrable δ (1 / 2))
    let K : ℕ := n - A - 1 - A
    have hs : ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in (-δ)..δ, f α) +
        (∫ α in δ..(1 / 2 : ℝ), f α) = (K : ℂ) := by
      rw [h12, h23]
      exact coefficient_cut685 A B n hn
    have heq : (∫ α in (-δ)..δ, f α) - (n : ℂ) =
        ((K : ℂ) - n) - ((∫ α in (-1 / 2 : ℝ)..(-δ), f α) + ∫ α in δ..(1 / 2 : ℝ), f α) := by
      linear_combination hs
    have hK : K ≤ n := by dsimp [K]; omega
    have hKn : n - K ≤ 2 * A + 1 := by dsimp [K]; omega
    have hkd : ‖(K : ℂ) - n‖ ≤ (2 * A + 1 : ℝ) := by
      rw [norm_sub_rev, ← Nat.cast_sub hK, Complex.norm_natCast]
      exact_mod_cast hKn
    have hl := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) (by linarith : (-1 / 2 : ℝ) ≤ -δ)
    have hr := intervalIntegral.norm_integral_le_integral_norm
      (f := f) (μ := MeasureTheory.volume) hhalf
    simp_rw [hnorm] at hl hr
    have htail := LeanLab.Perelli1996.Kernel.integral_norm_T_sq_two_tails (A + 1) (B - A) hδ hhalf
    change ‖(∫ α in (-δ)..δ, f α) - (n : ℂ)‖ ≤ _
    rw [heq]
    calc
      _ ≤ ‖(K : ℂ) - n‖ + ‖(∫ α in (-1 / 2 : ℝ)..(-δ), f α) +
          ∫ α in δ..(1 / 2 : ℝ), f α‖ := norm_sub_le _ _
      _ ≤ (2 * A + 1 : ℝ) + (‖∫ α in (-1 / 2 : ℝ)..(-δ), f α‖ +
          ‖∫ α in δ..(1 / 2 : ℝ), f α‖) := by
        have hnormadd := norm_add_le (∫ α in (-1 / 2 : ℝ)..(-δ), f α)
          (∫ α in δ..(1 / 2 : ℝ), f α)
        linarith
      _ ≤ (2 * A + 1 : ℝ) + ((∫ α in (-1 / 2 : ℝ)..(-δ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) +
          ∫ α in δ..(1 / 2 : ℝ), ‖LeanLab.Perelli1996.Kernel.T (A + 1) (B - A) α‖ ^ 2) := by linarith
      _ ≤ _ := by linarith
  refine ⟨4, by norm_num, fun δ hδ hδ' => ⟨16, fun X hX q hq _ n _ hnX => ?_⟩⟩
  have hephase (α : ℝ) (p : ℕ) : eC (α * p) = LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  have hefreq (α : ℝ) : eC (-(α * n)) = LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α) := by
    unfold eC LeanLab.Perelli1996.Kernel.e
    congr 1
    push_cast
    ring
  unfold arcIntegral T
  simp_rw [hephase, hefreq]
  let P : ℝ := X ^ (6 * δ)
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hPp : 0 < P := by linarith
  have hPX : P ^ 2 ≤ X := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  have h4P : 4 * P ≤ X := by by_cases h : P ≤ 4 <;> nlinarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hd : 0 < P / ((q : ℝ) * X) := by positivity
  have hhalf : P / ((q : ℝ) * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hnB : n ≤ ⌊X⌋₊ := Nat.le_floor hnX
  have hb := arc_cut_error685 ⌊P⌋₊ ⌊X⌋₊ n hnB (P / ((q : ℝ) * X)) hd hhalf
  have hPi : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le hPp.le
  have hPQ : P ≤ X / P := (le_div_iff₀ hPp).mpr (by nlinarith [hPX])
  have hQ : 1 ≤ X / P := hP.trans hPQ
  have hqQ : X / P ≤ (q : ℝ) * (X / P) := by nlinarith
  have he : 1 / (2 * (P / ((q : ℝ) * X))) = (q : ℝ) * (X / P) / 2 := by field_simp
  change ‖(∫ α in (-(P / ((q : ℝ) * X)))..(P / ((q : ℝ) * X)),
      (∑ p ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, LeanLab.Perelli1996.Kernel.e ((p : ℝ) * α)) ^ 2 *
        LeanLab.Perelli1996.Kernel.e (-(n : ℝ) * α)) - (n : ℂ)‖ ≤ _
  apply hb.trans
  rw [he]
  nlinarith

/-- LEAF: P0015 display (6.13), page 363, class MEDIUM.
By (5.2), `Q Σ_{q≤P} μ(q)² φ(q)⁻² |c_q(n)| q ≪ Q n φ(n)⁻¹ d(n) log P ≪ X^{1+δ} P⁻¹`, with
`Q = X/P`; the `X^δ` absorbs `d(n) log P` and needs `X` large in terms of `δ`. -/
theorem mv_truncation_613 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (X / X ^ (6 * δ)) * ∑ q ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊, ‖mainWeight q n‖ * q ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  have weighted_identity (a : ℕ → ℝ) (L : ℕ) :
      (∑ q ∈ Icc 1 L, (q : ℝ) * a q) = ∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q := by
    induction L with
    | zero => simp
    | succ L ih =>
      have inner : (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r (L + 1), a q) =
          (∑ r ∈ Icc 1 L, ∑ q ∈ Icc r L, a q) + (L : ℝ) * a (L + 1) := by
        calc
          _ = ∑ r ∈ Icc 1 L, ((∑ q ∈ Icc r L, a q) + a (L + 1)) := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_Icc_succ_top (by have := (Finset.mem_Icc.mp hr).2; omega)]
          _ = _ := by simp [Finset.sum_add_distrib]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), inner, ih]
      simp
      ring
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨2 * K, by positivity, fun δ hδ hδhi => ?_⟩
  have he : (0 : ℝ) < δ / 2 := by positivity
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually (δ / 2) he
  obtain ⟨X₁, hloglim⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop he).bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨X₂, hpowlim⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop he).eventually_ge_atTop (2 : ℝ))
  refine ⟨max 2 (max X₀ (max X₁ X₂)), fun X hX n hn hnX => ?_⟩
  obtain ⟨hX2, hXrest⟩ := max_le_iff.mp hX
  obtain ⟨hX0, hXrest⟩ := max_le_iff.mp hXrest
  obtain ⟨hX1, hXpow⟩ := max_le_iff.mp hXrest
  have hXp : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hXone
  have hXe : 0 ≤ X ^ (δ / 2) := by positivity
  have hl : Real.log X ≤ (1 / 2 : ℝ) * X ^ (δ / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogX, abs_of_nonneg hXe] using hloglim X hX1
  have hp2 : 2 ≤ X ^ (δ / 2) := hpowlim X hXpow
  let P : ℝ := X ^ (6 * δ)
  have hP1 : 1 ≤ P := Real.one_le_rpow hXone (by positivity)
  have hP : 0 < P := by linarith
  have hlogP : Real.log P ≤ Real.log X := by
    dsimp [P]
    rw [Real.log_rpow hXp]
    nlinarith
  have hlogbound : 1 + Real.log P ≤ X ^ (δ / 2) := by linarith
  have hwgt := hweight X hX0 n hn hnX
  have hw0 : 0 ≤ (n : ℝ) * n.divisors.card / n.totient := by positivity
  have hpart (r : ℕ) (hr : r ∈ Icc 1 ⌊P⌋₊) :
      (∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖) ≤
        2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
    have hqp (q : ℕ) (hq : q ∈ Icc r ⌊P⌋₊) : 0 < q ∧ (r : ℝ) / 2 < q := by
      have hrq : (r : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < q := hrp.trans_le hrq
      exact ⟨by exact_mod_cast hq0, by linarith⟩
    calc
      _ ≤ ∑ q ∈ Icc r ⌊P⌋₊, 1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqp q hq).1
      _ ≤ K / ((r : ℝ) / 2) * ((n : ℝ) * n.divisors.card / n.totient) :=
        LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) _ K (by positivity) ht _ hqp
      _ = _ := by ring
  have hh : (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) ≤ 1 + Real.log P := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_floor_le_one_add_log P hP1
  have hsum : (∑ q ∈ Icc 1 ⌊P⌋₊, ‖mainWeight q n‖ * q) ≤ 2 * K * X ^ δ := by
    calc
      _ = ∑ r ∈ Icc 1 ⌊P⌋₊, ∑ q ∈ Icc r ⌊P⌋₊, ‖mainWeight q n‖ := by
        rw [← weighted_identity]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, 2 * K * ((n : ℝ) * n.divisors.card / n.totient) / r :=
        Finset.sum_le_sum hpart
      _ = (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) *
          (∑ r ∈ Icc 1 ⌊P⌋₊, 1 / (r : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ ≤ (2 * K * ((n : ℝ) * n.divisors.card / n.totient)) * (1 + Real.log P) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2 * K * (((n : ℝ) * n.divisors.card / n.totient) * (1 + Real.log P)) := by ring
      _ ≤ 2 * K * (X ^ (δ / 2) * X ^ (δ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hwgt hlogbound (by linarith [Real.log_nonneg hP1]) hXe
      _ = 2 * K * X ^ δ := by rw [← Real.rpow_add hXp]; congr 2; ring
  calc
    _ ≤ (X / P) * (2 * K * X ^ δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * K * (X ^ (1 + δ) / P) := by rw [Real.rpow_add hXp, Real.rpow_one]; ring

/-- LEAF: P0015 display (6.16), page 363, class MEDIUM.
`𝔖(n) = Σ_{q≥1} μ(q)² φ(q)⁻² c_q(-n) = ∏_{p∤n} (1 - (p-1)⁻²) ∏_{p∣n} (1 + (p-1)⁻¹)`, by (5.2);
the series converges absolutely. The `q = 0` term is zero since `μ(0) = 0`. -/
theorem mv_singular_series_616 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖mainWeight q n‖) ∧
      HasSum (fun q : ℕ => mainWeight q n) ((singularSeries n : ℝ) : ℂ) := by
  have hs : singularSeries n = LeanLab.Perelli1996.Sing n := by
    rfl
  simp_rw [mainWeight_eq_coefficient685]
  have hnorm := LeanLab.Perelli1996.Series320.summable_norm_coefficient n (by omega)
  refine ⟨hnorm, ?_⟩
  rw [hs, ← LeanLab.Perelli1996.Series320.tsum_coefficient n (by omega)]
  exact hnorm.of_norm.hasSum

/-- LEAF: P0015 display (6.14), page 363, class MEDIUM.
Extending the main term to all `q ≥ 1` costs
`n Σ_{q>P} φ(q)⁻¹ φ(q/(q,n))⁻¹ ≪ n P⁻¹ d(n) n φ(n)⁻¹ ≪ X^{1+δ} P⁻¹` for `n ≤ X`. -/
theorem mv_tail_614 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      (n : ℝ) * ∑' q : ℕ, (if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) := by
  obtain ⟨K, hK, ht⟩ := LeanLab.Perelli1996.InverseTotient320.inverse_totient_sq_tail
  refine ⟨K, hK, fun δ hδ _ => ?_⟩
  obtain ⟨X₀, hweight⟩ := LeanLab.ExceptionalSet.Task685.divisor_weight_eventually δ hδ
  refine ⟨max X₀ 1, fun X hX n hn hnX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := by linarith
  have hP : 0 < X ^ (6 * δ) := Real.rpow_pos_of_pos hXp _
  have hwgt := hweight X ((le_max_left _ _).trans hX) n hn hnX
  have htail : (∑' q : ℕ, if X ^ (6 * δ) < (q : ℝ) then ‖mainWeight q n‖ else 0) ≤
      K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient) := by
    apply Real.tsum_le_of_sum_le (fun q => by split_ifs <;> positivity)
    intro s
    rw [← Finset.sum_filter]
    have hqpos (q : ℕ) (hq : q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ))) : 0 < q := by
      have hqR : (0 : ℝ) < q := hP.trans (Finset.mem_filter.mp hq).2
      exact_mod_cast hqR
    calc
      _ ≤ ∑ q ∈ s.filter (fun q : ℕ => X ^ (6 * δ) < (q : ℝ)),
          1 / ((q.totient : ℝ) * (q / Nat.gcd q n).totient) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [mainWeight_eq_coefficient685]
        exact LeanLab.Perelli1996.Ramanujan400.norm_weighted_ramanujanSum_le q n (hqpos q hq)
      _ ≤ _ := LeanLab.Perelli1996.Tail320.finite_totient_tail n (by omega) (X ^ (6 * δ)) K hP ht _
        (fun q hq => ⟨hqpos q hq, (Finset.mem_filter.mp hq).2⟩)
  calc
    _ ≤ (n : ℝ) * (K / X ^ (6 * δ) * ((n : ℝ) * n.divisors.card / n.totient)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
    _ ≤ X * (K / X ^ (6 * δ) * X ^ δ) :=
      mul_le_mul hnX (mul_le_mul_of_nonneg_left hwgt (by positivity))
        (by positivity) (by positivity)
    _ = K * (X ^ (1 + δ) / X ^ (6 * δ)) := by
      rw [Real.rpow_add hXp, Real.rpow_one]
      ring

/-- LEAF: P0015 page 366, the first display of section 7, from Lemma 4.2 (Gallagher's Lemma 1),
class MEDIUM. With `κ = 1/(rQ)`,
`W(χ) ≪ X^{1/2} max_{x≤2X} max_{0<h≤X} (h + X P⁻¹)⁻¹ |Σ^#_{x-h<p≤x} χ(p) log p|`.
Stated with any bound `M` for the double maximum; the constant is absolute. -/
theorem mv_gallagher_lemma42_step : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ M : ℝ,
        (∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M * (h + X / X ^ (6 * δ))) →
        Wnorm (X ^ (6 * δ)) X χ ≤ C * Real.sqrt X * M := by
  classical
  have sum_form685 {r : ℕ} (P X η : ℝ) (χ : DirichletCharacter ℂ r) :
    Wchi P X χ η = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) * eC (η * n) := by
    classical
    by_cases hχ : χ = 1
    all_goals simp [Wchi, Schi, T, hχ, Finset.sum_sub_distrib, Finset.sum_filter,
      sub_mul, ite_mul]

  have window_form685 {r : ℕ} (P X : ℝ) (χ : DirichletCharacter ℂ r) (m L : ℕ) :
    LeanLab.PNTPort.Gallagher.win (fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0) (⌊X⌋₊ + 1) L m =
      sharpSum P X χ (m : ℝ) L := by
    classical
    unfold LeanLab.PNTPort.Gallagher.win sharpSum
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range (⌊X⌋₊ + 1) := by
      intro n hn
      simp only [mem_Ioc] at hn
      simp only [mem_range]
      omega
    calc
      _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊,
          if n ≤ m ∧ m < n + L then
            (if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
              ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
                if χ = 1 then 1 else 0) else 0) else 0 := by
        exact (Finset.sum_subset hsub (by intro n hn hn'; simp [hn'])).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [hn, ite_true]
        congr 1
        apply propext
        constructor
        · intro h
          constructor
          · exact_mod_cast (show (m : ℤ) - L < n by omega)
          · exact_mod_cast h.1
        · intro h
          have h₁ : (n : ℝ) + L > m := by linarith [h.1]
          constructor
          · exact_mod_cast h.2
          · exact_mod_cast h₁

  have wnorm_generic685 {r : ℕ} (P X M : ℝ) (χ : DirichletCharacter ℂ r)
      (hX : 16 ≤ X) (hP : 1 ≤ P) (hPX : P ^ 2 ≤ X) (hr : 1 ≤ r)
      (hsharp : ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
        ‖sharpSum P X χ x h‖ ≤ M * (h + X / P)) :
      Wnorm P X χ ≤ 10 * Real.pi * Real.sqrt X * M := by
    classical
    have hXp : 0 < X := by linarith
    have hPp : 0 < P := by linarith
    have h4P : 4 * P ≤ X := by
      by_cases h : P ≤ 4
      · nlinarith
      · nlinarith
    let L : ℕ := ⌊X / (2 * P)⌋₊
    have hratio : 2 ≤ X / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hLp : 0 < L := Nat.floor_pos.mpr (by linarith)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLp
    have hLle : (L : ℝ) ≤ X / (2 * P) := Nat.floor_le (by positivity)
    have hLlt : X / (2 * P) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLlow : X / P ≤ 4 * L := by
      have : X / P = 2 * (X / (2 * P)) := by field_simp
      rw [this]
      linarith
    have hLX : (L : ℝ) ≤ X := by
      apply hLle.trans
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hM : 0 ≤ M := by
      have h := hsharp 0 1 (by norm_num) (by linarith) (by norm_num) (by linarith)
      have hd : 0 < 1 + X / P := by positivity
      nlinarith [norm_nonneg (sharpSum P X χ 0 1)]
    let a : ℕ → ℂ := fun n => if n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ then
      ((if Nat.Prime n then (Real.log n : ℂ) * χ (n : ZMod r) else 0) -
        if χ = 1 then 1 else 0) else 0
    let N : ℕ := ⌊X⌋₊ + 1
    have hsum (η : ℝ) : Wchi P X χ η =
        ∑ n ∈ range N, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
      rw [sum_form685]
      have he (n : ℕ) : eC (η * n) = LeanLab.PNTPort.LargeSieve.e (n * η) := by
        unfold eC LeanLab.PNTPort.LargeSieve.e
        congr 1
        push_cast
        ring
      simp_rw [he]
      have hsub : Ioc ⌊P⌋₊ ⌊X⌋₊ ⊆ range N := by
        intro n hn
        simp only [mem_Ioc] at hn
        simp only [mem_range, N]
        omega
      calc
        _ = ∑ n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊, a n * LeanLab.PNTPort.LargeSieve.e (n * η) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [a, if_pos hn]
        _ = _ := Finset.sum_subset hsub (by intro n hn hn'; simp only [a, if_neg hn', zero_mul])
    have hcount : ((N + L : ℕ) : ℝ) ≤ 3 * X := by
      have hf := Nat.floor_le hXp.le
      dsimp [N]
      push_cast
      linarith
    have hwin (m : ℕ) (hm : m ∈ range (N + L)) : ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ≤ 5 * L * M := by
      have hmN : m ≤ ⌊X⌋₊ + L := by simp only [mem_range, N] at hm; omega
      have hmx : (m : ℝ) ≤ 2 * X := by
        have hmR : (m : ℝ) ≤ (⌊X⌋₊ : ℝ) + L := by exact_mod_cast hmN
        have hf := Nat.floor_le hXp.le
        linarith
      have hw : LeanLab.PNTPort.Gallagher.win a N L m = sharpSum P X χ m L := window_form685 P X χ m L
      rw [hw]
      calc
        _ ≤ M * ((L : ℝ) + X / P) := hsharp m L (Nat.cast_nonneg _) hmx (by exact_mod_cast hLp) hLX
        _ ≤ 5 * L * M := by nlinarith
    have hsumBound : ∑ m ∈ range (N + L), ‖LeanLab.PNTPort.Gallagher.win a N L m‖ ^ 2 ≤
        (N + L : ℕ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ range (N + L), (5 * (L : ℝ) * M) ^ 2 :=
          Finset.sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hwin m hm) 2)
        _ = _ := by simp
    have hb : P / X ≤ 1 / (2 * L) := by
      rw [div_le_div_iff₀ hXp (by positivity)]
      have hh := (le_div_iff₀ (show 0 < 2 * P by positivity)).mp hLle
      nlinarith
    have ha : 0 ≤ P / ((r : ℝ) * X) := by positivity
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hab : P / ((r : ℝ) * X) ≤ 1 / (2 * L) := by
      apply le_trans _ hb
      apply div_le_div_of_nonneg_left hPp.le hXp
      nlinarith
    have hc : Continuous (fun η : ℝ => ‖Wchi P X χ η‖ ^ 2) := by
      simp_rw [hsum]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hg := LeanLab.PNTPort.Gallagher.gallagher a N L hLp
    simp_rw [← hsum] at hg
    have hi : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (Real.pi / (2 * L)) ^ 2 * ((N + L : ℕ) : ℝ) * (5 * (L : ℝ) * M) ^ 2 := by
      calc
        _ ≤ ∫ η in (-(1 / (2 * L) : ℝ))..(1 / (2 * L)), ‖Wchi P X χ η‖ ^ 2 :=
          intervalIntegral.integral_mono_interval (neg_le_neg hab) (by linarith) hab
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hc.intervalIntegrable _ _)
        _ ≤ _ := hg.trans (by nlinarith [mul_le_mul_of_nonneg_left hsumBound (sq_nonneg (Real.pi / (2 * L)))])
    have hbound : (∫ η in (-(P / ((r : ℝ) * X)))..(P / ((r : ℝ) * X)), ‖Wchi P X χ η‖ ^ 2) ≤
        (10 * Real.pi * Real.sqrt X * M) ^ 2 := by
      calc
        _ ≤ _ := hi
        _ = (25 / 4 : ℝ) * Real.pi ^ 2 * ((N + L : ℕ) : ℝ) * M ^ 2 := by
          field_simp
          ring
        _ ≤ (25 / 4 : ℝ) * Real.pi ^ 2 * (3 * X) * M ^ 2 := by gcongr
        _ ≤ _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hXp.le]
          have hz : 0 ≤ Real.pi ^ 2 * X * M ^ 2 := by positivity
          nlinarith
    unfold Wnorm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hbound⟩
  refine ⟨10 * Real.pi, by positivity, fun δ hδ hδ' => ⟨16, fun X hX r hr _ χ _ M hM => ?_⟩⟩
  have hX1 : 1 ≤ X := by linarith
  have hXp : 0 < X := by linarith
  have hP : 1 ≤ X ^ (6 * δ) := Real.one_le_rpow hX1 (by positivity)
  have hPX : (X ^ (6 * δ)) ^ 2 ≤ X := by
    rw [← Real.rpow_mul_natCast hXp.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = X := Real.rpow_one X
  exact wnorm_generic685 _ _ _ χ hX hP hPX hr hM

/-! Private transplants of the proved absent-character estimates used below. -/
section Gallagher43Helpers

open LeanLab.PNTPort.DirichletZF
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732
  (leaf_absent_log_weight leaf_absent_window_partition)

private theorem leaf_absent_zero_strip (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ {P T : ℝ}, 2 ≤ P → P ≤ T → NoExceptionalReal a P →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ P → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re < 1 - b / Real.log T := by
  obtain ⟨z, hz, hzeta⟩ := page_zeta_box
  obtain ⟨K, hK, hlog⟩ := page_log_Bt_le
  obtain ⟨c, c', hc, hc', hzf⟩ := zero_free_region_real
  let b := min a (min z (c / (2 * K)))
  have hb : 0 < b := lt_min ha (lt_min hz (by positivity))
  refine ⟨b, hb, ?_⟩
  intro P T hP hPT hnone q hq hqP χ hχ ρ hρ hheight
  have hT : 2 ≤ T := hP.trans hPT
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  by_contra! hnear
  by_cases hχone : χ = 1
  · have hq1 : q = 1 := by
      have hp := hχ
      rw [DirichletCharacter.isPrimitive_def, hχone, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    subst q
    have hbz : b ≤ z := (min_le_right _ _).trans (min_le_left _ _)
    have hwidth := div_le_div_of_nonneg_right hbz hlogT.le
    rw [DirichletCharacter.LFunction_modOne_eq] at hρ
    exact hzeta hT ρ (by linarith) hheight hρ
  · rcases (hzf q χ hχone).1 ρ hρ with hregion | ⟨_, _, _, him⟩
    · have hBt : 0 < Real.log (Bt q ρ.im) := by
        linarith [one_le_log_Bt (N := q) ρ.im]
      have hcomp := hlog hT (hqP.trans hPT) hheight
      have hccomp := div_le_div_of_nonneg_left hc.le hBt hcomp
      have h2 : c / (K * Real.log T) = 2 * (c / (2 * K) / Real.log T) := by
        field_simp
      rw [h2] at hccomp
      have hbc : b ≤ c / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
      have hwidth := div_le_div_of_nonneg_right hbc hlogT.le
      have hpos : 0 < c / (2 * K) / Real.log T := by positivity
      linarith
    · have hwidth : b / Real.log T ≤ a / Real.log P := by
        refine (div_le_div_of_nonneg_right (min_le_left _ _) hlogT.le).trans ?_
        exact div_le_div_of_nonneg_left ha.le hlogP (Real.log_le_log (by linarith) hPT)
      have hr : ρ.re < 1 := by
        by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχone) hge hρ
      have hreal : (ρ.re : ℂ) = ρ := by
        apply Complex.ext <;> simp [him]
      exact hnone q hq χ (Nat.one_le_iff_ne_zero.mpr hq.ne) hqP hχ ρ.re
        (by linarith) hr (hreal ▸ hρ)

private theorem leaf_absent_zero_mass (a : ℝ) (ha : 0 < a) :
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → NoExceptionalReal a P →
        let Q := (N : ℝ) ^ θ
        ∑ k ∈ range ⌊P⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-c / θ) := by
  classical
  obtain ⟨b, hb, hstrip⟩ := leaf_absent_zero_strip a ha
  obtain ⟨c, C, θ₁, hc, hC, hθ₁, hmass⟩ := zero_sum_density_layer b hb
  refine ⟨c, C + 2, min θ₁ (1 / 11), hc, by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hmass θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ hnone Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hY
  have hlog : c / θ ^ 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hN0).2
    have hn : ⌈Real.exp (c / θ ^ 2)⌉₊ ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hQi : Q⁻¹ ≤ Real.exp (-c / θ) := by
    dsimp [Q]
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hlog hθ.le
    have e : c / θ ^ 2 * θ = c / θ := by field_simp
    rw [e] at h
    rw [neg_div]
    linarith
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k χ =>
    if k < ⌊P⌋₊ ∧ χ.IsPrimitive then (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) else ∅
  have hS : ∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / Real.log (Q ^ 5)) := by
    intro k χ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ
      obtain ⟨⟨hzero, _, hne⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hT : P ≤ Q ^ 5 := hPQ.trans (le_self_pow₀ hQ1 (by norm_num))
      refine ⟨hzero, hρpos, ?_, hheight, hstrip hP hT hnone (k + 1) hq χ hcnd.2 ρ hzero⟩
      by_contra! hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne) hge hzero
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (χ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k χ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1) ≤ C * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sum_nonneg (fun χ _ => hnonneg k χ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
      asmZ k χ 0 0 N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk χ hχ
    have hS' : S k χ = (zerosTo χ (Q ^ 10)).filter (fun ρ => 0 < ρ.re) := by
      simp [S, mem_range.mp hk, hχ]
    rw [hS']
    have h := asm_zsum_split hχ (Q ^ 10) Y hY0 (fun ρ => (mult χ ρ : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => le_rfl)
    simp only [asmZ, Nat.add_one_ne_zero, false_and, ite_false, sub_zero]
    change (∑ ρ ∈ zerosTo χ (Q ^ 10), (mult χ ρ : ℝ) * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Real.exp (-c / θ) := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
      _ ≤ 2 * Real.exp (-c / θ) := by linarith
  refine (sum_le_sum fun k hk => sum_le_sum fun χ hχ => hstep k hk χ (mem_filter.mp hχ).2).trans ?_
  simp only [sum_add_distrib]
  linarith

private theorem leaf_absent_prime_window : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 2 ≤ X ^ θ →
      let N := ⌈X⌉₊
      let P := X ^ θ
      let Q := (N : ℝ) ^ θ
      ∀ k < ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
        ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
          ‖sharpSum P X χ x h‖ ≤ C * (asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) * (h + X / P) := by
  classical
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := window_corr_bound
  refine ⟨16 * C, min θ₁ (1 / 2), by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθhalf : θ ≤ 1 / 2 := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hwindow θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max 16 N₀, ?_⟩
  intro X hX hP N P Q k hk χ hχ x h hx _ hh _
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXP : 0 < P := by linarith
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil _
  have hN : N₀ ≤ N := by exact_mod_cast (le_max_right (16 : ℝ) (N₀ : ℝ)).trans (hX.trans hXN)
  have hN0' : (0 : ℝ) < N := hX0.trans_le hXN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ : 0 < Q := hXP.trans_le hPQ
  have hkQ : k < ⌊Q⌋₊ := hk.trans_le (Nat.floor_le_floor hPQ)
  have hQsqrt : Q ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hθhalf
  have hN16 : (16 : ℝ) ≤ N := hX16.trans hXN
  have hsqrt : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN16
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hsq := Real.mul_self_sqrt hN0'.le
  let H : ℕ := ⌊(N : ℝ) / (2 * Q)⌋₊
  have hNH : (2 : ℝ) ≤ (N : ℝ) / (2 * Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg N)]
  have hH2 : 2 ≤ H := Nat.le_floor hNH
  have hH0 : 0 < H := by omega
  have hHr : (N : ℝ) / Q ≤ 4 * (H : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((N : ℝ) / (2 * Q))
    have htwo : (N : ℝ) / Q = 2 * ((N : ℝ) / (2 * Q)) := by ring
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    change (N : ℝ) / (2 * Q) < (H : ℝ) + 1 at hfloor
    linarith
  have hHle : (H : ℝ) ≤ X / P := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (N : ℝ) / (2 * Q) ≤ (2 * X) / (2 * Q) :=
          div_le_div_of_nonneg_right hN2X (by positivity)
      _ = X / Q := by ring
      _ ≤ X / P := div_le_div_of_nonneg_left hX0.le hXP hPQ
  have hXP1 : 1 ≤ X / P := by
    have : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    linarith
  let W := asmZ k χ 0 0 N Q + Q⁻¹ ^ 3
  have hW : 0 ≤ W := by
    have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by positivity
    have := asmZ_nonneg k χ 0 0 (by intro h; omega) hY
    exact add_nonneg this (by positivity)
  let f : ℕ → ℂ := fun n => corrCoef χ 0 0 n * (Real.log n : ℂ)
  have hshort : ∀ l u : ℕ, l ≤ u → u ≤ N → u - l ≤ H →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * H := by
    intro l u hlu hu hlen
    let M := C * ((N : ℝ) / Q) / Real.log N * W
    have hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, corrCoef χ 0 0 n‖ ≤ M := by
      intro v hv
      obtain ⟨hlv, hvu⟩ := mem_Icc.mp hv
      have hvN : v ≤ 2 * N + 2 := by omega
      have hlen' : v - l ≤ H := by omega
      have hvLen : (v : ℝ) - l ≤ (N : ℝ) / (2 * Q) := by
        have hvNat : ((v - l : ℕ) : ℝ) ≤ H := by exact_mod_cast hlen'
        rw [Nat.cast_sub hlv] at hvNat
        exact hvNat.trans (Nat.floor_le (by positivity))
      simpa only [M, W, asmZ] using
        hN₀ N hN k hkQ χ hχ 0 0 (fun h => by omega) v l hlv hvN hvLen
    have hM0 : 0 ≤ M := by
      dsimp [M]
      positivity
    have hlog : Real.log u ≤ Real.log N := by
      cases u with
      | zero => simpa using hlogN.le
      | succ u => exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ 2 * M * Real.log u := leaf_absent_log_weight _ hlu hM
      _ ≤ 2 * M * Real.log N := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * C * W) * ((N : ℝ) / Q) := by dsimp [M]; field_simp
      _ ≤ (2 * C * W) * (4 * (H : ℝ)) := mul_le_mul_of_nonneg_left hHr (by positivity)
      _ = (8 * C * W) * H := by ring
  let l := max ⌊P⌋₊ ⌊x - h⌋₊
  let u := min ⌊X⌋₊ ⌊x⌋₊
  have hcut : (Ioc ⌊P⌋₊ ⌊X⌋₊).filter (fun n : ℕ => x - h < (n : ℝ) ∧ (n : ℝ) ≤ x) =
      Ioc l u := by
    ext n
    simp only [mem_filter, mem_Ioc, l, u, max_lt_iff, le_min_iff]
    rw [Nat.le_floor_iff hx]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨h₁, (Nat.floor_lt' (by omega)).2 h₃⟩, h₂, h₄⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      exact ⟨⟨h₁, h₂⟩, (Nat.floor_lt' (by omega)).1 h₃, h₄⟩
  have hχ1 : χ = 1 ↔ k + 1 = 1 := by
    have hcond : χ.conductor = k + 1 := hχ
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
  have hsum : sharpSum P X χ x h = ∑ n ∈ Ioc l u, f n := by
    unfold sharpSum
    rw [hcut]
    apply sum_congr rfl
    intro n hn
    have hnP : ⌊P⌋₊ < n := (le_max_left _ _).trans_lt (mem_Ioc.mp hn).1
    have hP1 : (1 : ℝ) ≤ P := by linarith
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hP1)
    have hn1 : 1 < n := hfloor1.trans_lt hnP
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
    have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
    simp only [f, corrCoef, hχ1, Nat.add_one_ne_zero, false_and, ite_false, add_zero, hn1,
      ite_true, sub_mul, ite_mul, zero_mul, hmul]
    split_ifs <;> ring
  rw [hsum]
  by_cases hlu : l ≤ u
  · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
    have hux : (u : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx)
    have hxl : x - h < (l : ℝ) + 1 := by
      have hfloor : (⌊x - h⌋₊ : ℝ) ≤ l := Nat.cast_le.mpr (le_max_right _ _)
      linarith [Nat.lt_floor_add_one (x - h)]
    have hlen : (u : ℝ) - l + H ≤ 2 * (h + X / P) := by linarith
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * ((u : ℝ) - l + H) :=
          leaf_absent_window_partition f hH0 (by positivity) hshort hlu hu
      _ ≤ (8 * C * W) * (2 * (h + X / P)) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (16 * C) * W * (h + X / P) := by ring
  · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
    change 0 ≤ (16 * C) * W * (h + X / P)
    positivity

end Gallagher43Helpers

/-- LEAF: P0015 Lemma 4.3, pages 357 and 358, Gallagher 1970 Theorem 7 made effective, applied
with `N = 2X`, class HARD, a citation wall. For each zero free constant `a > 0` there are
`c₃ > 0`, `B > 0` and a range `P ≤ N^{c₄}`, here `δ < δ₁`, such that when no primitive character
of modulus at most `P` has a real zero in `[1 - a/log P, 1)`,
`Σ_{q≤P} Σ*_χ max_{x≤N} max_{h≤N} (h + N/P)⁻¹ |Σ^#| ≪ exp(-c₃ log N / log P)`.
Stated with bounds `M r χ` for the maxima. The constants depend on `a`, because MV's absolute
constants come from the zero free constant `c₁` of Lemma 4.1, which here is `min a c` with `c` the
classical constant for complex zeros, Davenport chapter 14. -/
theorem mv_gallagher_lemma43 : ∀ a : ℝ, 0 < a → ∃ c₃ B δ₁ : ℝ, 0 < c₃ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∃ M : (r : ℕ) → DirichletCharacter ℂ r → ℝ,
        (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ X ^ (6 * δ) → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ∀ x h : ℝ, 0 ≤ x → x ≤ 2 * X → 0 < h → h ≤ X →
            ‖sharpSum (X ^ (6 * δ)) X χ x h‖ ≤ M r χ * (h + X / X ^ (6 * δ))) ∧
        ∑ r ∈ Icc 1 ⌊X ^ (6 * δ)⌋₊,
            ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 ≤
          B * Real.exp (-(c₃ * Real.log X / Real.log (X ^ (6 * δ)))) := by
  classical
  intro a ha
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := leaf_absent_prime_window
  obtain ⟨c, D, θ₂, hc, hD, hθ₂, hmass⟩ := leaf_absent_zero_mass a ha
  refine ⟨c, (C + 1) * D, min θ₁ θ₂ / 6, hc, by positivity, by positivity, ?_⟩
  intro δ hδ hδ₀
  let θ := 6 * δ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < min θ₁ θ₂ := by dsimp [θ]; linarith
  obtain ⟨X₁, hX₁⟩ := hwindow θ hθ (hθ'.trans_le (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := hmass θ hθ (hθ'.trans_le (min_le_right _ _))
  refine ⟨max (max X₁ (N₂ : ℝ)) (max 2 (Real.exp (Real.log 2 / θ))), ?_⟩
  intro X hX hnone
  have hX₂ : (2 : ℝ) ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  let P := X ^ θ
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ θ
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ θ by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / θ) ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ hnone
  let M : (r : ℕ) → DirichletCharacter ℂ r → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun χ => C * (LeanLab.Linnik.ExplicitFormula.asmZ k χ 0 0 N Q + Q⁻¹ ^ 3)
  refine ⟨M, ?_, ?_⟩
  · intro r hr hrP χ hχ x h hx hxX hh hhX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le (Nat.le_floor hrP)
    exact hw k hkP χ hχ x h hx hxX hh hhX
  · have hratio : c * Real.log X / Real.log P = c / θ := by
      have hlogX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
      change c * Real.log X / Real.log (X ^ θ) = c / θ
      rw [Real.log_rpow hX0]
      field_simp
    change (∑ r ∈ Icc 1 ⌊P⌋₊,
        ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1) ≤
      (C + 1) * D * Real.exp (-(c * Real.log X / Real.log P))
    rw [hratio, ← neg_div]
    let f : ℕ → ℝ := fun r => ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1
    have hreindex : (∑ r ∈ Icc 1 ⌊P⌋₊, f r) = ∑ k ∈ range ⌊P⌋₊, f (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ r ∈ Icc 1 ⌊P⌋₊, f r) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, f (k + 1) = C * ∑ k ∈ range ⌊P⌋₊,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
          (LeanLab.Linnik.ExplicitFormula.asmZ k χ 0 0 N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [f, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun χ : DirichletCharacter ℂ (k + 1) => C * (LeanLab.Linnik.ExplicitFormula.asmZ k χ 0 0 N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    calc _ ≤ C * (D * Real.exp (-c / θ)) := mul_le_mul_of_nonneg_left hm hC
      _ ≤ (C + 1) * D * Real.exp (-c / θ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Assembly from the leaves -/

lemma mainWeight_zero (n : ℕ) : mainWeight 0 n = 0 := by
  simp [mainWeight]

/-- The tail of an absolutely summable series beyond a finite set. PROVED. -/
lemma norm_sum_sub_tsum_le {f : ℕ → ℂ} {S : ℂ} (hs : Summable (fun q => ‖f q‖))
    (hS : HasSum f S) (s : Finset ℕ) :
    ‖(∑ q ∈ s, f q) - S‖ ≤ ∑' q : ℕ, (if q ∈ s then 0 else ‖f q‖) := by
  have hf : Summable f := hs.of_norm
  have h1 : (∑ q ∈ s, f q) - S = -∑' q : ℕ, (if q ∈ s then 0 else f q) := by
    have hsplit : ∑' q : ℕ, f q = ∑ q ∈ s, f q + ∑' q : ℕ, (if q ∈ s then 0 else f q) := by
      rw [← hf.sum_add_tsum_compl (s := s), tsum_subtype (↑s : Set ℕ)ᶜ f]
      congr 1
      refine tsum_congr (fun q => ?_)
      by_cases hq : q ∈ s <;> simp [hq, Set.indicator]
    rw [hS.tsum_eq] at hsplit
    rw [hsplit]; ring
  rw [h1, norm_neg]
  have hsum : Summable (fun q : ℕ => (if q ∈ s then 0 else ‖f q‖)) :=
    hs.of_nonneg_of_le (fun q => by split_ifs <;> simp) (fun q => by split_ifs <;> simp)
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr (fun q => ?_)))
  · refine hsum.congr (fun q => ?_)
    by_cases hq : q ∈ s <;> simp [hq]
  · by_cases hq : q ∈ s <;> simp [hq]

/-- P0015 display (6.17): `R₁(n) = 𝔖(n) n + O(X^{1+δ} P⁻¹) + O(n φ(n)⁻¹ (W X^{1/2} + W²))` for
`1 ≤ n ≤ X`. PROVED from the five leaves of section 6. -/
theorem mv_617 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X →
      ‖R1 (X ^ (6 * δ)) X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ≤
        C * (X ^ (1 + δ) / X ^ (6 * δ)) + C * ((n : ℝ) / (n.totient : ℝ)) *
          (mvW (X ^ (6 * δ)) X * Real.sqrt X + mvW (X ^ (6 * δ)) X ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := mv_remainder_66_68
  obtain ⟨C2, hC2, h2⟩ := mv_arc_main_611
  obtain ⟨C3, hC3, h3⟩ := mv_truncation_613
  obtain ⟨C4, hC4, h4⟩ := mv_tail_614
  refine ⟨C1 + C2 * C3 + C4, by positivity, ?_⟩
  intro δ hδ hδ1
  obtain ⟨X1, hX1⟩ := h1 δ hδ hδ1
  obtain ⟨X2, hX2⟩ := h2 δ hδ hδ1
  obtain ⟨X3, hX3⟩ := h3 δ hδ hδ1
  obtain ⟨X4, hX4⟩ := h4 δ hδ hδ1
  refine ⟨max (max X1 X2) (max X3 (max X4 1)), ?_⟩
  intro X hX n hn hnX
  have hXa : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXc : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXd : X4 ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hX
  have hX1' : (1 : ℝ) ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hX
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  set s := Icc 1 ⌊P⌋₊ with hs
  set W := mvW P X
  set ρ := (n : ℝ) / (n.totient : ℝ)
  have hφ : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hρ1 : 1 ≤ ρ := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le n
  have hW0 : 0 ≤ W := by
    refine sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  set E := X ^ (1 + δ) / P
  have hE0 : 0 ≤ E := div_nonneg (Real.rpow_nonneg (by linarith) _) hP0
  -- the three pieces
  have hA := hX1 X hXa n hn hnX
  have hB : ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ ≤ C2 * C3 * E := by
    calc ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖
        ≤ ∑ q ∈ s, ‖mainWeight q n‖ * (C2 * q * (X / P)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
          rw [norm_mul]
          have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
          have hqP : (q : ℝ) ≤ P := by
            have := (mem_Icc.mp hq).2
            exact le_trans (by exact_mod_cast this) (Nat.floor_le hP0)
          exact mul_le_mul_of_nonneg_left (hX2 X hXb q hq1 hqP n hn hnX) (norm_nonneg _)
      _ = C2 * ((X / P) * ∑ q ∈ s, ‖mainWeight q n‖ * q) := by
          rw [mul_sum, mul_sum]; refine sum_congr rfl (fun q _ => by ring)
      _ ≤ C2 * (C3 * E) := mul_le_mul_of_nonneg_left (hX3 X hXc n hn hnX) hC2.le
      _ = C2 * C3 * E := by ring
  have hC : ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ ≤ C4 * E := by
    obtain ⟨hsum, hhas⟩ := mv_singular_series_616 n hn
    have ht := norm_sum_sub_tsum_le hsum hhas s
    have hcongr : ∑' q : ℕ, (if q ∈ s then 0 else ‖mainWeight q n‖) =
        ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) := by
      refine tsum_congr (fun q => ?_)
      by_cases hq0 : q = 0
      · subst hq0; simp [mainWeight_zero]
      · have hiff : q ∈ s ↔ ¬ P < (q : ℝ) := by
          rw [hs, mem_Icc, not_lt]
          constructor
          · rintro ⟨_, h⟩; exact le_trans (by exact_mod_cast h) (Nat.floor_le hP0)
          · intro h; exact ⟨by omega, Nat.le_floor h⟩
        by_cases hq : q ∈ s
        · simp [hq, hiff.mp hq]
        · have : P < (q : ℝ) := by by_contra h; exact hq (hiff.mpr h)
          simp [hq, this]
    rw [hcongr] at ht
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖(∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)‖
        ≤ (n : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) then ‖mainWeight q n‖ else 0) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ C4 * E := hX4 X hXd n hn hnX
  -- assemble
  have hsplit : R1 P X (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ) =
      (R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n) +
        ∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ)) +
        (n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ)) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    push_cast
    have : ∑ q ∈ s, mainWeight q n * (n : ℂ) = ∑ q ∈ s, (n : ℂ) * mainWeight q n :=
      sum_congr rfl (fun q _ => mul_comm _ _)
    rw [this]; ring
  rw [hsplit]
  have hrem : 0 ≤ ρ * (W * Real.sqrt X + W ^ 2) := by positivity
  calc _ ≤ ‖R1 P X (n : ℤ) - ∑ q ∈ s, mainWeight q n * arcIntegral P X q n‖ +
          ‖∑ q ∈ s, mainWeight q n * (arcIntegral P X q n - (n : ℂ))‖ +
          ‖(n : ℂ) * ((∑ q ∈ s, mainWeight q n) - ((singularSeries n : ℝ) : ℂ))‖ :=
        norm_add₃_le
    _ ≤ C1 * ρ * (W * Real.sqrt X + W ^ 2) + C2 * C3 * E + C4 * E := by
        gcongr
    _ ≤ (C1 + C2 * C3 + C4) * E + (C1 + C2 * C3 + C4) * ρ * (W * Real.sqrt X + W ^ 2) := by
        have h23 : 0 ≤ C2 * C3 := by positivity
        nlinarith [mul_nonneg h23 hrem, mul_nonneg hC4.le hrem, mul_nonneg hC1.le hE0]

/-- P0015 display (7.1): `W ≪ X^{1/2} exp(-c₆ log X / log P)` when there is no exceptional term,
here for the zero free constant `a`. PROVED from the two leaves of section 7. -/
theorem mv_71 : ∀ a : ℝ, 0 < a → ∃ c₆ B δ₁ : ℝ, 0 < c₆ ∧ 0 < B ∧ 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      mvW (X ^ (6 * δ)) X ≤
        B * Real.sqrt X * Real.exp (-(c₆ * Real.log X / Real.log (X ^ (6 * δ)))) := by
  intro a ha
  obtain ⟨C, hC, hG⟩ := mv_gallagher_lemma42_step
  obtain ⟨c₃, B, δ₁, hc₃, hB, hδ₁, hL⟩ := mv_gallagher_lemma43 a ha
  refine ⟨c₃, C * B, min δ₁ (1 / 100), hc₃, by positivity, lt_min hδ₁ (by norm_num), ?_⟩
  intro δ hδ hδm
  obtain ⟨X1, hX1⟩ := hG δ hδ (lt_of_lt_of_le hδm (min_le_right _ _))
  obtain ⟨X2, hX2⟩ := hL δ hδ (lt_of_lt_of_le hδm (min_le_left _ _))
  refine ⟨max X1 (max X2 0), ?_⟩
  intro X hX hno
  have hXa : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hXb : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX0 : 0 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  obtain ⟨M, hM, hsum⟩ := hX2 X hXb hno
  set P := X ^ (6 * δ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg hX0 _
  have hstep : ∀ r ∈ Icc 1 ⌊P⌋₊,
      ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, Wnorm P X χ.1 ≤
        C * Real.sqrt X * ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrP : (r : ℝ) ≤ P := le_trans (by exact_mod_cast (mem_Icc.mp hr).2) (Nat.floor_le hP0)
    have : NeZero r := ⟨by omega⟩
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) (fun χ => ?_)
    exact hX1 X hXa r hr1 hrP χ.1 χ.2 (M r χ.1) (hM r hr1 hrP χ.1 χ.2)
  calc mvW P X ≤ ∑ r ∈ Icc 1 ⌊P⌋₊, C * Real.sqrt X *
          ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := sum_le_sum hstep
    _ = C * Real.sqrt X * ∑ r ∈ Icc 1 ⌊P⌋₊,
          ∑ᶠ χ : {χ : DirichletCharacter ℂ r // χ.IsPrimitive}, M r χ.1 := by rw [mul_sum]
    _ ≤ C * Real.sqrt X * (B * Real.exp (-(c₃ * Real.log X / Real.log P))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * B * Real.sqrt X * Real.exp (-(c₃ * Real.log X / Real.log P)) := by ring

/-! ### The faithful twin of `Lemma2NoExcBP` and its assembly -/

/-- P0082 page 358 Lemma 2 for small `δ`, the range Montgomery and Vaughan cover: for every zero
free constant `a > 0` there are `c₁, K > 0` and `δ₁ > 0` such that for `0 < δ < δ₁`,
`P = X^{6δ}`, all large `X` with no exceptional character, and every `1 ≤ m ≤ X`,
`|R₁(m) - m 𝔖(m)| ≤ K m φ(m)⁻¹ X exp(-c₁ log X / log P)`. It differs from `Lemma2NoExcBP` only by
`δ < δ₁` in place of `δ < 1/100`; `lemma2NoExcSmallDelta_of_BP` shows it is weaker. -/
def Lemma2NoExcSmallDelta : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c₁ K : ℝ, 0 < c₁ ∧ 0 < K ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      NoExceptionalReal a (X ^ (6 * δ)) →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ X →
        ‖R1 (X ^ (6 * δ)) X (m : ℤ) - (((m : ℝ) * singularSeries m : ℝ) : ℂ)‖ ≤
          K * ((m : ℝ) / (m.totient : ℝ)) * X *
            Real.exp (-(c₁ * Real.log X / Real.log (X ^ (6 * δ))))

/-- `Lemma2NoExcBP` implies its small `δ` twin. PROVED, sorry free. -/
theorem lemma2NoExcSmallDelta_of_BP (h : Lemma2NoExcBP) : Lemma2NoExcSmallDelta := by
  intro a ha
  obtain ⟨c₁, K, hc₁, hK, hL⟩ := h a ha
  exact ⟨c₁, K, hc₁, hK, 1 / 100, by norm_num, hL⟩

/-- P0082 Lemma 2 for small `δ`, "Combine (6.17) and (7.1) of Montgomery & Vaughan".
PROVED from the seven leaves above: `X^{1+δ}P⁻¹ = X·X^{-5δ}` is below `X exp(-c₆/(6δ))` once
`log X ≥ c₆/(30δ²)`, and `W² ≤ B² X exp(-2c₆ log X / log P)`. -/
theorem lemma2NoExcSmallDelta_of_leaves : Lemma2NoExcSmallDelta := by
  intro a ha
  obtain ⟨CA, hCA, hA⟩ := mv_617
  obtain ⟨c₆, B, δ₁, hc₆, hB, hδ₁, hW⟩ := mv_71 a ha
  refine ⟨c₆, CA * (1 + B + B ^ 2), hc₆, by positivity, min δ₁ (1 / 100),
    lt_min hδ₁ (by norm_num), ?_⟩
  intro δ hδ hδm
  obtain ⟨XA, hXA⟩ := hA δ hδ (lt_of_lt_of_le hδm (min_le_right _ _))
  obtain ⟨XB, hXB⟩ := hW δ hδ (lt_of_lt_of_le hδm (min_le_left _ _))
  refine ⟨max (max XA XB) (max 2 (Real.exp (c₆ / (30 * δ ^ 2)))), ?_⟩
  intro X hX hno m hm hmX
  have hXa : XA ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : XB ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2 : (2 : ℝ) ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe : Real.exp (c₆ / (30 * δ ^ 2)) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogP : Real.log (X ^ (6 * δ)) = 6 * δ * Real.log X := Real.log_rpow hX0 _
  have hratio : c₆ * Real.log X / Real.log (X ^ (6 * δ)) = c₆ / (6 * δ) := by
    rw [hlogP]; field_simp
  have hbA := hXA X hXa m hm hmX
  have hbW := hXB X hXb hno
  rw [hratio] at hbW ⊢
  set e := Real.exp (-(c₆ / (6 * δ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; have : 0 < c₆ / (6 * δ) := by positivity
    linarith
  set W := mvW (X ^ (6 * δ)) X
  have hW0 : 0 ≤ W := sum_nonneg (fun r _ => finsum_nonneg (fun χ => Real.sqrt_nonneg _))
  set ρ := (m : ℝ) / (m.totient : ℝ)
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hρ1 : 1 ≤ ρ := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le m
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have hsq0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  -- the first error term
  have hE : X ^ (1 + δ) / X ^ (6 * δ) ≤ X * e := by
    rw [Real.rpow_def_of_pos hX0, Real.rpow_def_of_pos hX0, ← Real.exp_sub, he]
    have hsplit : Real.log X * (1 + δ) - Real.log X * (6 * δ) =
        Real.log X + -(5 * δ * Real.log X) := by ring
    rw [hsplit, Real.exp_add, Real.exp_log hX0]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX0.le
    have hl : c₆ / (30 * δ ^ 2) ≤ Real.log X := by
      rw [← Real.log_exp (c₆ / (30 * δ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _) hXe
    have h30 : c₆ / (6 * δ) = 5 * δ * (c₆ / (30 * δ ^ 2)) := by field_simp; ring
    rw [h30]
    have : 5 * δ * (c₆ / (30 * δ ^ 2)) ≤ 5 * δ * Real.log X :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    linarith
  -- the W terms
  have hW1 : W * Real.sqrt X ≤ B * X * e := by
    calc W * Real.sqrt X ≤ B * Real.sqrt X * e * Real.sqrt X :=
          mul_le_mul_of_nonneg_right hbW hsq0
      _ = B * X * e := by linear_combination (B * e) * hsq
  have hW2 : W ^ 2 ≤ B ^ 2 * X * e := by
    have h1 : W ^ 2 ≤ (B * Real.sqrt X * e) ^ 2 := pow_le_pow_left₀ hW0 hbW 2
    have h2 : (B * Real.sqrt X * e) ^ 2 = B ^ 2 * X * (e * e) := by
      linear_combination (B ^ 2 * e ^ 2) * hsq
    have h3 : B ^ 2 * X * (e * e) ≤ B ^ 2 * X * e := by
      have : e * e ≤ e := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  calc _ ≤ CA * (X ^ (1 + δ) / X ^ (6 * δ)) + CA * ρ * (W * Real.sqrt X + W ^ 2) := hbA
    _ ≤ CA * (ρ * (X * e)) + CA * ρ * (B * X * e + B ^ 2 * X * e) := by
        have hXe0 : 0 ≤ X * e := by positivity
        gcongr
        calc X ^ (1 + δ) / X ^ (6 * δ) ≤ X * e := hE
          _ ≤ ρ * (X * e) := by nlinarith
    _ = CA * (1 + B + B ^ 2) * ρ * X * e := by ring

/-- P0082 page 362 Lemma 7 case i, the exact statement of `Decomp559b.leaf_absent_selected`,
CONDITIONAL ON `Lemma2NoExcSmallDelta` and `SingularSeriesEvenLowerBP`, the latter proved as
`Prep1121SingSeries.singularSeriesEvenLowerBP_split`. The proof is that of
`DQLeafAbsentSelected.leaf_absent_selected_of_lemma2` with `δ₀` also below `δ₁`. Sorry free. -/
theorem leaf_absent_selected_of_small (hL : Lemma2NoExcSmallDelta)
    (hS : SingularSeriesEvenLowerBP)
    (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨c₁, K, hc₁, hK, δ₁, hδ₁, hL⟩ := hL a ha
  obtain ⟨Cs, hCs, hS⟩ := hS
  refine ⟨min δ₁ (c₁ * Cs / (24 * K)), lt_min hδ₁ (by positivity), ?_⟩
  intro δ hδ hδ₀
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδ₀ (min_le_left _ _)
  have hδ2 : δ < c₁ * Cs / (24 * K) := lt_of_lt_of_le hδ₀ (min_le_right _ _)
  obtain ⟨X₀, hX₀⟩ := hL δ hδ hδ1
  refine ⟨1, one_pos, ?_⟩
  intro κ _ _
  refine ⟨Cs / 4, 1, by positivity, one_pos, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨N₀, ?_⟩
  intro N hN r _ _ hs j hj n hn heven hm hr1
  subst hr1
  have hXbig := hN₀ N hN
  have hX₀X : X₀ ≤ F γ N := le_trans (le_max_left _ _) hXbig
  have hX2 : 2 ≤ F γ N := le_trans (le_max_right _ _) hXbig
  have hnoexc := noExceptionalReal_of_selected_one hs
  have hwin := (Finset.mem_filter.mp hn).2
  have hνpos : (0 : ℤ) < nu γ n := by
    have : (0 : ℝ) < (nu γ n : ℝ) := by linarith [hwin.1]
    exact_mod_cast this
  have hj0 : 0 ≤ j := by rcases hj with h | h <;> omega
  have hnn : 0 ≤ nu γ n + j := by omega
  set k : ℕ := (nu γ n + j).toNat with hkdef
  have hk : ((k : ℕ) : ℤ) = nu γ n + j := Int.toNat_of_nonneg hnn
  rw [← hk] at heven hm ⊢
  have hk1 : 1 ≤ k := by omega
  have hkX : (k : ℝ) ≤ F γ N := by exact_mod_cast hm
  have hkeven : Even k := Int.even_coe_nat k |>.mp heven
  have hkhalf : F γ N / 2 < (k : ℝ) := by
    have h1' : (nu γ n : ℤ) ≤ (k : ℤ) := by omega
    have h2' : ((nu γ n : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast h1'
    have h3' : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
    linarith [hwin.1]
  have hbound := hX₀ (F γ N) hX₀X hnoexc k hk1 hkX
  set X := F γ N with hXdef
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogP : Real.log (X ^ (6 * δ)) = 6 * δ * Real.log X := Real.log_rpow hX0 _
  have hratio : c₁ * Real.log X / Real.log (X ^ (6 * δ)) = c₁ / (6 * δ) := by
    rw [hlogP]; field_simp
  rw [hratio] at hbound
  set e := Real.exp (-(c₁ / (6 * δ))) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hKe : K * e ≤ Cs / 4 := by
    have h1' : e ≤ 1 / (c₁ / (6 * δ)) := exp_neg_le_inv (by positivity)
    have h2' : 1 / (c₁ / (6 * δ)) = 6 * δ / c₁ := by field_simp
    rw [h2'] at h1'
    have h3' : K * e ≤ K * (6 * δ / c₁) := mul_le_mul_of_nonneg_left h1' hK.le
    have h4' : K * (6 * δ / c₁) ≤ Cs / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hδ2
      rw [mul_div_assoc', div_le_iff₀ hc₁]
      nlinarith
    linarith
  set ρ := (k : ℝ) / (k.totient : ℝ) with hρ
  have hφ : (0 : ℝ) < (k.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hρ1 : 1 ≤ ρ := by
    rw [hρ, le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le k
  have hsing := hS k hk1 hkeven
  have hre : (k : ℝ) * singularSeries k - K * ρ * X * e ≤
      (R1 (X ^ (6 * δ)) X ((k : ℕ) : ℤ)).re := by
    have h := Complex.abs_re_le_norm
      (R1 (X ^ (6 * δ)) X ((k : ℕ) : ℤ) - (((k : ℝ) * singularSeries k : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have := (abs_le.mp (h.trans hbound)).1
    linarith
  have hmain : Cs / 4 * X ≤ (R1 (X ^ (6 * δ)) X ((k : ℕ) : ℤ)).re := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hA1 : (k : ℝ) * (Cs * ρ) ≤ (k : ℝ) * singularSeries k :=
      mul_le_mul_of_nonneg_left hsing hk0
    have hA2 : K * ρ * X * e ≤ ρ * X * (Cs / 4) := by
      have := mul_le_mul_of_nonneg_left hKe (by positivity : (0 : ℝ) ≤ ρ * X)
      nlinarith
    have hA3 : ρ * (Cs * (X / 2)) ≤ ρ * (Cs * k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkhalf.le hCs.le) (by positivity)
    have hA4 : Cs / 4 * X ≤ ρ * (Cs / 4 * X) := by
      have : 0 ≤ Cs / 4 * X := by positivity
      nlinarith
    nlinarith
  have hP0 : 0 ≤ X ^ (6 * δ) := Real.rpow_nonneg hX0.le _
  have hD : 0 ≤ divisorError 1 (X ^ (6 * δ)) ((k : ℕ) : ℤ) := by
    unfold divisorError
    apply add_nonneg
    · refine mul_nonneg ?_ (sum_nonneg (fun q _ => div_nonneg (by positivity) (by positivity)))
      simpa using div_nonneg zero_le_one hP0
    · refine mul_nonneg ?_ (tsum_nonneg (fun q => by split_ifs <;> positivity))
      simp
  have : 0 ≤ 1 * X * divisorError 1 (X ^ (6 * δ)) ((k : ℕ) : ℤ) := by positivity
  linarith

/-- Twin check: `leaf_absent_selected_of_small` has exactly the type of the open leaf
`Decomp559b.leaf_absent_selected`. -/
example (hL : Lemma2NoExcSmallDelta) (hS : SingularSeriesEvenLowerBP) : True :=
  let _f : type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_absent_selected :=
    leaf_absent_selected_of_small hL hS
  trivial

#print axioms mv_remainder_66_68
#print axioms lemma2NoExcSmallDelta_of_BP
#print axioms leaf_absent_selected_of_small
#print axioms mv_617
#print axioms mv_71
#print axioms lemma2NoExcSmallDelta_of_leaves

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
