import LeanLab.Routes.U1554LinnikGRH

/-!
# Split of `pintzRuzsa_C2_le` into five obligations

The sealed statement `pintzRuzsa_C2_le` claims `C2 ≤ 194 / 100`, where `C2` is the
rearrangement constant `∑' d, (k d : ℝ) / eps d` used for the powers-of-two sum in the
Linnik-Goldbach scheme. This module splits that single inequality into five smaller
obligations, each one an identity or a single estimate, and proves the statement from
them without using the target theorem.

The argument is the standard graded one for this constant: regroup the series by the
order of `2` modulo `d`, evaluate the finite initial segment exactly, and bound the
regrouped terms grade by grade. The first obligation is the regrouping itself. The
second identifies the regrouped summands on `e ≤ 24` with the Möbius formula values
already computed in the constant file. The third bounds the grades below `24`, the
fourth the grades from `25` to `48`, and the fifth the grades past `48`. The assembly
splits the regrouped series twice at `24` and adds the pieces; the two constant
comparisons are exact rational arithmetic.
-/

namespace LeanLab.Routes.U1554LinnikGRH

open Filter Real LeanLab.Linnik
open LeanLab.HeathBrownPuchta.Assembly (C9 small_of_rpow)
open LeanLab.HeathBrownPuchta.Decomp1530a (F)
open LeanLab.HeathBrownPuchta.Decomp1530c (Fzero Emodel Emodel_anti F_eq_Fzero)

/-- LEAF. Step 1 of the argument: regroup the series defining `C2` by the order of
`2` modulo `d`. Every `d ≥ 1` lands in exactly one grade `e = eps d`, and all terms
are nonnegative, so the rearrangement is legitimate. This is the identity that lets
the bound be proved grade by grade instead of on the original `d`-series. -/
theorem pintzRuzsa_split_grouping :
    LeanLab.HeathBrownPuchta.Lemma8Const.C2 =
      ∑' e : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) := by
  sorry

/-- LEAF. Step 2 of the argument: on the finite initial segment `e ≤ 24` the graded
multiplicity `kappaTrue e` agrees with the Möbius formula value `kappa e`, namely
`kappa e = ∑_{d ∣ e} μ(e/d) h(2^d − 1)`. This is what turns the finite part of the
regrouped series into an exactly checkable rational number. -/
theorem pintzRuzsa_split_kappa_mobius_24 :
    ∀ e, 1 ≤ e → e ≤ 24 →
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue e =
        (LeanLab.HeathBrownPuchta.Lemma8Const.kappa e : ℝ) := by
  sorry

/-- LEAF. Step 3 of the argument: the finite head of the regrouped series, the terms
of grade below `24`, is at most `18967 / 10000`. The exact value is
`1.8966358…`, obtained from the values `kappa 1 … kappa 24` through the previous
step. -/
theorem pintzRuzsa_split_head_le :
    ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1)
      ≤ 18967 / 10000 := by
  sorry

/-- LEAF. Step 4 of the argument: the middle block of the regrouped series, the terms
of grade from `25` to `48`, is at most `1 / 50`. The exact value is `0.0195022…`. -/
theorem pintzRuzsa_split_mid_le :
    ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 25) / ((e : ℝ) + 25)
      ≤ 1 / 50 := by
  sorry

/-- LEAF. Step 5 of the argument: the far tail of the regrouped series, the terms of
grade `≥ 49`, is at most `233 / 10000`. -/
theorem pintzRuzsa_split_far_le :
    ∑' e : ℕ,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 49) / ((e : ℝ) + 49)
      ≤ 233 / 10000 := by
  sorry

/-- Auxiliary estimate behind the regrouped series: `C2 ≥ 1`, since the `d = 1`
term alone contributes `1` and all terms are nonnegative. -/
private theorem one_le_C2 :
    (1 : ℝ) ≤ LeanLab.HeathBrownPuchta.Lemma8Const.C2 := by
  have hsum := C2_summable
  have hterm := hsum.sum_le_tsum ({1} : Finset ℕ) (fun i _ =>
    div_nonneg
      (by exact_mod_cast LeanLab.HeathBrownPuchta.Lemma8Const.k_nonneg i)
      (Nat.cast_nonneg _))
  rw [Finset.sum_singleton] at hterm
  have hk1 : LeanLab.HeathBrownPuchta.Lemma8Const.k 1 = 1 := by
    unfold LeanLab.HeathBrownPuchta.Lemma8Const.k
    have hcond : Odd 1 ∧ Squarefree 1 := ⟨odd_one, squarefree_one⟩
    simp [hcond]
  have he1 : LeanLab.HeathBrownPuchta.Lemma8Const.eps 1 = 1 := by
    unfold LeanLab.HeathBrownPuchta.Lemma8Const.eps
    have h : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h, orderOf_one]
  rw [hk1, he1] at hterm
  unfold LeanLab.HeathBrownPuchta.Lemma8Const.C2
  norm_num at hterm
  exact hterm

/-- Auxiliary fact behind the assembly: the regrouped series is summable. Given the
regrouping step, its `tsum` equals `C2`, which is at least `1`; a non-summable family
of extended-real terms has `tsum` `0` by `tsum_eq_zero_of_not_summable`, so the family
is summable. -/
private theorem summable_kappaTrue_div :
    Summable fun e : ℕ =>
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) := by
  by_contra h
  have ht : ∑' e : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
      ((e : ℝ) + 1) = 0 := tsum_eq_zero_of_not_summable h
  have hg := pintzRuzsa_split_grouping
  rw [← hg] at ht
  linarith [one_le_C2, ht]

/-- Pointwise shift of the regrouped summand at offset `24`. -/
private theorem shift_f_24 (i : ℕ) :
    LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 24 + 1) /
        (((i + 24 : ℕ) : ℝ) + 1) =
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25) := by
  have harg : i + 24 + 1 = i + 25 := by omega
  rw [harg]
  congr 1
  push_cast
  ring

/-- Pointwise shift of the regrouped summand at offset `48`. -/
private theorem shift_f_48 (i : ℕ) :
    LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 24 + 24 + 1) /
        (((i + 24 + 24 : ℕ) : ℝ) + 1) =
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) / ((i : ℝ) + 49) := by
  have harg : i + 24 + 24 + 1 = i + 49 := by omega
  rw [harg]
  congr 1
  push_cast
  ring

/-- The head of the regrouped series, in the leaf's form. -/
private theorem head_eq :
    ∑ e ∈ Finset.range 24,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) e =
      ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) :=
  Finset.sum_congr rfl fun _ _ => rfl

/-- The middle block of the regrouped series, shifted by `24`. -/
private theorem mid_eq :
    ∑ i ∈ Finset.range 24,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) (i + 24) =
      ∑ i ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25) :=
  Finset.sum_congr rfl fun i _ => shift_f_24 i

/-- The far tail of the regrouped series as a `tsum`, shifted by `48`. -/
private theorem tsum_shift_48 :
    (∑' i : ℕ,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) (i + 24 + 24)) =
      ∑' i : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) /
        ((i : ℝ) + 49) :=
  tsum_congr fun i => shift_f_48 i

/-- ASSEMBLY. From the five leaves above: split the regrouped series twice at `24`,
identify the pieces with the three bound lemmas, and add. No sorry, and the sealed
target theorem is not used. -/
theorem pintzRuzsa_C2_le_split : LeanLab.HeathBrownPuchta.Lemma8Const.C2 ≤ 194 / 100 := by
  have hsum : Summable fun e : ℕ =>
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) :=
    summable_kappaTrue_div
  have hf24 := (summable_nat_add_iff 24).2 hsum
  have hsplit1 := Summable.sum_add_tsum_nat_add 24 hsum
  have hsplit2 := Summable.sum_add_tsum_nat_add 24 hf24
  have h3 := pintzRuzsa_split_head_le
  have h4 := pintzRuzsa_split_mid_le
  have h5 := pintzRuzsa_split_far_le
  have hC : LeanLab.HeathBrownPuchta.Lemma8Const.C2 =
      (∑ e ∈ Finset.range 24,
          LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1)) +
        ((∑ i ∈ Finset.range 24,
            LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25)) +
          ∑' i : ℕ,
            LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) / ((i : ℝ) + 49)) := by
    rw [pintzRuzsa_split_grouping, ← hsplit1, ← hsplit2, mid_eq, tsum_shift_48, head_eq]
  rw [hC]
  linarith [h3, h4, h5]

end LeanLab.Routes.U1554LinnikGRH
