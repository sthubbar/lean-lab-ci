/-
Decomposition of `leaf_full51_D_three_516` from
`LeanLab.BHP1997.Fable1129EM0Families`.

The target is the full character sum for the high part of the three prime family.  This file
separates the pointwise coefficient estimate, the estimate for one character, and the finite
character count.  The assembly combines the one-character estimate with the character count.
No existing Lean file is edited.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families

open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- LEAF: The pointwise coefficient estimate for the high three prime family.  Every term in
the triple divisor sum is a nonnegative indicator, and there are at most as many ordered prime
triples as ordered divisor triples.  The concrete test case is a fixed `x` and `m`, where the
right side is the cube of the number of divisors of `m`.
-/
theorem leaf_F6412_coefficient_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ x : ℝ, ∀ m : ℕ,
      0 ≤ threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m ∧
      threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m ≤ (m.divisors.card : ℝ) ^ 3 := by
  sorry

/-- LEAF: The one-character integral estimate for the high three prime family.  This removes
the finite sum over characters from the target and retains only one twisted integral.  The
coefficient estimate from the preceding leaf is an explicit premise.  The concrete test case is
one character at a fixed modulus.
-/
theorem leaf_F6412_one_character_estimate
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    (hcoef : ∀ x : ℝ, ∀ m : ℕ,
      0 ≤ threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m ∧
      threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m ≤ (m.divisors.card : ℝ) ^ 3) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
                  (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
                  ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε x m : ℂ) *
                  χ (m : ZMod q) /
                  (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
            C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
              Real.log x ^ (-A') / (q : ℝ) := by
  sorry

/-- LEAF: The finite character count used after summing the one-character estimates.  The
retained characters form a subset of all characters modulo `q`, and there are at most `q`
characters modulo `q`.  The concrete test case is the full character group modulo `q`.
-/
theorem leaf_F6412_character_count
    {ε x : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    ((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter
      (· ≠ 1)).card : ℝ) ≤ (q : ℝ) := by
  sorry

/-- The target statement, assembled from the pointwise coefficient estimate, the one-character
integral estimate, and the character count.  The proof has no sorry.
-/
theorem leaf_full51_D_three_516_F6412
(h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Full51 ε (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  intro A' hA'
  have hcoef := leaf_F6412_coefficient_bound hε hε8
  obtain ⟨C, hC0, hC⟩ :=
    leaf_F6412_one_character_estimate h4 h9 hε hε8 hcoef A' hA'
  refine ⟨max C 1, fun x hx q hq1 hq2 => ?_⟩
  have hxC : C ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hfactor : 0 ≤
      (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') := by
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hlog _
    have hsquare : 0 ≤
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) := by
      positivity
    exact mul_nonneg hsquare hpow
  have hsum := Finset.sum_le_sum (fun χ hχ =>
    hC x hxC q hq1 hq2 χ hχ)
  rw [Finset.sum_const, Finset.card_mul] at hsum
  have hcard := leaf_F6412_character_count (ε := ε) (x := x) (q := q) hq1
  have hnonneg : 0 ≤ C *
      (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A') / (q : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 hfactor) (by norm_num)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hcard hnonneg
  calc
    _ ≤ (((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter
        (· ≠ 1)).card : ℝ)) * (C *
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') / (q : ℝ)) := hsum
    _ ≤ (q : ℝ) * (C *
        (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') / (q : ℝ)) := hmul
    _ = C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') := by
        field_simp
        ring

end LeanLab.BHP1997.Fable1129EM0Families
