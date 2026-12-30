/-
Split of leaf_kept_D_four_lemma33 of Fable1129M1Kept.

The four prime sum over the region D with a grouping in lowerFourCovered is
split by the grouping alternative: first the four covered triples, then the
four ordered pair regions of a sum of three exponents with the fourth.
Two private lemmas on fourSum assemble the five LEAFs into the exact parent
statement. No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
open scoped BigOperators
open MeasureTheory

/-- A real if-then-else with the same then and else branches respects a
propositional equivalence of its conditions. -/
private theorem split_kept_D_four_ite_congr {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (v : ℝ) : (if p then v else 0) = (if q then v else 0) := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

/-- fourSum only depends on its predicate pointwise. -/
private theorem split_kept_D_four_predicate_congr {P Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ a b c d, P a b c d ↔ Q a b c d) (ε x : ℝ) (m : ℕ) :
    fourSum P ε x m = fourSum Q ε x m := by
  unfold fourSum
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  refine Finset.sum_congr rfl fun p4 _ => ?_
  have hpq := h (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  refine split_kept_D_four_ite_congr ?_ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpq.mp h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpq.mpr h9⟩

/-- fiveSum partition: the union of eight predicates on four real variables,
cut into the four-triple block and four mutually exclusive pair-region cases,
decomposes fourSum into the right-associated sum of five fourSums. -/
private theorem split_kept_D_four_cover5
    (B d1 d2 d3 d4 d5 d6 d7 d8 : ℝ → ℝ → ℝ → ℝ → Prop)
    (ε x : ℝ) (m : ℕ) :
    fourSum (fun a b c d => B a b c d ∧
      ((d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∨
        (d5 a b c d ∨ d6 a b c d ∨ d7 a b c d ∨ d8 a b c d))) ε x m =
    fourSum (fun a b c d => B a b c d ∧
      (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d)) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧ d5 a b c d) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ d6 a b c d) ε x m +
    (fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ ¬ d6 a b c d ∧ d7 a b c d) ε x m +
    fourSum (fun a b c d => B a b c d ∧
      ¬ (d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∧
        ¬ d5 a b c d ∧ ¬ d6 a b c d ∧ ¬ d7 a b c d ∧ d8 a b c d) ε x m))) := by
  unfold fourSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  refine Finset.sum_congr rfl fun p4 _ => ?_
  by_cases hD : (d1 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d2 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d3 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4) ∨
      d4 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4))
  <;> by_cases h5 : d5 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h6 : d6 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h7 : d7 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> by_cases h8 : d8 (expo ε x p1) (expo ε x p2) (expo ε x p3) (expo ε x p4)
  <;> simp [hD, h5, h6, h7, h8]

/-- LEAF: the case where at least one of the four triples among the four
exponents is covered by a two-prime grouping of upperPrimeCovered. -/
theorem leaf_kept_D_four_prime_covered (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d)) ε) := by
  sorry

/-- LEAF: the case where no triple is covered by a two-prime grouping and the
first ordered pair region, the sum a+b+c paired with d, covers the quadruple. -/
theorem leaf_kept_D_four_pair_sum_abc (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      upperPairRegion ε (a+b+c) d) ε) := by
  sorry

/-- LEAF: the case where the previous cover tests fail and the second ordered
pair region, the sum a+b+d paired with c, covers the quadruple. -/
theorem leaf_kept_D_four_pair_sum_abd (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      upperPairRegion ε (a+b+d) c) ε) := by
  sorry

/-- LEAF: the case where the earlier cover tests fail and the third ordered
pair region, the sum a+c+d paired with b, covers the quadruple. -/
theorem leaf_kept_D_four_pair_sum_acd (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      ¬ upperPairRegion ε (a+b+d) c ∧
      upperPairRegion ε (a+c+d) b) ε) := by
  sorry

/-- LEAF: the case where the earlier cover tests fail and the fourth ordered
pair region, the sum b+c+d paired with a, covers the quadruple. -/
theorem leaf_kept_D_four_pair_sum_bcd (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d =>
      (pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
        a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
        (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) ∧
      ¬ (upperPrimeCovered ε a b c ∨ upperPrimeCovered ε a b d ∨
        upperPrimeCovered ε a c d ∨ upperPrimeCovered ε b c d) ∧
      ¬ upperPairRegion ε (a+b+c) d ∧
      ¬ upperPairRegion ε (a+b+d) c ∧
      ¬ upperPairRegion ε (a+c+d) b ∧
      upperPairRegion ε (b+c+d) a) ε) := by
  sorry

theorem leaf_kept_D_four_lemma33_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  have h1 := leaf_kept_D_four_prime_covered h4 h9 hε hε8
  have h2 := leaf_kept_D_four_pair_sum_abc h4 h9 hε hε8
  have h3 := leaf_kept_D_four_pair_sum_abd h4 h9 hε hε8
  have h4' := leaf_kept_D_four_pair_sum_acd h4 h9 hε hε8
  have h5 := leaf_kept_D_four_pair_sum_bcd h4 h9 hε hε8
  have hsum := prefix52_add h1 (prefix52_add h2 (prefix52_add h3 (prefix52_add h4' h5)))
  refine prefix52_congr hsum ⟨1, fun x hx m hm => ?_⟩
  let B : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d =>
    pairBase ε a b ∧ regionD ε a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d
  let d1 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a b c
  let d2 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a b d
  let d3 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε a c d
  let d4 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPrimeCovered ε b c d
  let d5 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+b+c) d
  let d6 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+b+d) c
  let d7 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (a+c+d) b
  let d8 : ℝ → ℝ → ℝ → ℝ → Prop := fun a b c d => upperPairRegion ε (b+c+d) a
  have htarget : fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε x m =
      fourSum (fun a b c d => B a b c d ∧
        ((d1 a b c d ∨ d2 a b c d ∨ d3 a b c d ∨ d4 a b c d) ∨
          (d5 a b c d ∨ d6 a b c d ∨ d7 a b c d ∨ d8 a b c d))) ε x m := by
    refine split_kept_D_four_predicate_congr (fun a b c d => ?_) ε x m
    simp only [B, d1, d2, d3, d4, d5, d6, d7, d8, lowerFourCovered]
    tauto
  have hcover := split_kept_D_four_cover5 B d1 d2 d3 d4 d5 d6 d7 d8 ε x m
  rw [htarget]
  exact hcover.symm

end LeanLab.BHP1997.Fable1129M1Kept
