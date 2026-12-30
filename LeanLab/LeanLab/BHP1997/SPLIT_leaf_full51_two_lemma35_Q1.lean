/-
Split of leaf_full51_two_lemma35_Q1 of Fable1129EM0Families.

The two prime family in the quadrilateral Q1 is split by the size of the
exponent a of the larger prime into three contiguous strips: a at most 3/10,
3/10 < a at most 7/20, and 7/20 < a. The three subfamilies have pairwise
disjoint predicates whose union is the Q1 family, each is strictly smaller
than the parent, and each is stated in full sum form. Two private lemmas on
twoSum assemble the three LEAFs into the exact parent statement. No new
definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Families

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- twoSum only depends on its predicate pointwise. -/
private theorem split_q1_twoSum_predicate_congr
    {P Q : ℝ → ℝ → Prop} (h : ∀ a b, P a b ↔ Q a b) (ε x : ℝ) (m : ℕ) :
    twoSum P ε x m = twoSum Q ε x m := by
  unfold twoSum
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  have hpq := h (expo ε x p1) (expo ε x p2)
  have hc : (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        P (expo ε x p1) (expo ε x p2)) ↔
      (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := by tauto
  by_cases h1 : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)
  · have h2 : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2) := hc.mp h1
    simp [h1, h2]
  · have h2 : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := fun hh => h1 (hc.mpr hh)
    simp [h1, h2]

/-- twoSum is additive over pointwise disjoint predicates. -/
private theorem split_q1_twoSum_add {ε x : ℝ} {m : ℕ}
    {P Q : ℝ → ℝ → Prop} (hdisj : ∀ a b, ¬(P a b ∧ Q a b)) :
    twoSum (fun a b => P a b ∨ Q a b) ε x m =
      twoSum P ε x m + twoSum Q ε x m := by
  unfold twoSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  have hpq := hdisj (expo ε x p1) (expo ε x p2)
  by_cases hB : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m
  · by_cases hP : P (expo ε x p1) (expo ε x p2)
    · have hQ : ¬ Q (expo ε x p1) (expo ε x p2) := fun hq => hpq ⟨hP, hq⟩
      simp [hB, hP, hQ]
    · by_cases hQ : Q (expo ε x p1) (expo ε x p2)
      · simp [hB, hP, hQ]
      · simp [hB, hP, hQ]
  · have hnotOr : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        (P (expo ε x p1) (expo ε x p2) ∨ Q (expo ε x p1) (expo ε x p2))) := by tauto
    have hnotP : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        P (expo ε x p1) (expo ε x p2)) := by tauto
    have hnotQ : ¬(p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        Q (expo ε x p1) (expo ε x p2)) := by tauto
    simp [hnotOr, hnotP, hnotQ]

/-- LEAF: 1 of 3, the low exponent strip. The step of the proof that treats the
two prime family in Q1 whose larger prime has exponent a at most 3/10. Full
sum over J, off the exceptional set, for the part of the Q1 family with a at
most 3/10. Strictly smaller than the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aLow (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      a ≤ (3 : ℝ)/10) ε) := by
  sorry

/-- LEAF: 2 of 3, the middle exponent strip. The step of the proof that treats
the two prime family in Q1 whose larger prime has exponent a with
3/10 < a at most 7/20. Full sum over J, off the exceptional set, for the part
of the Q1 family in that strip. Strictly smaller than the family: two more
conjuncts. -/
theorem leaf_full51_two_lemma35_Q1_aMid (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε) := by
  sorry

/-- LEAF: 3 of 3, the high exponent strip. The step of the proof that treats
the two prime family in Q1 whose larger prime has exponent a with 7/20 < a.
Full sum over J, off the exceptional set, for the part of the Q1 family in
that strip. Strictly smaller than the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aHigh (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (7 : ℝ)/20 < a) ε) := by
  sorry

/-- The three disjoint a-strips assemble along the pointwise union identity. The
parent family splits as a at most 3/10, then 3/10 < a at most 7/20, then
7/20 < a; the predicates are pairwise disjoint and their union is the family. -/
theorem leaf_full51_two_lemma35_Q1_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      regionQ1 ε a b) ε) := by
  have h1 := leaf_full51_two_lemma35_Q1_aLow h4 h9 hε hε8
  have h2 := leaf_full51_two_lemma35_Q1_aMid h4 h9 hε hε8
  have h3 := leaf_full51_two_lemma35_Q1_aHigh h4 h9 hε hε8
  have hsum := full51_add h1 (full51_add h2 h3)
  refine full51_congr hsum ⟨1, fun x hx m hm => ?_⟩
  have hpoint : twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m =
      twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
          a ≤ (3 : ℝ)/10) ε x m +
        (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m +
          twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (7 : ℝ)/20 < a) ε x m) := by
    calc twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m
        = twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧ a ≤ (3 : ℝ)/10) ∨
              (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                  (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∨
                ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                    regionQ1 ε a b) ∧
                  (7 : ℝ)/20 < a))) ε x m := by
            refine split_q1_twoSum_predicate_congr (fun a b => ?_) ε x m
            constructor
            · intro h
              by_cases h1 : a ≤ (3 : ℝ)/10
              · exact Or.inl ⟨h, h1⟩
              · have h1' : (3 : ℝ)/10 < a := not_le.mp h1
                by_cases h2 : a ≤ (7 : ℝ)/20
                · exact Or.inr (Or.inl ⟨h, h1', h2⟩)
                · exact Or.inr (Or.inr ⟨h, not_le.mp h2⟩)
            · rintro (h | h | h) <;> exact h.1
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (3 : ℝ)/10) ε x m +
          twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧
                (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∨
              ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a)) ε x m :=
            split_q1_twoSum_add (fun a b h => by
              obtain ⟨⟨-, h1⟩, hrest⟩ := h
              rcases hrest with h2 | h3
              · linarith [h1, h2.2.1]
              · linarith [h1, h3.2])
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (3 : ℝ)/10) ε x m +
          (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m +
            twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a) ε x m) := by
            rw [split_q1_twoSum_add
              (P := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20)
              (Q := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (7 : ℝ)/20 < a) (fun a b h => by
                obtain ⟨⟨-, h2⟩, ⟨-, h3⟩⟩ := h
                linarith [h2.2, h3])]
  exact hpoint.symm

end LeanLab.BHP1997.Fable1129EM0Families
