/-
Split of the middle exponent strip of the two-prime Q1 family in the
Fable1129EM0Families development.

The middle strip (`3/10 < a` and `a <= 7/20`) is cut into four contiguous
subfamilies by the size of the smaller prime exponent `b`:
`b <= 127/1000`, `127/1000 < b <= 129/1000`, `129/1000 < b <= 131/1000`
and `131/1000 < b`. The four subfamilies have pairwise disjoint predicates
whose union is the middle strip family, each is strictly smaller than the
leaf this file splits, and each is stated in full sum form. Private lemmas
on twoSum assemble the four LEAFs into the exact statement of that leaf.
No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_full51_two_lemma35_Q1

namespace LeanLab.BHP1997.Fable1129EM0Families
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- twoSum only depends on its predicate pointwise. -/
private theorem split_amid_twoSum_predicate_congr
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
private theorem split_amid_twoSum_add {ε x : ℝ} {m : ℕ}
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

/-- LEAF: 1 of 4, the lowest b strip of the middle a strip. The step of the
proof that treats the two-prime family in Q1 whose larger prime has
exponent a with `3/10 < a` and `a <= 7/20` and whose smaller prime
exponent b is at most `127/1000`. Full sum over J, off the exceptional set, for the
part of the middle strip family in that b range. Strictly smaller than
the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aMid_b1 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000) ε) := by
  sorry

/-- LEAF: 2 of 4, the second b strip of the middle a strip. The step of the
proof that treats the two-prime family in Q1 whose larger prime has
exponent a with `3/10 < a` and `a <= 7/20` and whose smaller prime
exponent b lies in `(127/1000, 129/1000]`. Full sum over J, off the exceptional set, for the
part of the middle strip family in that b range. Strictly smaller than
the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aMid_b2 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000) ε) := by
  sorry

/-- LEAF: 3 of 4, the third b strip of the middle a strip. The step of the
proof that treats the two-prime family in Q1 whose larger prime has
exponent a with `3/10 < a` and `a <= 7/20` and whose smaller prime
exponent b lies in `(129/1000, 131/1000]`. Full sum over J, off the exceptional set, for the
part of the middle strip family in that b range. Strictly smaller than
the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aMid_b3 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000) ε) := by
  sorry

/-- LEAF: 4 of 4, the highest b strip of the middle a strip. The step of the
proof that treats the two-prime family in Q1 whose larger prime has
exponent a with `3/10 < a` and `a <= 7/20` and whose smaller prime
exponent b is greater than `131/1000`. Full sum over J, off the exceptional set, for the
part of the middle strip family in that b range. Strictly smaller than
the family: one more conjunct. -/
theorem leaf_full51_two_lemma35_Q1_aMid_b4 (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (131 : ℝ)/1000 < b) ε) := by
  sorry

/-- The middle strip family splits as the pointwise union of its four b
subfamilies, and the subfamilies are pairwise disjoint. The parent family
is the union of `b <= 127/1000`, `127/1000 < b <= 129/1000`,
`129/1000 < b <= 131/1000` and `131/1000 < b`, sorted by total order. -/
theorem leaf_full51_two_lemma35_Q1_aMid_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full51 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε) := by
  have h1 := leaf_full51_two_lemma35_Q1_aMid_b1 h4 h9 hε hε8
  have h2 := leaf_full51_two_lemma35_Q1_aMid_b2 h4 h9 hε hε8
  have h3 := leaf_full51_two_lemma35_Q1_aMid_b3 h4 h9 hε hε8
  have h4' := leaf_full51_two_lemma35_Q1_aMid_b4 h4 h9 hε hε8
  have hsum := full51_add h1 (full51_add h2 (full51_add h3 h4'))
  refine full51_congr hsum ⟨1, fun x hx m hm => ?_⟩
  have hpoint : twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
        (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m =
      twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000) ε x m +
        (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧
            (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000) ε x m +
          (twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧
              (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000) ε x m +
            twoSum (fun a b => ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧
                (131 : ℝ)/1000 < b) ε x m)) := by
    calc twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
          (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ε x m
        = twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000) ∨ ((((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000) ∨ ((((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000) ∨ (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (131 : ℝ)/1000 < b)))) ε x m := by
            refine split_amid_twoSum_predicate_congr (fun a b => ?_) ε x m
            constructor
            · intro h
              by_cases h1 : b ≤ (127 : ℝ)/1000
              · exact Or.inl ⟨h, h1⟩
              · have h1' : (127 : ℝ)/1000 < b := not_le.mp h1
                by_cases h2 : b ≤ (129 : ℝ)/1000
                · exact Or.inr (Or.inl ⟨h, h1', h2⟩)
                · have h2' : (129 : ℝ)/1000 < b := not_le.mp h2
                  by_cases h3 : b ≤ (131 : ℝ)/1000
                  · exact Or.inr (Or.inr (Or.inl ⟨h, h2', h3⟩))
                  · exact Or.inr (Or.inr (Or.inr ⟨h, not_le.mp h3⟩))
            · rintro (h | h | h | h) <;> exact h.1
      _ = twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000)) ε x m + twoSum (fun a b => ((((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000) ∨ ((((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000) ∨ (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (131 : ℝ)/1000 < b)))) ε x m :=
            split_amid_twoSum_add (fun a b h => by
              obtain ⟨⟨-, h1⟩, hrest⟩ := h
              rcases hrest with h2 | h3 | h4
              · linarith [h1, h2.2.1]
              · linarith [h1, h3.2.1]
              · linarith [h1, h4.2])
      _ = twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000)) ε x m +
          (twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000)) ε x m + twoSum (fun a b => ((((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000) ∨ (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (131 : ℝ)/1000 < b))) ε x m) :=
            congrArg (fun y => twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000)) ε x m + y)
              (split_amid_twoSum_add (fun a b h => by
                obtain ⟨⟨-, h1⟩, hrest⟩ := h
                rcases hrest with h2 | h3
                · linarith [h1.2, h2.2.1]
                · linarith [h1.2, h3.2]))
      _ = twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000)) ε x m +
          (twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000)) ε x m +
            (twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (129 : ℝ)/1000 < b ∧ b ≤ (131 : ℝ)/1000)) ε x m + twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (131 : ℝ)/1000 < b)) ε x m)) :=
            congrArg (fun y => twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ b ≤ (127 : ℝ)/1000)) ε x m + y)
              (congrArg (fun z => twoSum (fun a b => (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧ (3 : ℝ)/10 < a ∧ a ≤ (7 : ℝ)/20) ∧ (127 : ℝ)/1000 < b ∧ b ≤ (129 : ℝ)/1000)) ε x m + z)
                (split_amid_twoSum_add (fun a b h => by
                  obtain ⟨⟨-, h1⟩, hrest⟩ := h
                  linarith [h1.2, hrest.2])))
  exact hpoint.symm

end LeanLab.BHP1997.Fable1129EM0Families
