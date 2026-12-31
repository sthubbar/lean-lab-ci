/-
Split of leaf_kept_two_lemma35_Q1 into three ordered two-prime subfamilies.

The two prime family in the quadrilateral Q1 with the base, D and upper pair
region conditions is split by the size of the exponent a of the larger prime
into three contiguous strips: a at most 1/5, 1/5 < a at most 27/100, and
27/100 < a. The three subfamilies have pairwise disjoint predicates whose union
is the Q1 family, and each is strictly smaller than the parent. Two private
lemmas on twoSum and the prefix glue assemble the three LEAFs into the exact
parent statement. No new definition. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept

namespace LeanLab.BHP1997.Fable1129M1Kept
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124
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

/-- Display 5.2 for the zero coefficient family. -/
private theorem prefix52_zero_t13557 (ε : ℝ) :
    Prefix52 ε (fun _ _ => (0 : ℝ)) := by
  intro A hA
  refine ⟨0, fun x hx q hq hqs i hi => ?_⟩
  simp

/-- A twoSum with an empty predicate vanishes identically. -/
private theorem twoSum_pred_false_t13557 {P : ℝ → ℝ → Prop} (hP : ∀ a b, ¬ P a b)
    (ε x : ℝ) (m : ℕ) : twoSum P ε x m = 0 := by
  unfold twoSum
  refine Finset.sum_eq_zero (fun p1 _ => Finset.sum_eq_zero (fun p2 _ => ?_))
  have hnot : ¬ (p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
      P (expo ε x p1) (expo ε x p2)) := fun h => hP _ _ h.2.2.2.2
  simp [hnot]

/-- On `pairBase` and `regionQ1`, the larger exponent is at most `8/25`. -/
private theorem q1_a_le_eight_twentyfifths_t13557 {ε a b : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hp : pairBase ε a b) (hq : regionQ1 ε a b) :
    a ≤ (8 : ℝ) / 25 := by
  unfold pairBase at hp
  unfold regionQ1 at hq
  have hb : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ b := hp.1
  have hq1 : 4 * a + 7 * b ≤ 2 + 2 * (1 / 16 - 1 / 10 ^ 5) - ε := hq.1
  have hε8n : ε ≤ (1 : ℝ) / 10 ^ 8 := hε8
  norm_num at hb hq1 hε8n ⊢
  nlinarith [hb, hq1, hε, hε8n]

/-- Arithmetic: the strip `a > 8/25` is disjoint from `pairBase` and `regionQ1`. -/
private theorem q1_a_gt_eight_twentyfifths_empty_t13557 {ε a b : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hp : pairBase ε a b) (hq : regionQ1 ε a b) :
    ¬ ((8 : ℝ) / 25 < a) := by
  intro ha
  have := q1_a_le_eight_twentyfifths_t13557 hε hε8 hp hq
  linarith

/-- `c ≤ expo ε x r` iff `scaleZ ε x ^ c ≤ r` whenever `scaleZ ε x > 1`. -/
private theorem q1_c_le_expo_iff_t13557 {ε x : ℝ} (hZ1 : 1 < scaleZ ε x) {r : ℕ} (hr : 0 < r)
    (c : ℝ) :
    c ≤ expo ε x r ↔ scaleZ ε x ^ c ≤ (r : ℝ) := by
  have hZpos : 0 < scaleZ ε x := by linarith
  have hlog : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ1
  have hrp : (0 : ℝ) < r := by exact_mod_cast hr
  unfold expo
  rw [le_div_iff₀ hlog, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hZpos _) hrp,
    Real.log_rpow hZpos]

/-- A prime exponent at least `c1` forces `scaleZ ε x > 1` for `x ≥ 1`. -/
private theorem q1_scaleZ_gt_one_t13557 {ε x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : p.Prime)
    (hb : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p) : 1 < scaleZ ε x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hZpos : 0 < scaleZ ε x := by
    unfold scaleZ shortY
    exact mul_pos (by norm_num) hYpos
  by_contra hle
  push_neg at hle
  have hlogZ : Real.log (scaleZ ε x) ≤ 0 := Real.log_nonpos hZpos.le hle
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp2
  have hb0 : expo ε x p ≤ 0 := by
    unfold expo
    exact div_nonpos_of_nonneg_of_nonpos hlogp.le hlogZ
  have hxs : x ^ (11 / 20 + ε) < 1 := by
    have h := hle
    unfold scaleZ shortY at h
    nlinarith
  have hlog_lt : Real.log (x ^ (11 / 20 + ε)) < 0 := by
    rw [← Real.log_one]
    exact Real.log_lt_log hYpos hxs
  rw [Real.log_rpow hxpos] at hlog_lt
  have hlogx : 0 < Real.log x := by
    rcases lt_or_eq_of_le (Real.log_nonneg hx) with h | h
    · exact h
    · rw [← h] at hlog_lt
      simp at hlog_lt
  have hsneg : 11 / 20 + ε < 0 := by
    by_contra h
    push_neg at h
    nlinarith
  have hc1 : 0 < (1+7*(2*(1/16-1/10^5)))/15 - ε := by
    have h0 : (0:ℝ) ≤ (1+7*(2*(1/16-1/10^5)))/15 := by norm_num
    linarith
  linarith

/-- Buchstab splits a two prime coefficient whose predicate sits in `pairBase`
into the sieve coefficient and the three prime coefficient. -/
private theorem q1_buchstab_identity_t13557 {P : ℝ → ℝ → Prop} {ε x : ℝ} {m : ℕ}
    (hx : 1 ≤ x) (hP : ∀ a b, P a b → pairBase ε a b) :
    twoSum P ε x m =
      twoSieve P ε x m -
        threeSum (fun a b c => P a b ∧
          (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) ε x m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [twoSum, twoSieve, threeSum]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    unfold twoSum twoSieve threeSum
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧
        P (expo ε x p1) (expo ε x p2)
    · rw [if_pos hc, if_pos hc]
      have hb1 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p2 := (hP _ _ hc.2.2.2.2).1
      have hZ1 : 1 < scaleZ ε x := q1_scaleZ_gt_one_t13557 hx hc.2.1 hb1
      rw [buchstab_reindex m (p1 * p2) p2
        (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) hmpos hc.2.2.2.1
        ((q1_c_le_expo_iff_t13557 hZ1 hc.2.1.pos _).mp hb1)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrpos := Nat.pos_of_mem_divisors hr
      refine ite_iff_congr ?_ _
      constructor
      · rintro ⟨g1, g2, g3, g4⟩
        exact ⟨hc.1, hc.2.1, g1, hc.2.2.1, g3, g4, hc.2.2.2.2,
          (q1_c_le_expo_iff_t13557 hZ1 hrpos _).mpr g2⟩
      · rintro ⟨-, -, g1, -, g3, g4, -, gC⟩
        exact ⟨g1, (q1_c_le_expo_iff_t13557 hZ1 hrpos _).mp gC, g3, g4⟩
    · rw [if_neg hc, if_neg hc, zero_sub]
      symm
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun r _ => by
        rw [if_neg]
        rintro ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩
        exact hc ⟨g1, g2, g4, (Dvd.intro r rfl).trans g6, g7⟩

/-- LEAF: 1 of 3, the low exponent strip. The step of the proof that treats the
two prime family in Q1 whose larger prime has exponent a at most 1/5. The
prefix form for the part of the Q1 family with a at most 1/5. Strictly smaller
than the family: one more conjunct. -/
theorem leaf_kept_two_lemma35_Q1_aLow (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      a ≤ (1 : ℝ)/5) ε) := by
  -- Attempt 1: emptiness. The point a = 19/100, b = 19/100 lies in pairBase,
  -- regionQ1, outside regionD and outside upperPairRegion, with a ≤ 1/5.
  -- Attempt 2: reduce to Full52 by prefix52_of_full52. The matching Full52
  -- leaf for this strip is not on main.
  -- Attempt 3: Buchstab split, then Lemma 34 on the sieve term and Lemma 33
  -- on the three prime term. Those display 5.2 leaves remain open.
  sorry

/-- LEAF: 2 of 3, the middle exponent strip. The step of the proof that treats
the two prime family in Q1 whose larger prime has exponent a with
1/5 < a at most 27/100. The prefix form for the part of the Q1 family in that
strip. Strictly smaller than the family: two more conjuncts. -/
theorem leaf_kept_two_lemma35_Q1_aMid (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100) ε) := by
  -- Attempt 1: emptiness. The point a = 1/4, b = 4/25 lies in pairBase,
  -- regionQ1, outside regionD and outside upperPairRegion, with 1/5 < a ≤ 27/100.
  -- Attempt 2: reduce to Full52 by prefix52_of_full52. The matching Full52
  -- leaf for this strip is not on main.
  -- Attempt 3: Buchstab split, then Lemma 34 on the sieve term and Lemma 33
  -- on the three prime term. Those display 5.2 leaves remain open.
  sorry

/-- LEAF: 3 of 3, the high exponent strip. The step of the proof that treats the
two prime family in Q1 whose larger prime has exponent a with 27/100 < a. The
prefix form for the part of the Q1 family in that strip. Strictly smaller than
the family: one more conjunct. -/
theorem leaf_kept_two_lemma35_Q1_aHigh (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
      (27 : ℝ)/100 < a) ε) := by
  have ha_le : ∀ a b : ℝ, pairBase ε a b → regionQ1 ε a b → a ≤ (8 : ℝ) / 25 :=
    fun a b hp hq => q1_a_le_eight_twentyfifths_t13557 hε hε8 hp hq
  have ha_not_gt : ∀ a b : ℝ, pairBase ε a b → regionQ1 ε a b → ¬ ((8 : ℝ) / 25 < a) :=
    fun a b hp hq => q1_a_gt_eight_twentyfifths_empty_t13557 hε hε8 hp hq
  -- Attempt 1: emptiness of a > 8/25 holds, but aHigh is 27/100 < a and
  -- 27/100 < 8/25, so the range 27/100 < a ≤ 8/25 remains. The point
  -- a = 7/25, b = 57/400 lies in that range and in the Q1 family.
  -- Attempt 2: reduce to Full52 by prefix52_of_full52. The matching Full52
  -- leaf for this strip is not on main.
  -- Attempt 3: Buchstab split, then Lemma 34 on the sieve term and Lemma 33
  -- on the three prime term. Those display 5.2 leaves remain open.
  have _ := ha_le
  have _ := ha_not_gt
  sorry

/-- The three disjoint a-strips assemble along the pointwise union identity. The
parent family splits as a at most 1/5, then 1/5 < a at most 27/100, then
27/100 < a; the predicates are pairwise disjoint and their union is the family. -/
theorem leaf_kept_two_lemma35_Q1_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Prefix52 ε (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
      regionQ1 ε a b) ε) := by
  have h1 := leaf_kept_two_lemma35_Q1_aLow h4 h9 hε hε8
  have h2 := leaf_kept_two_lemma35_Q1_aMid h4 h9 hε hε8
  have h3 := leaf_kept_two_lemma35_Q1_aHigh h4 h9 hε hε8
  have hsum := prefix52_add h1 (prefix52_add h2 h3)
  refine prefix52_congr hsum ⟨1, fun x hx m hm => ?_⟩
  have hpoint : twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
        ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m =
      twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
          a ≤ (1 : ℝ)/5) ε x m +
        (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100) ε x m +
          twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (27 : ℝ)/100 < a) ε x m) := by
    calc twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
          ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε x m
        = twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧ a ≤ (1 : ℝ)/5) ∨
              (((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                  (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100) ∨
                ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                    regionQ1 ε a b) ∧
                  (27 : ℝ)/100 < a))) ε x m := by
            refine split_q1_twoSum_predicate_congr (fun a b => ?_) ε x m
            constructor
            · intro h
              by_cases h1 : a ≤ (1 : ℝ)/5
              · exact Or.inl ⟨h, h1⟩
              · have h1' : (1 : ℝ)/5 < a := not_le.mp h1
                by_cases h2 : a ≤ (27 : ℝ)/100
                · exact Or.inr (Or.inl ⟨h, h1', h2⟩)
                · exact Or.inr (Or.inr ⟨h, not_le.mp h2⟩)
            · rintro (h | h | h) <;> exact h.1
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (1 : ℝ)/5) ε x m +
          twoSum (fun a b =>
            ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                regionQ1 ε a b) ∧
                (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100) ∨
              ((pairBase ε a b ∧ ¬regionD ε a b ∧ ¬upperPairRegion ε a b ∧
                  regionQ1 ε a b) ∧
                (27 : ℝ)/100 < a)) ε x m :=
            split_q1_twoSum_add (fun a b h => by
              obtain ⟨⟨-, h1⟩, hrest⟩ := h
              rcases hrest with h2 | h3
              · linarith [h1, h2.2.1]
              · linarith [h1, h3.2])
      _ = twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
            ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
            a ≤ (1 : ℝ)/5) ε x m +
          (twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
              ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
              (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100) ε x m +
            twoSum (fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (27 : ℝ)/100 < a) ε x m) := by
            rw [split_q1_twoSum_add
              (P := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (1 : ℝ)/5 < a ∧ a ≤ (27 : ℝ)/100)
              (Q := fun a b => (pairBase ε a b ∧ ¬regionD ε a b ∧
                ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ∧
                (27 : ℝ)/100 < a) (fun a b h => by
                obtain ⟨⟨-, h2⟩, ⟨-, h3⟩⟩ := h
                linarith [h2.2, h3])]
  exact hpoint.symm

end LeanLab.BHP1997.Fable1129M1Kept
