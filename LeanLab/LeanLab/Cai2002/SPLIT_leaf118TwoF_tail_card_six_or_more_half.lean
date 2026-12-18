import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the chains of cardinality six, the base rank of the remaining tail, are dominated by the
sorted seven-variable logarithmic model integral, with a quarter of epsilon reserved for the
passage from the finite chain sums to the continuum model. -/
theorem leaf118TwoF_card_six_simplex_approx (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = 6)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (F + ε / 4)
  := by
  sorry
open Classical in
/-- LEAF: the seven-variable model integral of the cardinality-six chains stays below the rational
share of the available tail constant that the assembly reserves for the base rank. -/
theorem leaf118TwoF_card_six_simplex_budget :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹
        else 0);
    F ≤ 9 / 250 := by
  sorry
open Classical in
/-- LEAF: the chains of cardinality at least eight but still inside the growing rank cutoff, the
range the inductive estimates govern, stay within the share of the tail constant left after the
base rank, plus an eighth of epsilon. -/
theorem leaf118TwoF_card_eight_up_inductive_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8)
  := by
  sorry
open Classical in
/-- LEAF: the chains of cardinality at or above the growing rank cutoff, the range the direct
estimates govern, contribute only an eighth of epsilon once the level is large. -/
theorem leaf118TwoF_card_eight_up_direct_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (ε / 8)
  := by
  sorry
open Classical in
/-- Assembly of the cardinality-six base rank, its model budget, and the two
higher-rank ranges into the exact target statement. -/
theorem leaf118TwoF_tail_card_six_or_more_half_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧
                T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by

  obtain ⟨D1, h1⟩ := leaf118TwoF_card_six_simplex_approx K hK ε hε
  have h2 := leaf118TwoF_card_six_simplex_budget
  obtain ⟨D3, h3⟩ := leaf118TwoF_card_eight_up_inductive_half K hK ε hε
  obtain ⟨D4, h4⟩ := leaf118TwoF_card_eight_up_direct_half K hK ε hε
  refine ⟨max D1 (max D3 D4), fun D hD PP hPP g hg hA => ?_⟩
  have h1' := h1 D (le_trans (le_max_left D1 (max D3 D4)) hD) PP hPP g hg hA
  have h3' := h3 D (le_trans (le_trans (le_max_left D3 D4) (le_max_right D1 (max D3 D4))) hD)
      PP hPP g hg hA
  have h4' := h4 D (le_trans (le_max_right D3 D4) (le_trans (le_max_right D1 (max D3 D4)) hD))
      PP hPP g hg hA
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  have hPg : ∀ q ∈ PP, 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q := by
    intro q hq
    refine mul_nonneg (Finset.prod_nonneg (fun p hp => ?_)) (hg q hq).1
    have hlt := (hg p (Finset.mem_filter.mp hp).1).2
    linarith
  have hNN : ∀ q ∈ PP, ∀ T ∈ (PP.filter (fun p : ℕ => q < p)).powerset, 0 ≤ ∏ p ∈ T, g p := by
    intro q hq T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP : p ∈ PP := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1
    have := (hg p hpP).1
    linarith
  have hsplit : ∀ q : ℕ,
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p
        = (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
          + ((∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
            + (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)) := by
    intro q
    rw [show (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p)
        = (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
          + (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not _ (fun T => T.card = 6) (fun T => ∏ p ∈ T, g p)).symm]
    rw [show (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6), ∏ p ∈ T, g p)
        = (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
          + (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not _ (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2) (fun T => ∏ p ∈ T, g p)).symm]
  have houter : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p)
      = ((∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
        + ((∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
          + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [hsplit q, mul_add, mul_add]
  have h2' : (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ, if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0) ≤ 9 / 250 := h2
  have step1 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = 6)),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have h6c : T.card = 6 := (Finset.mem_filter.mp hT).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1, ?_⟩
      exact ⟨⟨hBIG.1, hBIG.2⟩, h6c⟩
  have b1 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) * (9 / 250 + ε / 4) :=
    (step1.trans h1').trans (mul_le_mul_of_nonneg_left (add_le_add_left h2' (ε / 4)) hV)
  have step3 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have hlt : (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2 :=
        (Finset.mem_filter.mp hT).2
      have h6c : ¬ T.card = 6 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
      have h0 : T.card ≠ 0 := by
        intro hc
        exact hBIG.2.1 (Finset.card_eq_zero.mp hc)
      have h8 : 8 ≤ T.card := by
        rcases hBIG.1.2.1 with ⟨k, hk⟩
        omega
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT).1).1).1, ?_⟩
      exact ⟨hBIG, ⟨h8, hlt⟩⟩
  have b3 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) *
      ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8) :=
    step3.trans h3'
  have step4 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have hge : ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2 :=
        (Finset.mem_filter.mp hT).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT).1).1).1, ?_⟩
      exact ⟨hBIG, le_of_not_gt hge⟩
  have b4 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) * (ε / 8) :=
    step4.trans h4'
  have hfin : (∏ p ∈ PP, (1 - g p)) * (9 / 250 + ε / 4) +
      ((∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8) +
        (∏ p ∈ PP, (1 - g p)) * (ε / 8))
      = (∏ p ∈ PP, (1 - g p)) *
        ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
    ring
  rw [houter]
  linarith

end LeanLab.Cai2002
