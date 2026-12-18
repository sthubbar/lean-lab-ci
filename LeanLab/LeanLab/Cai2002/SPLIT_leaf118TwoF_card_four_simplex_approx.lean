import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_four_half

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Split the five-variable model integral into the two complementary product ranges, according to whether the four prime logarithms sum below one. -/
theorem leaf118Four_region_split_identity :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    let FA : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            t1 + t2 + t3 + t4 < 2 / 3 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    let FB : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    F = FA + FB := by
  sorry

open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number below D to the two thirds power by the low-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_low_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FA : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            t1 + t2 + t3 + t4 < 2 / 3 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) := by
  sorry

open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number at least D to the two thirds power by the high-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_high_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FB : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := by
  sorry

open Classical in
/-- Helper identity splitting the inner chain sum into its low-product and high-product parts. -/
private theorem leaf118Four_inner_sum_split (D : ℝ) (q : ℕ) (PP : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
        ∏ p ∈ T, g p
      = (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p)
        + (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4))
    (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)) (fun T => ∏ p ∈ T, g p)]
  congr 1
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl

open Classical in
/-- Assembly of the two complementary product-range estimates and the model-integral split into the exact rank-five statement. -/
theorem leaf118TwoF_card_four_simplex_approx_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) : let F : ℝ := (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ 1 < t1 + t2 + t3 + t4 + 3 * t5 then (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0); ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ, (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) → ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) → (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D → ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤ Real.log z' / Real.log w * (1 + K / Real.log w)) → ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q * ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4), ∏ p ∈ T, g p ≤ (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
  dsimp only
  set F : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFdef
  set FA : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          t1 + t2 + t3 + t4 < 2 / 3 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFAdef
  set FB : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFBdef
  obtain ⟨DA, hA⟩ := leaf118Four_low_product_half K hK ε hε
  obtain ⟨DB, hB⟩ := leaf118Four_high_product_half K hK ε hε
  have hF : F = FA + FB := by
    simpa only [hFdef, hFAdef, hFBdef] using leaf118Four_region_split_identity
  refine ⟨max DA DB, fun D hD PP hPP g hg hAgrow => ?_⟩
  have hA' := hA D (le_trans (le_max_left _ _) hD) PP hPP g hg hAgrow
  have hB' := hB D (le_trans (le_max_right _ _) hD) PP hPP g hg hAgrow
  simp only [← hFAdef] at hA'
  simp only [← hFBdef] at hB'
  have hsum :
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
          ∏ p ∈ T, g p)
      = (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p)
        + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [leaf118Four_inner_sum_split D q PP g, mul_add]
  rw [hsum]
  calc
    (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p) +
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) +
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := add_le_add hA' hB'
    _ = (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
      rw [hF]
      ring

end LeanLab.Cai2002
