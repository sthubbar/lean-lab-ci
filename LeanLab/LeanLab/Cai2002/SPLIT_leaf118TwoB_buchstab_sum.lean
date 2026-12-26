/-
Split of the Buchstab sum estimate leaf118TwoB_buchstab_sum into the rank-one chains
and the tail of nonempty even chains of rank at least three. The Buchstab decomposition
and rank-one bound are proved. The tail bound remains open.
-/
import LeanLab.Cai2002.Split118SieveTwoBuchstab
import LeanLab.Cai2002.Split118SieveTwoFirst

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the rank-one part of the Buchstab sum, over the empty chain T = ∅ with q³ ≥ D,
is bounded by (1/2 + ε/3) times the product V = ∏_{p ∈ PP} (1 - g p). This is the
telescoping step together with the reciprocal product estimate at w = D^{1/3}. -/
theorem leaf118TwoB_rank_one_bound (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
        (∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε / 3) := by
  exact first_term_endpoint_split118TwoF908 K hK (ε / 3) (by positivity)

open Classical in
/-- LEAF: the tail of the Buchstab sum over the nonempty even chains T of rank at least
three is bounded by (e^γ - 3/2 + 2ε/3) times the product V = ∏_{p ∈ PP} (1 - g p).
This is the inductive estimate for the remaining failing chains. -/
theorem leaf118TwoB_tail_bound (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          (Real.exp Real.eulerMascheroniConstant - 3 / 2 + 2 * ε / 3) := by
  sorry

open Classical in
private theorem buchstab_split_leaf118TwoB (D : ℝ) (g : ℕ → ℝ) (PP : Finset ℕ) :
    ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
          Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p =
      ∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => T = ∅), Finset.filter_filter,
    Finset.filter_filter, mul_add]
  congr 1
  have h0 : rosserUpper118TwoI D ∅ := fun q hq => absurd hq (Finset.notMem_empty q)
  have hset : ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧
      Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T = ∅)) =
      if D ≤ (q : ℝ) ^ 3 then {∅} else ∅ := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    split_ifs with hq
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, h⟩
        exact h
      · rintro rfl
        refine ⟨Finset.empty_subset _, ⟨h0, by simp, by simpa using hq⟩, rfl⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨_, _, hle⟩, rfl⟩
      apply hq
      simpa using hle
  rw [hset]
  split_ifs <;> simp


open Classical in
/-- Assembly of leaf118TwoB_buchstab_sum from the rank-one bound and the tail bound. -/
theorem leaf118TwoB_buchstab_sum_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w : ℝ, 2 ≤ w → w < Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
          Real.log (Real.sqrt D) / Real.log w * (1 + K / Real.log w)) →
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D1, h1⟩ := leaf118TwoB_rank_one_bound K hK ε hε
  obtain ⟨D2, h2⟩ := leaf118TwoB_tail_bound K hK ε hε
  refine ⟨max D1 D2, fun D hD PP hPP g hg hA2 => ?_⟩
  have h1' := h1 D (le_trans (le_max_left _ _) hD) PP hPP g hg hA2
  have h2' := h2 D (le_trans (le_max_right _ _) hD) PP hPP g hg hA2
  rw [buchstab_split_leaf118TwoB D g PP]
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  calc (∏ p ∈ PP, (1 - g p)) +
        ((∑ q ∈ PP.filter (fun q : ℕ => D ≤ (q : ℝ) ^ 3),
            (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) +
          ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
              (rosserUpper118TwoI D T ∧ Even T.card ∧
                D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅), ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) +
        ((∏ p ∈ PP, (1 - g p)) * (1 / 2 + ε / 3) +
          (∏ p ∈ PP, (1 - g p)) *
            (Real.exp Real.eulerMascheroniConstant - 3 / 2 + 2 * ε / 3)) := by
        linarith [h1', h2']
    _ = (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by ring

end LeanLab.Cai2002
