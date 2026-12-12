import Mathlib
import LeanLab.Cai2002.Split118SieveTwoBuchstab

/-!
# Cai 2002, page 598 Lemma 1: the endpoint form of A2 implies the pair form

Burst-20261210, session S5. AI wrote the Lean code. Binary Goldbach is open.

Every prime of PP lies below √D, so the pair form of Opera de Cribro (11.129) at z' = √D is the
endpoint form. Hence the endpoint LEAF leaf118TwoB_buchstab_sum of Split118SieveTwoBuchstab.lean
implies the pair LEAF leaf118TwoP_buchstab_sum of Split118SieveTwoPairs.lean: closing the first
would close the second. No new definitions.
-/

namespace LeanLab.Cai2002

open Classical in
/-- Page 598, Lemma 1, and Opera de Cribro (11.129): the conclusion of leaf118TwoP_buchstab_sum of
Split118SieveTwoPairs.lean, CONDITIONAL ON leaf118TwoB_buchstab_sum. -/
theorem buchstab_pair_of_endpoint_split118TwoBr (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∏ p ∈ PP, (1 - g p) +
        ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => rosserUpper118TwoI D T ∧
            Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3), ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (Real.exp Real.eulerMascheroniConstant + ε) := by
  obtain ⟨D0, hD0⟩ := leaf118TwoB_buchstab_sum K hK ε hε
  refine ⟨D0, fun D hD PP hPP g hg hpair => hD0 D hD PP hPP g hg ?_⟩
  intro w hw hwz
  have hset : PP.filter (fun p : ℕ => w ≤ (p : ℝ)) =
      PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) := by
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun h => ⟨h, (hPP p hp).2⟩, fun h => h.1⟩
  rw [hset]
  exact hpair w (Real.sqrt D) hw hwz le_rfl

end LeanLab.Cai2002
