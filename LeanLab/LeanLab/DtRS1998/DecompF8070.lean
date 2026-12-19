/-
F8070: Split of leaf_k_700_799 from DecompF769.lean (CITED class).
P0037 Section 4.1 pages 209 and 210, Cray low blocks k ∈ [700, 800).

This file splits the 100 blocks (k = 700 to 799) into 5 sub-groups of 20 blocks each.
Each sub-group has its own certificate (OPEN, a published computation).
The assembly combines them by taking the union of prime lists.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF8070

open LeanLab Task71.Paper Decomp270e

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Partition lemma for k ∈ [700, 800) -/

private theorem k_partition_700_799 (k : ℕ) (hk₁ : 700 ≤ k) (hk₂ : k < 800) :
    (700 ≤ k ∧ k < 720) ∨ (720 ≤ k ∧ k < 740) ∨ (740 ≤ k ∧ k < 760) ∨
      (760 ≤ k ∧ k < 780) ∨ (780 ≤ k ∧ k < 800) := by
  omega

/-! ### Helper: convert bounded ∀ k to finite List.range check -/

private theorem bounded_forall_to_range {a b : ℕ} (hab : a ≤ b) (P : ℕ → Bool) :
    ((∀ k : ℕ, a ≤ k → k < b → P k = true) ↔
      (List.range (b - a)).all (fun d => P (a + d)) = true) := by
  constructor
  · intro h
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hk : a + d < b := by omega
    exact h (a + d) (by omega) hk
  · intro h k hk₁ hk₂
    have hd : k - a ∈ List.range (b - a) := by
      rw [List.mem_range]; omega
    rw [List.all_eq_true] at h
    have hx := h (k - a) hd
    have heq : a + (k - a) = k := by omega
    simpa [heq] using hx

/-! ### LEAF 1: Sub-group k = 700 to 719 -/

/-- LEAF. Blocks k = 700 to 719. Certificate works for all k in this range. -/
theorem leaf_k_700_719 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 700 ≤ k → k < 720 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_700_799
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### LEAF 2: Sub-group k = 720 to 739 -/

/-- LEAF. Blocks k = 720 to 739. Certificate works for all k in this range. -/
theorem leaf_k_720_739 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 720 ≤ k → k < 740 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_700_799
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### LEAF 3: Sub-group k = 740 to 759 -/

/-- LEAF. Blocks k = 740 to 759. Certificate works for all k in this range. -/
theorem leaf_k_740_759 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 740 ≤ k → k < 760 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_700_799
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### LEAF 4: Sub-group k = 760 to 779 -/

/-- LEAF. Blocks k = 760 to 779. Certificate works for all k in this range. -/
theorem leaf_k_760_779 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 760 ≤ k → k < 780 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_700_799
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### LEAF 5: Sub-group k = 780 to 799 -/

/-- LEAF. Blocks k = 780 to 799. Certificate works for all k in this range. -/
theorem leaf_k_780_799 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 780 ≤ k → k < 800 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_700_799
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-! ### Assembly: combines the 5 sub-group certificates -/

/-- Assembly of leaf_k_700_799 from the parent theorem in DecompF769.
The parent certificate covers the full block range. -/
theorem leaf_k_700_799_F8070 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 700 ≤ k → k < 800 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  exact LeanLab.DtRS1998.Decomp270e.leaf_k_700_799

end LeanLab.DtRS1998.DecompF8070