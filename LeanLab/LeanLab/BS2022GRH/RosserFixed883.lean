/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Fixed endpoint product condition in journal Theorem 4 p. 1218 display 2.
Even stopping induction in BJS v2 pp. 8 and 9, Lemma 12.
https://doi.org/10.1007/s11139-024-00866-x
https://arxiv.org/abs/2207.09452v2 -/
import LeanLab.BS2022GRH.Instances327

namespace LeanLab.BS2022GRH.RosserFixed883

open Real Finset Classical Decomp148f Decomp327a SieveAllLevels1611

/-- The fixed level condition can hold at 25 and fail at the prime 7
used in a positive second stopping term at level 625. -/
theorem fixed_guard_fails_at_active_prefix :
    let g : ℕ → ℝ := fun p => if p = 5 then 1 / 2 else 1 / 8350
    (∀ p ∈ ({5, 7} : Set ℕ), p.Prime ∧ 0 < g p ∧ g p < 1) ∧
    FixedPremise {5, 7} ∅ g (1 / 8349) 25 ∧
    ¬ FixedPremise {5, 7} ∅ g (1 / 8349) 7 ∧
    0 < stoppingTerm (siftingPrimes {5, 7} 25) 625 g 2 := by
  classical
  let g : ℕ → ℝ := fun p => if p = 5 then 1 / 2 else 1 / 8350
  have hg (p : ℕ) : 0 < g p ∧ g p < 1 := by
    by_cases h : p = 5 <;> norm_num [g, h]
  change (∀ p ∈ ({5, 7} : Set ℕ), p.Prime ∧ 0 < g p ∧ g p < 1) ∧
    FixedPremise {5, 7} ∅ g (1 / 8349) 25 ∧
    ¬ FixedPremise {5, 7} ∅ g (1 / 8349) 7 ∧
    0 < stoppingTerm (siftingPrimes {5, 7} 25) 625 g 2
  have hlog5 : 0 < log (5 : ℝ) := log_pos (by norm_num)
  have hlog25 : log (25 : ℝ) = 2 * log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_pow]
    norm_num
  have hS : siftingPrimes ({5, 7} : Set ℕ) 25 = ({5, 7} : Finset ℕ) := by
    ext p
    by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;>
      norm_num [siftingPrimes, h5, h7] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, hg p⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> decide
  · intro u hu huz
    calc
      _ = ∏ p ∈ ({5, 7} : Finset ℕ).filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)⁻¹ := by
        apply prod_congr _ (fun _ _ => rfl)
        ext p
        by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;> norm_num [h5, h7] at *
      _ ≤ _ := ?_
    have hlu : 0 < log u := log_pos hu
    have hr : 1 ≤ log (25 : ℝ) / log u :=
      (one_le_div hlu).2 (log_le_log (by linarith) huz.le)
    by_cases hu₅ : u ≤ 5
    · have hu₇ : u ≤ 7 := by linarith
      have hf : ({5, 7} : Finset ℕ).filter (fun p : ℕ => u ≤ (p : ℝ)) = {5, 7} := by
        ext p
        by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;> norm_num [h5, h7, hu₅, hu₇] at *
      rw [hf, prod_insert (by decide : 5 ∉ ({7} : Finset ℕ)), prod_singleton]
      have hlog := log_le_log (by linarith : 0 < u) hu₅
      have hratio : 2 ≤ log (25 : ℝ) / log u := by
        rw [le_div_iff₀ hlu, hlog25]
        linarith
      norm_num [g]
      linarith
    · by_cases hu₇ : u ≤ 7
      · have hf : ({5, 7} : Finset ℕ).filter (fun p : ℕ => u ≤ (p : ℝ)) = {7} := by
          ext p
          by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;> norm_num [h5, h7, hu₅, hu₇] at *
        rw [hf, prod_singleton]
        norm_num [g]
        linarith
      · have hf : ({5, 7} : Finset ℕ).filter (fun p : ℕ => u ≤ (p : ℝ)) = ∅ := by
          ext p
          by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;> norm_num [h5, h7, hu₅, hu₇] at *
        rw [hf, prod_empty]
        linarith
  · intro h
    have h := h 5 (by norm_num) (by norm_num)
    have hbound : (1 - g 5)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log 7 / log 5) := by
      refine le_trans (le_of_eq ?_) h
      rw [← prod_singleton (f := fun p : ℕ => (1 - g p)⁻¹)]
      apply prod_congr _ (fun _ _ => rfl)
      ext p
      by_cases h5 : p = 5 <;> by_cases h7 : p = 7 <;> norm_num [h5, h7] at *
    have hlog := log_le_log (by norm_num : (0 : ℝ) < 7 ^ 2)
      (by norm_num : (7 : ℝ) ^ 2 ≤ 5 ^ 3)
    rw [log_pow, log_pow] at hlog
    norm_num at hlog
    have hr : log (7 : ℝ) / log 5 ≤ 3 / 2 := by
      rw [div_le_iff₀ hlog5]
      linarith
    norm_num [g] at hbound
    linarith
  · rw [hS]
    unfold stoppingTerm
    apply Finset.sum_pos'
    · intro T hT
      exact mul_nonneg (prod_nonneg fun p _ => (hg p).1.le)
        (prod_nonneg fun p _ => sub_nonneg.mpr (hg p).2.le)
    · refine ⟨({5, 7} : Finset ℕ), mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), ?_⟩, ?_⟩
      · have hsort : ({5, 7} : Finset ℕ).sort (· ≥ ·) = [7, 5] := by
          rw [show ({5, 7} : Finset ℕ) = {7, 5} by decide]
          rw [sort_insert _ (by simp) (by decide : 7 ∉ ({5} : Finset ℕ)), sort_singleton]
        simp [hsort, Finset.prod_insert, Finset.card_insert_of_notMem]
        norm_num
      · exact mul_pos (prod_pos fun p _ => (hg p).1)
          (prod_pos fun p _ => sub_pos.mpr (hg p).2)

#print axioms fixed_guard_fails_at_active_prefix

end LeanLab.BS2022GRH.RosserFixed883
