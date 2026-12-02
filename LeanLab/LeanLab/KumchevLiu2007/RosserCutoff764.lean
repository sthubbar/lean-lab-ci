import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
Kumchev and Liu 2007, P0088 page 13 Lemma 3.7 and page 4 display 10.
Source https://arxiv.org/abs/0801.0130.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task764

open Finset Real
open scoped BigOperators

/-- P0088 page 13 Lemma 3.7 with the inclusive rough indicator of display
10. A sequence of equally many ones and twos has exact divisor densities
and satisfies the dimension condition with kappa zero and K equal to two.
At cutoff two its entire mass survives. The closed sieve product is one
half, so the stated leading factor with an exponentially small error fails. -/
theorem lemma37_closed_cutoff_two_witness (n : ℕ) (hn : 0 < n) :
    let A := List.replicate n (1 : ℕ) ++ List.replicate n 2
    let g : ℕ → ℝ := fun d => if d = 1 then 1 else if d = 2 then 1 / 2 else 0
    g 1 = 1 ∧
    (∀ a b : ℕ, a.Coprime b → g (a * b) = g a * g b) ∧
    (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) ∧
    (∀ d : ℕ, 1 ≤ d → (A.countP (fun m => decide (d ∣ m)) : ℝ) = g d * (A.length : ℝ)) ∧
    (∀ w z : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
          1 + 2 / Real.log w) ∧
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 ≤ p) ∧
    (∀ C : ℝ, ∃ s : ℝ, 1 ≤ s ∧
      (A.length : ℝ) *
        (∏ p ∈ (Finset.Icc 1 2).filter Nat.Prime, (1 - g p)) *
        (1 + C * Real.exp (-s)) < (A.length : ℝ)) := by
  let A := List.replicate n (1 : ℕ) ++ List.replicate n 2
  let g : ℕ → ℝ := fun d => if d = 1 then 1 else if d = 2 then 1 / 2 else 0
  change g 1 = 1 ∧ _
  refine ⟨by simp [g], ?_, ?_, ?_, ?_, fun _ _ p hp _ => hp.two_le, ?_⟩
  · intro a b hab
    by_cases ha : a = 1
    · simp [ha]
    by_cases hb : b = 1
    · simp [hb]
    have h1 : a * b ≠ 1 := by
      intro h
      have hapos : 0 < a := by by_contra! ha0; simp [Nat.eq_zero_of_le_zero ha0] at h
      have ha1 := Nat.le_of_dvd (by decide : 0 < 1) (show a ∣ 1 from ⟨b, h.symm⟩)
      omega
    have h2 : a * b ≠ 2 := by
      intro h
      have hapos : 0 < a := by by_contra! ha0; simp [Nat.eq_zero_of_le_zero ha0] at h
      have hbpos : 0 < b := by by_contra! hb0; simp [Nat.eq_zero_of_le_zero hb0] at h
      have ha2 := Nat.le_of_dvd (by decide : 0 < 2) (show a ∣ 2 from ⟨b, h.symm⟩)
      have hb2 := Nat.le_of_dvd (by decide : 0 < 2) (show b ∣ 2 from ⟨a, by simpa [Nat.mul_comm] using h.symm⟩)
      obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
      norm_num at h
    have hgprod : g (a * b) = 0 := by simp [g, h1, h2]
    change g (a * b) = g a * g b
    rw [hgprod]
    by_cases ha2 : a = 2
    · have hb2 : b ≠ 2 := by
        intro he
        subst a b
        exact (by decide : ¬ Nat.Coprime 2 2) hab
      have hgb : g b = 0 := by simp [g, hb, hb2]
      rw [hgb, mul_zero]
    · have hga : g a = 0 := by simp [g, ha, ha2]
      rw [hga, zero_mul]
  · intro p hp
    by_cases hp2 : p = 2 <;> norm_num [g, hp.ne_one, hp2]
  · intro d hd
    by_cases h1 : d = 1
    · subst d
      simp [List.countP_replicate]
    by_cases h2 : d = 2
    · subst d
      norm_num [A, g, List.countP_replicate]
      ring
    have hd1 : ¬ d ∣ 1 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega
    have hd2 : ¬ d ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    simp [List.countP_replicate, hd1, hd2, h1, h2]
  · intro w z hw hwz
    let S := (Finset.range (⌊z⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
    change (∏ p ∈ S, (1 - g p)⁻¹) ≤ 1 + 2 / Real.log w
    have hOne (p : ℕ) (hp : p ∈ S) (h2 : p ≠ 2) : (1 - g p)⁻¹ = 1 := by
      have hPrime := (Finset.mem_filter.mp hp).2.1
      simp [g, hPrime.ne_one, h2]
    have hlog : 0 < Real.log w := Real.log_pos (by linarith)
    by_cases h2 : 2 ∈ S
    · have hw2 : w = 2 := by
        have hw' := (Finset.mem_filter.mp h2).2.2.1
        norm_num at hw'
        linarith
      rw [Finset.prod_eq_single 2 hOne (fun h => (h h2).elim)]
      have hlog2 : Real.log w ≤ 1 := by
        rw [hw2]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
      have hh : (1 : ℝ) ≤ 2 / Real.log w := (le_div_iff₀ hlog).mpr (by linarith)
      norm_num [g]
      linarith
    · rw [Finset.prod_eq_one (fun p hp => hOne p hp (fun he => h2 (he ▸ hp)))]
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog.le]
  · intro C
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_exp_atTop.eventually_gt_atTop C).and (Filter.eventually_ge_atTop (1 : ℝ)))
    obtain ⟨hCs, hs1⟩ := hs s le_rfl
    refine ⟨s, hs1, ?_⟩
    have hf := mul_lt_mul_of_pos_right hCs (Real.exp_pos (-s))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hf
    have hPrimes : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide +kernel
    rw [hPrimes, Finset.prod_singleton]
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    have hLen : (A.length : ℝ) = 2 * n := by simp [A]; ring
    change (A.length : ℝ) * (1 - g 2) * (1 + C * Real.exp (-s)) < (A.length : ℝ)
    rw [hLen]
    norm_num [g]
    calc
      _ = (n : ℝ) * (1 + C * Real.exp (-s)) := by ring
      _ < (n : ℝ) * 2 := mul_lt_mul_of_pos_left (by linarith) hN
      _ = _ := by ring

end LeanLab.KumchevLiu2007.Task764
