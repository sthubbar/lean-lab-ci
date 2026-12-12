/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputsRestriction

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/--The unrestricted fibre in the lab reconstruction of the Selberg sum
contains 77 on the right at cutoff 12. The truncated fibre on the left is empty. -/
theorem selberg_lcm_fiber_counterexample :
    1 ∣ envelopingPrimeProduct 5 12 ∧ 77 ∣ envelopingPrimeProduct 5 12 ∧
    (1 : ℕ) ∣ 77 ∧
    {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊(12 : ℝ)⌋₊ ∧ (Nat.lcm 1 δ : ℝ) ≤ 12 ∧ Nat.lcm 1 δ = 77} ≠
      ((fun e : ℕ => (77 / 1) * e) '' {e : ℕ | e ∣ 1}) := by
  have hmem (p : ℕ) (hp : p.Prime) (h₁ : 5 < p) (h₂ : p ≤ 12) :
      p ∣ envelopingPrimeProduct 5 12 := by
    unfold envelopingPrimeProduct
    apply Finset.dvd_prod_of_mem (fun x => x)
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by norm_num; omega), hp, h₁, by exact_mod_cast h₂⟩
  have h₇ := hmem 7 (by decide) (by decide) (by decide)
  have h₁₁ := hmem 11 (by decide) (by decide) (by decide)
  refine ⟨one_dvd _, (show Nat.Coprime 7 11 by decide).mul_dvd_of_dvd_of_dvd h₇ h₁₁,
    one_dvd _, ?_⟩
  intro he
  have hr : 77 ∈ ((fun e : ℕ => (77 / 1) * e) '' {e : ℕ | e ∣ 1}) := ⟨1, dvd_refl _, by decide⟩
  rw [← he] at hr
  have h : (Nat.lcm 1 77 : ℝ) ≤ 12 := hr.2.2.1
  norm_num at h

/--At the prime two the lab's local root count equals the prime.
The unrestricted y form in the lab therefore gives zero where the original sum is one. -/
theorem selberg_y_form_counterexample :
    2 ∣ envelopingPrimeProduct 1 (5/2) ∧
    envelopingG 1 2 (5/2) ≠
      (∑ m ∈ (envelopingPrimeProduct 1 (5/2)).divisors.filter
      (fun m : ℕ => 2 ∣ m ∧ (m : ℝ) ≤ 5/2), envelopingH 1 m) /
        (∏ p ∈ (2 : ℕ).primeFactors, (envelopingOmega 1 p : ℝ) / p) := by
  have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by norm_num
  have hP : envelopingPrimeProduct 1 (5/2) = 2 := by
    unfold envelopingPrimeProduct
    rw [hf]
    norm_num [prod_filter, prod_range_succ, Nat.prime_two]
  have h₁ : envelopingH 1 1 = 1 := by simp [envelopingH]
  have h₂ : envelopingH 1 2 = 0 := by
    simp [envelopingH, Nat.prime_two.squarefree, Nat.prime_two.primeFactors, envelopingOmega]
  rw [hP]
  refine ⟨dvd_refl _, ?_⟩
  have hG : envelopingG 1 2 (5/2) = 1 := by
    unfold envelopingG
    rw [hf, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num [sum_filter, h₁, h₂]
  rw [hG, Nat.prime_two.divisors]
  norm_num [sum_filter, h₁, h₂]

/-- Grouping the Selberg sum by its least common multiple retains the cutoff on
the new index. For a squarefree index below the cutoff, the remaining choices
are the divisors of the fixed argument. -/
theorem truncated_lcm_fiber {d m : ℕ} (hm : Squarefree m) (hdm : d ∣ m) (z : ℝ) :
    {k : ℕ | 1 ≤ k ∧ k ≤ ⌊z⌋₊ ∧ (Nat.lcm d k : ℝ) ≤ z ∧ Nat.lcm d k = m} =
      if (m : ℝ) ≤ z then ((fun e : ℕ => (m / d) * e) '' {e : ℕ | e ∣ d}) else ∅ := by
  classical
  let u := m / d
  have hmul : u * d = m := Nat.div_mul_cancel hdm
  have hcop : u.Coprime d := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hm)
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hu0
    exact hm.ne_zero (by simpa [hu0] using hmul.symm)
  ext k
  by_cases hz : (m : ℝ) ≤ z
  · rw [ite_eq_left hz]
    constructor
    · rintro ⟨_, _, _, hk⟩
      have hum : u ∣ Nat.lcm d k := by rw [hk, ← hmul]; exact dvd_mul_right _ _
      have huk : u ∣ k := hcop.dvd_of_dvd_mul_left (hum.trans (Nat.lcm_dvd_mul d k))
      obtain ⟨e, rfl⟩ := huk
      refine ⟨e, ?_, rfl⟩
      have he := Nat.dvd_lcm_right d (u * e)
      rw [hk, ← hmul] at he
      exact (Nat.mul_dvd_mul_iff_left hu).mp he
    · rintro ⟨e, he, rfl⟩
      change e ∣ d at he
      have hed : u * e ∣ m := hmul ▸ Nat.mul_dvd_mul_left u he
      have hl : Nat.lcm d (u * e) = m := by
        apply Nat.dvd_antisymm (Nat.lcm_dvd hdm hed)
        rw [← hmul]
        exact hcop.mul_dvd_of_dvd_of_dvd
          ((dvd_mul_right u e).trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
      have hpos : 0 < u * e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hm.ne_zero)
      have hle : u * e ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hed
      have hlz : (Nat.lcm d (u * e) : ℝ) ≤ z := (show (Nat.lcm d (u * e) : ℝ) = m by exact_mod_cast hl).le.trans hz
      refine ⟨hpos, ?_, hlz, hl⟩
      exact Nat.le_floor ((by exact_mod_cast hle : ((u * e : ℕ) : ℝ) ≤ m).trans hz)
  · rw [ite_eq_right hz]
    constructor
    · rintro ⟨_, _, h, hk⟩
      exact (hz (hk ▸ h)).elim
    · intro h
      exact h.elim

/-- The divisor sum at two also detects the missing small prime hypothesis in
the lab form of the local divisor identity. -/
theorem selberg_divisor_sum_counterexample :
    Squarefree (2 : ℕ) ∧ (∀ p ∈ (2 : ℕ).primeFactors, 1 < p) ∧
    (∑ e ∈ (2 : ℕ).divisors, envelopingH 1 e) ≠
      envelopingH 1 2 / (∏ p ∈ (2 : ℕ).primeFactors, (envelopingOmega 1 p : ℝ) / p) := by
  refine ⟨Nat.prime_two.squarefree, fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt, ?_⟩
  rw [Nat.prime_two.divisors]
  norm_num [envelopingH, Nat.prime_two.squarefree, Nat.prime_two.primeFactors, envelopingOmega]

end LeanLab.Teravainen2016
