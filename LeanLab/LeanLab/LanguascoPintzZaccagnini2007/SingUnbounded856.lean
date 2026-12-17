import LeanLab.LanguascoPintzZaccagnini2007.Decomp383a
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
Languasco, Pintz and Zaccagnini, journal page 772, display 2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

/-- The finite odd-prime factors in journal page 772 display 2 are unbounded
over positive even integers, by divergence of the prime reciprocal series. -/
theorem sing_unbounded_even856 (B : ℝ) : ∃ n : ℕ, 1 ≤ n ∧ Even n ∧ B < Sing n := by
  classical
  let C := 2 * LeanLab.ChenExplicit.twinC
  have hC : 0 < C := mul_pos (by norm_num) LeanLab.ChenExplicit.twinC_pos
  let f (p : ℕ) : ℝ := if p.Prime then 1 / p else 0
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, B / C + 1 < ∑ p ∈ s, f p := by
    by_contra! hb
    have hf : 0 ≤ f := fun p => by dsimp [f]; split_ifs <;> positivity
    apply not_summable_one_div_on_primes
    exact (summable_of_sum_le hf hb).congr (fun p => by
      by_cases hp : p.Prime <;> simp [f, Set.indicator, hp])
  let A := s.filter fun p => p.Prime ∧ 2 < p
  let n := 2 * ∏ p ∈ A, p
  have hn : 0 < n := by
    exact Nat.mul_pos (by decide) (Finset.prod_pos fun p hp => (mem_filter.mp hp).2.1.pos)
  have hen : Even n := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  refine ⟨n, hn, hen, ?_⟩
  have hbound : (∑ p ∈ s, f p) ≤ (∑ p ∈ A, 1 / (p : ℝ)) + 1 := by
    rw [← sum_filter_add_sum_filter_not s (fun p => p.Prime ∧ 2 < p) f]
    change (∑ p ∈ A, f p) + _ ≤ _
    refine add_le_add ?_ ?_
    · exact le_of_eq (sum_congr rfl fun p hp => ite_eq_left (mem_filter.mp hp).2.1)
    · calc
        _ ≤ ∑ p ∈ s.filter (fun p => ¬ (p.Prime ∧ 2 < p)), if p = 2 then (1 : ℝ) else 0 := by
          refine sum_le_sum fun p hp => ?_
          by_cases hprime : p.Prime
          · have hle : p ≤ 2 := le_of_not_gt (fun h => (mem_filter.mp hp).2 ⟨hprime, h⟩)
            have hp2 : p = 2 := le_antisymm hle hprime.two_le
            norm_num [f, hp2]
          · have hp2 : p ≠ 2 := by rintro rfl; exact hprime Nat.prime_two
            simp [f, hprime, hp2]
        _ ≤ 1 := by simp only [sum_ite_eq']; split_ifs <;> norm_num
  have hA : A ⊆ n.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    obtain ⟨_, hprime, hp2⟩ := mem_filter.mp hp
    have hdiv : p ∣ n := dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) 2
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hn.ne'⟩, hp2⟩
  have hprod (t : Finset ℕ) :
      1 + ∑ p ∈ t, 1 / (p : ℝ) ≤ ∏ p ∈ t, (1 + 1 / (p : ℝ)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      rw [sum_insert hp, prod_insert hp]
      have h₁ : 0 ≤ 1 / (p : ℝ) := by positivity
      have h₂ : 0 ≤ ∑ x ∈ t, 1 / (x : ℝ) := sum_nonneg fun _ _ => by positivity
      calc
        _ ≤ (1 + 1 / (p : ℝ)) * (1 + ∑ x ∈ t, 1 / (x : ℝ)) := by nlinarith [mul_nonneg h₁ h₂]
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)
  have hcomparison : 1 + ∑ p ∈ A, 1 / (p : ℝ) ≤ H n := by
    refine (hprod A).trans ?_
    unfold H
    refine (prod_le_prod₀ (g := fun p : ℕ => (1 : ℝ) + 1 / ((p : ℝ) - 2))
      (fun _ _ => by positivity) ?_).trans ?_
    · intro p hp
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
      have hratio : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    · refine prod_le_prod_of_subset_of_one_le₀ hA ?_ ?_
      · intro p hp
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
        positivity
      · intro p hp _
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
        have hnp : 0 ≤ 1 / ((p : ℝ) - 2) := by positivity
        linarith
  rw [singular_factorization383 hen hn.ne']
  change B < C * H n
  have hlt : B / C < H n := by linarith [hbound, hcomparison, hs]
  simpa only [mul_comm] using (div_lt_iff₀ hC).mp hlt

end LeanLab.LPZ2007
