import LeanLab.Teravainen2016.EnvelopingFourierSplit

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016

/-- The unrestricted fiber in the local reconstruction includes 77 on the right.
The cutoff on the left is 11. -/
theorem lcm_fiber_above_level :
    1 ∣ envelopingPrimeProduct 5 11 ∧ 77 ∣ envelopingPrimeProduct 5 11 ∧ (1 : ℕ) ∣ 77 ∧
      {δ : ℕ | 1 ≤ δ ∧ δ ≤ ⌊(11 : ℝ)⌋₊ ∧ (Nat.lcm 1 δ : ℝ) ≤ 11 ∧ Nat.lcm 1 δ = 77} ≠
        {x : ℕ | ∃ e : ℕ, e ∣ 1 ∧ (77 / 1) * e = x} := by
  have hp : envelopingPrimeProduct 5 11 = 77 := by
    norm_num [envelopingPrimeProduct, prod_filter, prod_range_succ]
  refine ⟨one_dvd _, hp ▸ dvd_rfl, one_dvd _, ?_⟩
  intro heq
  have h : 77 ∈ {x : ℕ | ∃ e : ℕ, e ∣ 1 ∧ (77 / 1) * e = x} := ⟨1, dvd_rfl, by decide⟩
  rw [← heq] at h
  norm_num at h

/-- At the excluded prime two the density is one and the finite Selberg factor is zero.
The unrestricted y form therefore fails at w zero and d and z both two. -/
theorem y_form_at_two :
    2 ∣ envelopingPrimeProduct 0 2 ∧
    envelopingG 0 2 2 ≠
      (∑ m ∈ (envelopingPrimeProduct 0 2).divisors.filter (fun (m : ℕ) => (2 : ℕ) ∣ m ∧ (m : ℝ) ≤ 2),
        envelopingH 0 m) / envelopingDensity 0 2 := by
  have hp : envelopingPrimeProduct 0 2 = 2 := by norm_num [envelopingPrimeProduct, prod_filter, prod_range_succ]
  have hs : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hp]
  refine ⟨dvd_rfl, ?_⟩
  norm_num [envelopingG, hs, hd, envelopingDensity, envelopingH, envelopingOmega,
    Nat.prime_two.primeFactors, Nat.prime_two.squarefree, filter_insert, filter_singleton]

/-- The divisor identity in the same reconstruction also fails at two. -/
theorem divisor_identity_at_two :
    Squarefree 2 ∧ (∀ p ∈ (2 : ℕ).primeFactors, 0 < p) ∧
      (∑ e ∈ (2 : ℕ).divisors, envelopingH 0 e) ≠ envelopingH 0 2 / envelopingDensity 0 2 := by
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  refine ⟨Nat.prime_two.squarefree, fun p hp => (Nat.prime_of_mem_primeFactors hp).pos, ?_⟩
  norm_num [hd, envelopingH, envelopingDensity, envelopingOmega,
    Nat.prime_two.primeFactors, Nat.prime_two.squarefree]

#print axioms divisor_identity_at_two
#print axioms lcm_fiber_above_level
#print axioms y_form_at_two
end LeanLab.Teravainen2016
