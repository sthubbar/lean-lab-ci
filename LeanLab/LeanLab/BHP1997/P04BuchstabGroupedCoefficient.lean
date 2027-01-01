/-
P0069 pages 11 and 50. Divisor growth after grouping an ordered Buchstab prefix.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors

namespace LeanLab.BHP1997.DecompC165d
open Classical Finset

/-- Auxiliary to display 3.1 on P0069 page 11 and the iteration on page 50.
Grouping an ordered prime prefix by its product with the outer index costs
only one divisor factor. The cardinality bound is uniform over the prefix
length, the restrictions on the family, and multipliers of absolute value
at most one. CONDITIONAL on the divisor bound for the outer coefficient. -/
theorem p04_buchstab_grouped_coefficient {k : ℕ} (hk : k ≠ 0)
    (S : Finset (ℕ × List ℕ)) (a : ℕ → ℝ) (b : ℕ × List ℕ → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ n, |a n| ≤ C * (n.divisors.card : ℝ) ^ B)
    (hS : ∀ u ∈ S, u.1 * u.2.prod = k ∧
      u.2.Pairwise (fun p q => q ≤ p) ∧ (∀ p ∈ u.2, p.Prime) ∧ |b u| ≤ 1) :
    |∑ u ∈ S, a u.1 * b u| ≤ C * (k.divisors.card : ℝ) ^ (B + 1) := by
  let τ := (k.divisors.card : ℝ)
  have hτ1 : 1 ≤ τ := by
    have h := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
    change (1 : ℝ) ≤ (k.divisors.card : ℝ)
    exact_mod_cast h
  have hτ0 : 0 < τ := zero_lt_one.trans_le hτ1
  have hmem (u : ℕ × List ℕ) (hu : u ∈ S) : u.1 ∈ k.divisors :=
    Nat.mem_divisors.mpr ⟨⟨u.2.prod, (hS u hu).1.symm⟩, hk⟩
  have hinj : Set.InjOn (Prod.fst : ℕ × List ℕ → ℕ) ↑S := by
    intro u hu v hv h
    have hu0 := Nat.pos_of_mem_divisors (hmem u hu)
    have heq : u.2.prod = v.2.prod := by
      apply Nat.eq_of_mul_eq_mul_left hu0
      change u.1 = v.1 at h
      calc
        _ = k := (hS u hu).1
        _ = v.1 * v.2.prod := (hS v hv).1.symm
        _ = u.1 * v.2.prod := by rw [h]
    have hup := Nat.primeFactorsList_unique heq (hS u hu).2.2.1
    have hvp := Nat.primeFactorsList_unique rfl (hS v hv).2.2.1
    exact Prod.ext h ((hup.trans hvp.symm).eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁) (hS u hu).2.1 (hS v hv).2.1)
  have hcard : (S.card : ℝ) ≤ τ := by
    have hsub : S.image Prod.fst ⊆ k.divisors := by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact hmem u hu
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hc
    change (S.card : ℝ) ≤ (k.divisors.card : ℝ)
    exact_mod_cast hc
  have hterm (u : ℕ × List ℕ) (hu : u ∈ S) : |a u.1 * b u| ≤ C * τ ^ B := by
    have hτu : ((u.1.divisors.card : ℕ) : ℝ) ≤ τ := by
      have h := Finset.card_le_card (Nat.divisors_subset_of_dvd hk (Nat.dvd_of_mem_divisors (hmem u hu)))
      change (u.1.divisors.card : ℝ) ≤ (k.divisors.card : ℝ)
      exact_mod_cast h
    rw [abs_mul]
    calc
      _ ≤ |a u.1| * 1 := mul_le_mul_of_nonneg_left (hS u hu).2.2.2 (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_one]
        exact (ha u.1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hτu hB) hC)
  calc
    _ ≤ ∑ u ∈ S, |a u.1 * b u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ S, C * τ ^ B := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (C * τ ^ B) := by simp
    _ ≤ τ * (C * τ ^ B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      change τ * (C * τ ^ B) = C * τ ^ (B + 1)
      rw [Real.rpow_add hτ0, Real.rpow_one]
      ring

end LeanLab.BHP1997.DecompC165d
