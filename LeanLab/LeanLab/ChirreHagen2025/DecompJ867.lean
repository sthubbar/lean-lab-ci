import LeanLab.ChirreHagen2025.DecompJ818
import LeanLab.ChirreHagen2025.ValueSplit358
import LeanLab.ChirreHagen2025.Statements
import LeanLab.ChirreHagen2025.Additional122

/-!
Decomposition of P0075 Lemma A.1 part 1, pages 13 and 14.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ867

open Real

/-- LEAF. P0075 page 13, sum split at n0 = 26355867. -/
theorem leaf_split_n0 (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∑' p : Nat.Primes, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) =
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 n0),
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) +
    (∑' p : {p : Nat.Primes // n0 < (p : ℕ)},
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
  exact ValueSplit358.leaf_split_n0 n0 hn0

/-- P0075 page 14, bounding the finite sum by the longer prime-index head.
CONDITIONAL on the numerical head bound in DecompJ818. -/
theorem leaf_finite_sum_bound (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 n0),
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) < 1.721381 := by
  apply lt_of_le_of_lt ?_ (DecompJ818.head_sum_bound n0 hn0)
  have hcut := (Nat.le_add_right n0 2).trans (Nat.add_two_le_nth_prime n0)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpL, hpU⟩ := Finset.mem_Icc.mp hpIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpL, hpU.trans hcut⟩, hpPrime⟩
  · intro p hp _
    obtain ⟨hpIcc, _⟩ := Finset.mem_filter.mp hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hpIcc).1
    exact div_nonneg (Real.log_nonneg h1) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h1))

/-- LEAF. P0075 page 13, lower bound for primes greater than n0.
Uses p_n > n log n for n ≥ 1. -/
theorem leaf_prime_lower_bound (p : Nat.Primes) (n0 : ℕ) (hn0 : n0 = 26355867) (hp : n0 < (p : ℕ)) :
    ∃ n : ℕ, n0 < n ∧ (n : ℝ) * Real.log (n : ℝ) < (p : ℝ) := by
  sorry

/-- LEAF. P0075 page 13, bounding the tail sum by an integral. -/
theorem leaf_tail_sum_bound (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∑' p : {p : Nat.Primes // n0 < (p : ℕ)},
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤
    (∫ x in Set.Ioi (n0 : ℝ), Real.log (x * Real.log x) /
      (Real.sqrt (x * Real.log x) * (x * Real.log x - 1))) := by
  sorry

/-- LEAF. P0075 page 14, upper bound for the integral. -/
theorem leaf_integral_bound (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∫ x in Set.Ioi (n0 : ℝ), Real.log (x * Real.log x) /
      (Real.sqrt (x * Real.log x) * (x * Real.log x - 1))) < 0.000104 := by
  exact ValueSplit358.leaf_integral_bound n0 hn0

/-- LEAF. P0075 page 13, summability of the series. -/
theorem leaf_summability_lemma :
    Summable (fun p : Nat.Primes => Real.log (p : ℝ) /
      (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
  exact Summability272.part1_summable

/-- P0075 Lemma A.1 part 1 assembled using the prime index cutoff.
CONDITIONAL on the prime-index head and Rosser input in DecompJ818. -/
theorem lemmaA1_part1_assembled : Additional122.lemmaA1_part1 := by
  exact DecompJ818.lemmaA1_part1_assembled

end LeanLab.ChirreHagen2025.DecompJ867
