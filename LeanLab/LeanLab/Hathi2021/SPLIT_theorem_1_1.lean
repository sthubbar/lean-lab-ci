/-
Split of theorem_1_1 into two leaves: a weighted-count lower bound in the class
4 modulo 8 with twenty-nine powers of two, and the pointwise equivalence between
a positive weighted count and the existence of a representation with at most
twenty-nine powers of two.
-/
import LeanLab.Hathi2021.Statements

open Finset

namespace LeanLab.Hathi2021

/-- LEAF. Analytic lower bound step: for every sufficiently large `n` congruent
to `4` modulo `8`, the weighted count of tuples of four primes and at most
twenty-nine positive powers of two summing to `n` is strictly positive. -/
theorem fourSq_weighted_count_pos_fourMod8_v7q4 :
    ∃ N₀ : ℕ, ∀ n : ℕ, n % 8 = 4 → N₀ ≤ n →
      0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) := by
  sorry

private lemma hathi_term_nonneg_hth9q4 (n j : ℕ)
    (x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1))) :
    0 ≤ (if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) := by
  split_ifs with h
  · refine Finset.prod_nonneg (fun i _ => Real.log_nonneg ?_)
    exact_mod_cast (le_trans (by norm_num) (h.1 i).two_le)
  · exact le_rfl

private lemma hathi_term_pos_iff_hth9q4 (n j : ℕ)
    (x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1))) :
    0 < (if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) ↔
        ((∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val) := by
  by_cases h : ((∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val)
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => Finset.prod_pos (fun i _ => Real.log_pos (by
      exact_mod_cast (h.1 i).one_lt))⟩
  · rw [if_neg h]
    exact ⟨fun hlt => (lt_irrefl 0 hlt).elim, fun hh => (h hh).elim⟩

private lemma le_two_pow_hth9q4 : ∀ ν : ℕ, ν ≤ 2 ^ ν
  | 0 => by norm_num
  | k + 1 => by
      have h := le_two_pow_hth9q4 k
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega

private lemma hathi_weighted_count_pos_iff_hth9q4 (n : ℕ) :
    0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) ↔
      ∃ j, j < 30 ∧ ∃ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
        ((∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val) := by
  classical
  have houter : 0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) ↔
      ∃ j ∈ Finset.range 30, 0 < (∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) := by
    rw [Finset.sum_pos_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg (fun x _ => hathi_term_nonneg_hth9q4 n j x))]
  rw [houter]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hpos⟩
    rw [Finset.sum_pos_iff_of_nonneg (fun x _ => hathi_term_nonneg_hth9q4 n j x)] at hpos
    obtain ⟨x, _, hx⟩ := hpos
    exact ⟨j, hj, x, (hathi_term_pos_iff_hth9q4 n j x).mp hx⟩
  · rintro ⟨j, hj, x, hx⟩
    refine ⟨j, hj, ?_⟩
    rw [Finset.sum_pos_iff_of_nonneg (fun y _ => hathi_term_nonneg_hth9q4 n j y)]
    exact ⟨x, Finset.mem_univ x, (hathi_term_pos_iff_hth9q4 n j x).mpr hx⟩

/-- LEAF. Representation equivalence step: a positive weighted count of tuples
of four primes and at most twenty-nine positive powers of two summing to `n`
is equivalent to `n` being a sum of four prime squares and at most
twenty-nine powers of two. -/
theorem fourSq_weighted_count_pos_iff_v7q4 (n : ℕ) :
    0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) ↔
      FourSqAtMost 29 n := by
  classical
  rw [hathi_weighted_count_pos_iff_hth9q4 n]
  constructor
  · rintro ⟨j, hj, x, hprime, hexp, hsum⟩
    refine ⟨j, by omega, (x.1 0).val, (x.1 1).val, (x.1 2).val, (x.1 3).val,
      hprime 0, hprime 1, hprime 2, hprime 3, fun i => (x.2 i).val, hexp, ?_⟩
    simpa using hsum
  · rintro ⟨j, hj, p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, ν, hν, hn⟩
    have hp1n : p₁ ≤ n := by
      have hsq : p₁ ^ 2 ≤ n := by omega
      have hle : p₁ ≤ p₁ ^ 2 := by
        calc p₁ = p₁ * 1 := (Nat.mul_one p₁).symm
          _ ≤ p₁ * p₁ := Nat.mul_le_mul_left p₁ (le_trans (by norm_num) hp₁.two_le)
          _ = p₁ ^ 2 := (sq p₁).symm
      omega
    have hp2n : p₂ ≤ n := by
      have hsq : p₂ ^ 2 ≤ n := by omega
      have hle : p₂ ≤ p₂ ^ 2 := by
        calc p₂ = p₂ * 1 := (Nat.mul_one p₂).symm
          _ ≤ p₂ * p₂ := Nat.mul_le_mul_left p₂ (le_trans (by norm_num) hp₂.two_le)
          _ = p₂ ^ 2 := (sq p₂).symm
      omega
    have hp3n : p₃ ≤ n := by
      have hsq : p₃ ^ 2 ≤ n := by omega
      have hle : p₃ ≤ p₃ ^ 2 := by
        calc p₃ = p₃ * 1 := (Nat.mul_one p₃).symm
          _ ≤ p₃ * p₃ := Nat.mul_le_mul_left p₃ (le_trans (by norm_num) hp₃.two_le)
          _ = p₃ ^ 2 := (sq p₃).symm
      omega
    have hp4n : p₄ ≤ n := by
      have hsq : p₄ ^ 2 ≤ n := by omega
      have hle : p₄ ≤ p₄ ^ 2 := by
        calc p₄ = p₄ * 1 := (Nat.mul_one p₄).symm
          _ ≤ p₄ * p₄ := Nat.mul_le_mul_left p₄ (le_trans (by norm_num) hp₄.two_le)
          _ = p₄ ^ 2 := (sq p₄).symm
      omega
    have hνn : ∀ i, ν i ≤ n := by
      intro i
      have hle : ν i ≤ 2 ^ ν i := le_two_pow_hth9q4 (ν i)
      have hmem : 2 ^ ν i ≤ ∑ t : Fin j, 2 ^ ν t :=
        Finset.single_le_sum (f := fun t : Fin j => 2 ^ ν t)
          (fun t _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let x1 : Fin 4 → Fin (n + 1) :=
      ![⟨p₁, by omega⟩, ⟨p₂, by omega⟩, ⟨p₃, by omega⟩, ⟨p₄, by omega⟩]
    let x2 : Fin j → Fin (n + 1) := fun i => ⟨ν i, by have := hνn i; omega⟩
    refine ⟨j, by omega, (x1, x2), ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x1, hp₁, hp₂, hp₃, hp₄]
    · intro i
      simp [x2, hν i]
    · simp [x1, x2]
      exact hn

/-- Theorem 1.1 assembled from the two leaf steps. -/
theorem theorem_1_1_split : Theorem11 := by
  obtain ⟨N₀, hN⟩ := fourSq_weighted_count_pos_fourMod8_v7q4
  refine theorem11_of_fourMod8_29 ⟨N₀, fun n h8 hn => ?_⟩
  exact (fourSq_weighted_count_pos_iff_v7q4 n).mp (hN n h8 hn)

end LeanLab.Hathi2021
