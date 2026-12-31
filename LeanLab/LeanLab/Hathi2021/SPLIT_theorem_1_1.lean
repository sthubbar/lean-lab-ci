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
  let valid (j : ℕ) (x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1))) : Prop :=
    (∀ i, (x.1 i).val.Prime) ∧ (∀ i, 1 ≤ (x.2 i).val) ∧
      n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
        (x.1 3).val ^ 2 + ∑ i, 2 ^ (x.2 i).val
  let weight (j : ℕ) (x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1))) : ℝ :=
    if valid j x then ∏ i, Real.log ((x.1 i).val : ℝ) else 0
  have hweight {j} (x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1))) :
      0 < weight j x ↔ valid j x := by
    by_cases hx : valid j x
    · refine ⟨fun _ => hx, fun _ => ?_⟩
      simp only [weight, ite_eq_left hx]
      apply Finset.prod_pos
      intro i _
      exact Real.log_pos (by exact_mod_cast (hx.1 i).one_lt)
    · simp [weight, hx]
  have hnonneg (j) (x) : 0 ≤ weight j x := by
    by_cases hx : valid j x
    · exact ((hweight x).mpr hx).le
    · simp [weight, hx]
  change 0 < (∑ j ∈ Finset.range 30, ∑ x, weight j x) ↔ FourSqAtMost 29 n
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => Finset.sum_nonneg (fun x _ => hnonneg j x))]
  simp_rw [Finset.sum_pos_iff_of_nonneg (fun x _ => hnonneg _ x), Finset.mem_univ,
    true_and, hweight]
  constructor
  · rintro ⟨j, hj, x, hp, hν, heq⟩
    exact ⟨j, by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj,
      (x.1 0).val, (x.1 1).val, (x.1 2).val, (x.1 3).val,
      hp 0, hp 1, hp 2, hp 3, fun i => (x.2 i).val, hν, heq⟩
  · rintro ⟨j, hj, p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, ν, hν, heq⟩
    have h₁ : p₁ < n + 1 := by have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p₁; omega
    have h₂ : p₂ < n + 1 := by have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p₂; omega
    have h₃ : p₃ < n + 1 := by have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p₃; omega
    have h₄ : p₄ < n + 1 := by have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p₄; omega
    have hνbound (i : Fin j) : ν i < n + 1 := by
      have hterm : 2 ^ ν i ≤ ∑ k : Fin j, 2 ^ ν k :=
        Finset.single_le_sum (f := fun k : Fin j => 2 ^ ν k)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
      have := Nat.lt_two_pow_self (n := ν i)
      omega
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      ⟨![⟨p₁, h₁⟩, ⟨p₂, h₂⟩, ⟨p₃, h₃⟩, ⟨p₄, h₄⟩], fun i => ⟨ν i, hνbound i⟩⟩,
      ?_, hν, heq⟩
    intro i
    fin_cases i
    · exact hp₁
    · exact hp₂
    · exact hp₃
    · exact hp₄

#print axioms fourSq_weighted_count_pos_iff_v7q4

/-- Theorem 1.1 assembled from the two leaf steps. -/
theorem theorem_1_1_split : Theorem11 := by
  obtain ⟨N₀, hN⟩ := fourSq_weighted_count_pos_fourMod8_v7q4
  refine theorem11_of_fourMod8_29 ⟨N₀, fun n h8 hn => ?_⟩
  exact (fourSq_weighted_count_pos_iff_v7q4 n).mp (hN n h8 hn)

end LeanLab.Hathi2021
