/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: Brun's pure sieve for a weighted sum, the Bonferroni inequality.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4Rough

/-- Truncated alternating sum over subsets grouped by cardinality: the sum of (-1)^|t| over
the subsets t of u with at most r elements is the truncated alternating binomial sum. -/
theorem sum_powerset_trunc (u : Finset ℕ) (r : ℕ) :
    ∑ t ∈ u.powerset.filter (fun t => t.card ≤ r), (-1 : ℤ) ^ t.card =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (u.card.choose j : ℤ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      exact Finset.mem_range.2 (by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r := by have := Finset.mem_range.1 hj; omega
  have hset : (u.powerset.filter (fun t => t.card ≤ r)).filter (fun t => t.card = j) =
      u.powersetCard j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hset, Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_powersetCard.1 ht).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Bonferroni inequality in integer form: the indicator of u being empty differs from the
alternating sum over subsets of u with at most r elements by at most the number of subsets
of u with r + 1 elements. -/
theorem bonferroni_int (u : Finset ℕ) (r : ℕ) :
    |(if u = ∅ then (1 : ℤ) else 0) -
        ∑ t ∈ u.powerset.filter (fun t => t.card ≤ r), (-1 : ℤ) ^ t.card| ≤
      ((u.powersetCard (r + 1)).card : ℤ) := by
  rw [sum_powerset_trunc, Finset.card_powersetCard]
  rcases Nat.eq_zero_or_pos u.card with h0 | hpos
  · have hu : u = ∅ := Finset.card_eq_zero.1 h0
    subst hu
    rw [Finset.sum_range_succ']
    simp
  · have hu : u ≠ ∅ := by
      intro h; rw [h] at hpos; simp at hpos
    obtain ⟨m, hm⟩ : ∃ m, u.card = m + 1 := ⟨u.card - 1, by omega⟩
    rw [if_neg hu, hm, Int.alternating_sum_range_choose_eq_choose, zero_sub, abs_neg, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.choose_succ_succ]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    have : (0 : ℤ) ≤ (m.choose (r + 1) : ℤ) := by positivity
    linarith

/-- For a set t of primes, the product of t divides k exactly when every element of t does. -/
theorem prod_dvd_iff_forall (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) (k : ℕ) :
    (∏ p ∈ t, p) ∣ k ↔ ∀ p ∈ t, p ∣ k :=
  ⟨fun h p hp => dvd_trans (Finset.dvd_prod_of_mem _ hp) h,
    fun h => Finset.prod_primes_dvd k (fun p hp => (ht p hp).prime) h⟩

/-- Bonferroni inequality for one integer k and a set s of primes, the pointwise form of
Brun's pure sieve. -/
theorem bonferroni_point (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k r : ℕ) :
    |(if ∀ p ∈ s, ¬ p ∣ k then (1 : ℤ) else 0) -
        ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (if (∏ p ∈ t, p) ∣ k then (-1 : ℤ) ^ t.card else 0)| ≤
      ∑ t ∈ s.powersetCard (r + 1), (if (∏ p ∈ t, p) ∣ k then (1 : ℤ) else 0) := by
  have hiff : ∀ t, t ⊆ s → ((∏ p ∈ t, p) ∣ k ↔ t ⊆ s.filter (fun p => p ∣ k)) := by
    intro t hts
    rw [prod_dvd_iff_forall t (fun p hp => hs p (hts hp)) k]
    constructor
    · intro h p hp; exact Finset.mem_filter.2 ⟨hts hp, h p hp⟩
    · intro h p hp; exact (Finset.mem_filter.1 (h hp)).2
  have h1 : (s.powerset.filter (fun t => t.card ≤ r)).filter (fun t => (∏ p ∈ t, p) ∣ k) =
      (s.filter (fun p => p ∣ k)).powerset.filter (fun t => t.card ≤ r) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨(hiff t a).1 c, b⟩
    · rintro ⟨a, b⟩
      have hts : t ⊆ s := a.trans (Finset.filter_subset _ _)
      exact ⟨⟨hts, b⟩, (hiff t hts).2 a⟩
  have h2 : (s.powersetCard (r + 1)).filter (fun t => (∏ p ∈ t, p) ∣ k) =
      (s.filter (fun p => p ∣ k)).powersetCard (r + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨(hiff t a).1 c, b⟩
    · rintro ⟨a, b⟩
      have hts : t ⊆ s := a.trans (Finset.filter_subset _ _)
      exact ⟨⟨hts, b⟩, (hiff t hts).2 a⟩
  have h3 : (∀ p ∈ s, ¬ p ∣ k) ↔ s.filter (fun p => p ∣ k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
  rw [← Finset.sum_filter, ← Finset.sum_filter, h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [h3]
  exact bonferroni_int _ r

/-- Brun's pure sieve, Halberstam and Richert, Sieve Methods, Chapter 2, the Bonferroni
truncation of the Legendre identity, for the counterexample to P0069 Theorem 2 page 3: for a
finite set s of primes and a weight f of norm at most 1, the sum of f over the k in K with no
prime factor in s differs from the Moebius sum truncated at r prime factors by at most the
number of pairs k, t with t a set of r + 1 primes of s whose product divides k.
Class MEDIUM. PROVED fable-20261129 S4. -/
theorem brun_sum (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (K : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ k, ‖f k‖ ≤ 1) (r : ℕ) :
    ‖(∑ k ∈ K, (if ∀ p ∈ s, ¬ p ∣ k then f k else 0)) -
        ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (-1 : ℂ) ^ t.card * ∑ k ∈ K.filter (fun k => (∏ p ∈ t, p) ∣ k), f k‖ ≤
      ∑ t ∈ s.powersetCard (r + 1),
        ((K.filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) := by
  have hL : (∑ k ∈ K, (if ∀ p ∈ s, ¬ p ∣ k then f k else 0)) -
        ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (-1 : ℂ) ^ t.card * ∑ k ∈ K.filter (fun k => (∏ p ∈ t, p) ∣ k), f k =
      ∑ k ∈ K, f k * (((if ∀ p ∈ s, ¬ p ∣ k then (1 : ℤ) else 0) -
        ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (if (∏ p ∈ t, p) ∣ k then (-1 : ℤ) ^ t.card else 0) : ℤ) : ℂ) := by
    have hB : ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (-1 : ℂ) ^ t.card * ∑ k ∈ K.filter (fun k => (∏ p ∈ t, p) ∣ k), f k =
        ∑ k ∈ K, ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          f k * (if (∏ p ∈ t, p) ∣ k then (-1 : ℂ) ^ t.card else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    split_ifs <;> simp
  have hR : ∑ t ∈ s.powersetCard (r + 1),
        ((K.filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) =
      ∑ k ∈ K, ((∑ t ∈ s.powersetCard (r + 1),
        (if (∏ p ∈ t, p) ∣ k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hL, hR]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  have h1 := bonferroni_point s hs k r
  have h2 : (|((if ∀ p ∈ s, ¬ p ∣ k then (1 : ℤ) else 0) -
        ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
          (if (∏ p ∈ t, p) ∣ k then (-1 : ℤ) ^ t.card else 0) : ℤ)| : ℝ) ≤
      ((∑ t ∈ s.powersetCard (r + 1), (if (∏ p ∈ t, p) ∣ k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
    exact_mod_cast h1
  calc ‖f k‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h2

end LeanLab.BHP1997.S4Rough
