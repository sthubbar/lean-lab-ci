/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: the tail of the truncated Euler product in Brun's pure sieve.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4Rough

/-- Bernoulli style lower bound: S^(n+1) + (n+1) x S^n is at most (x+S)^(n+1) for
nonnegative x and S. -/
theorem pow_succ_add_le (x S : ℝ) (hx : 0 ≤ x) (hS : 0 ≤ S) (n : ℕ) :
    S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n ≤ (x + S) ^ (n + 1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h1 : (x + S) * (S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n) ≤ (x + S) ^ (n + 1 + 1) := by
      rw [pow_succ' (x + S) (n + 1)]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : 0 ≤ ((n : ℝ) + 1) * x ^ 2 * S ^ n := by positivity
    have h3 : (x + S) * (S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n) =
        S ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * x * S ^ (n + 1) +
          ((n : ℝ) + 1) * x ^ 2 * S ^ n := by ring
    push_cast
    linarith

/-- The m-th elementary symmetric sum of nonnegative weights times m factorial is at most
the m-th power of their sum; induction on the index set. -/
theorem esymm_mul_factorial_le (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ) :
    ∀ m : ℕ, (∑ t ∈ s.powersetCard m, ∏ p ∈ t, w p) * (m.factorial : ℝ) ≤
      (∑ p ∈ s, w p) ^ m := by
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rcases m with _ | m
    · simp
    · rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
    intro m
    rcases m with _ | m
    · simp
    · have hS : 0 ≤ ∑ p ∈ s, w p := Finset.sum_nonneg (fun p _ => hw p)
      have hdisj : Disjoint (s.powersetCard (m + 1))
          ((s.powersetCard m).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht ht'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
        exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))
      have himg : ∑ t ∈ (s.powersetCard m).image (insert a), ∏ p ∈ t, w p =
          w a * ∑ t ∈ s.powersetCard m, ∏ p ∈ t, w p := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun t ht => ?_)
          have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
          rw [Finset.prod_insert hat]
        · intro t ht u hu htu
          have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
          have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
          have := congrArg (fun v => v.erase a) htu
          simpa [Finset.erase_insert hat, Finset.erase_insert hau] using this
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, himg,
        Finset.sum_insert ha]
      have e1 := ih (m + 1)
      have e2 := ih m
      have hb := pow_succ_add_le (w a) (∑ p ∈ s, w p) (hw a) hS m
      have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have e3 : w a * (∑ t ∈ s.powersetCard m, ∏ p ∈ t, w p) * ((m + 1).factorial : ℝ) ≤
          ((m : ℝ) + 1) * w a * (∑ p ∈ s, w p) ^ m := by
        rw [hfac]
        have : 0 ≤ ((m : ℝ) + 1) * w a := mul_nonneg (by positivity) (hw a)
        nlinarith [mul_le_mul_of_nonneg_left e2 this]
      linarith

/-- Brun's pure sieve, Halberstam and Richert, Sieve Methods, Chapter 2: the m-th
elementary symmetric sum of the reciprocals is at most the m-th power of their sum over m
factorial. Class MEDIUM. PROVED fable-20261129 S4. -/
theorem esymm_inv_le (s : Finset ℕ) (m : ℕ) :
    ∑ t ∈ s.powersetCard m, (∏ p ∈ t, (p : ℝ))⁻¹ ≤
      (∑ p ∈ s, (p : ℝ)⁻¹) ^ m / (m.factorial : ℝ) := by
  have h := esymm_mul_factorial_le (fun p => (p : ℝ)⁻¹) (fun p => by positivity) s m
  rw [le_div_iff₀ (by positivity)]
  simpa [Finset.prod_inv_distrib] using h

/-- Brun's pure sieve, the choice of the truncation order: S^m / m! is at most 2^(-m)
once m is at least 2 e S. Class EASY. PROVED fable-20261129 S4. -/
theorem pow_div_factorial_le (S : ℝ) (hS : 0 ≤ S) (m : ℕ) (hm : 2 * Real.exp 1 * S ≤ m) :
    S ^ m / (m.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have h2 : (m : ℝ) ^ m ≤ Real.exp 1 ^ m * (m.factorial : ℝ) := by
    rw [div_le_iff₀ hf] at h1
    have : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul]; simp
    rwa [this] at h1
  have h3 : (2 * Real.exp 1 * S) ^ m ≤ (m : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hm m
  rw [div_le_iff₀ hf]
  have h4 : (2 * Real.exp 1 * S) ^ m = 2 ^ m * (Real.exp 1 ^ m * S ^ m) := by
    rw [mul_pow, mul_pow]; ring
  have he : (0 : ℝ) < Real.exp 1 ^ m := by positivity
  have h5 : Real.exp 1 ^ m * (2 ^ m * S ^ m) ≤ Real.exp 1 ^ m * (m.factorial : ℝ) := by
    calc Real.exp 1 ^ m * (2 ^ m * S ^ m) = (2 * Real.exp 1 * S) ^ m := by rw [h4]; ring
      _ ≤ (m : ℝ) ^ m := h3
      _ ≤ _ := h2
  have h6 : (2 : ℝ) ^ m * S ^ m ≤ (m.factorial : ℝ) := le_of_mul_le_mul_left h5 he
  have h7 : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  calc S ^ m = (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ m * S ^ m) := by rw [← mul_assoc, h7, one_mul]
    _ ≤ (1 / 2 : ℝ) ^ m * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)

/-- Geometric tail: the sum of 2^(-m) over r < m < N is at most 2^(-r). -/
theorem geom_tail_le (r N : ℕ) :
    ∑ m ∈ Finset.range N, (if r < m then (1 / 2 : ℝ) ^ m else 0) ≤ (1 / 2 : ℝ) ^ r := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range N).filter (fun m => r < m) ⊆
      (Finset.range (N - (r + 1))).image (fun k => r + 1 + k) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_image]
    exact ⟨m - (r + 1), by rw [Finset.mem_range]; omega, by omega⟩
  calc ∑ m ∈ (Finset.range N).filter (fun m => r < m), (1 / 2 : ℝ) ^ m
      ≤ ∑ m ∈ (Finset.range (N - (r + 1))).image (fun k => r + 1 + k), (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (N - (r + 1)), (1 / 2 : ℝ) ^ (r + 1 + k) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        simpa using h
    _ = (1 / 2 : ℝ) ^ (r + 1) * ∑ k ∈ Finset.range (N - (r + 1)), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => pow_add _ _ _)
    _ ≤ (1 / 2 : ℝ) ^ (r + 1) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = (1 / 2 : ℝ) ^ r := by rw [pow_succ]; ring

/-- Brun's pure sieve, Halberstam and Richert, Sieve Methods, Chapter 2: the Moebius
sum over the subsets of s with at most r elements differs from the Euler product of
1 - 1/p over s by at most 2^(-r), once r + 1 is at least 2 e times the sum of the
reciprocals. Class MEDIUM. PROVED fable-20261129 S4. -/
theorem trunc_prod (s : Finset ℕ) (r : ℕ)
    (hr : 2 * Real.exp 1 * (∑ p ∈ s, (p : ℝ)⁻¹) ≤ (r : ℝ) + 1) :
    |(∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹) - ∏ p ∈ s, (1 - (p : ℝ)⁻¹)| ≤
      (1 / 2 : ℝ) ^ r := by
  have hS : 0 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun p _ => by positivity)
  have hprod : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹ := by
    rw [Finset.prod_sub]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.prod_const_one, mul_one, Finset.prod_inv_distrib]
  have hsplit : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹ =
      (∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹) +
      ∑ t ∈ s.powerset.filter (fun t => ¬ t.card ≤ r),
        (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hprod, hsplit, sub_add_cancel_left, abs_neg]
  calc |∑ t ∈ s.powerset.filter (fun t => ¬ t.card ≤ r),
          (-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹|
      ≤ ∑ t ∈ s.powerset.filter (fun t => ¬ t.card ≤ r),
          |(-1 : ℝ) ^ t.card * (∏ p ∈ t, (p : ℝ))⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ s.powerset.filter (fun t => ¬ t.card ≤ r), (∏ p ∈ t, (p : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (inv_nonneg.mpr (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)))
    _ = ∑ t ∈ s.powerset, (if ¬ t.card ≤ r then (∏ p ∈ t, (p : ℝ))⁻¹ else 0) := by
        rw [Finset.sum_filter]
    _ = ∑ m ∈ Finset.range (s.card + 1), ∑ t ∈ s.powersetCard m,
          (if ¬ t.card ≤ r then (∏ p ∈ t, (p : ℝ))⁻¹ else 0) := Finset.sum_powerset _ _
    _ ≤ ∑ m ∈ Finset.range (s.card + 1), (if r < m then (1 / 2 : ℝ) ^ m else 0) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        by_cases hm : r < m
        · simp only [hm, ite_true]
          have hcongr : ∑ t ∈ s.powersetCard m,
              (if ¬ t.card ≤ r then (∏ p ∈ t, (p : ℝ))⁻¹ else 0) =
              ∑ t ∈ s.powersetCard m, (∏ p ∈ t, (p : ℝ))⁻¹ := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have h : ¬ t.card ≤ r := by rw [(Finset.mem_powersetCard.mp ht).2]; omega
            simp [h]
          rw [hcongr]
          refine (esymm_inv_le s m).trans (pow_div_factorial_le _ hS m ?_)
          have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hm
          linarith
        · simp only [hm, ite_false]
          refine le_of_eq (Finset.sum_eq_zero (fun t ht => ?_))
          have h : t.card ≤ r := by rw [(Finset.mem_powersetCard.mp ht).2]; omega
          simp [h]
    _ ≤ (1 / 2 : ℝ) ^ r := geom_tail_le r _

end LeanLab.BHP1997.S4Rough
