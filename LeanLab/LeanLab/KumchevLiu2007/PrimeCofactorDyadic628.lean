/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34MoebiusOpen
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The prime divisors in one dyadic block between the two cutoffs. -/
noncomputable def cofactorPrimes (z Z M : ℝ) (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧
    (p : ℝ) < Z ∧ p ∣ n)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)

/-- P0088 page 11 display 42 and page 15 display 52. One dyadic block of the
Möbius sum over divisors of the cofactor. -/
noncomputable def cofactorMoebiusWeight (z Z M D : ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ cofactorPrimes z Z M n,
    ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ =>
        ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
      (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)

/-- P0088 page 10 Lemmas 3.1 and 3.2, with a finite set of products.
This is the interval mean square of a weighted quadratic sum. -/
noncomputable def quadraticEnergy (S : Finset ℕ) (H α a b : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in a..b,
    ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      c n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2

/-- P0088 page 7 hypothesis A2.3. The interval mean square of the weighted
quadratic sum with the window of page 2 display 5. -/
noncomputable def cofactorEnergy (Y H α a b : ℝ) (c : ℕ → ℂ) : ℝ :=
  quadraticEnergy (squareWindow Y) H α a b c

/-- P0088 page 11 display 42. Partition the Möbius expansion into dyadic
divisor blocks. The upper bound for n also bounds every cofactor divisor. -/
theorem cofactorWeight_eq_sum_dyadic (z Z M : ℝ) (J n : ℕ) (hn : n < 2 ^ J) :
    (∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) =
      ∑ j ∈ Finset.range J, cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j) n := by
  simp only [cofactorMoebiusWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hp' := hmem.2.1
  have hpn := hmem.2.2.2.2
  have hn0 : 0 < n := by
    have hp2 := hp'.two_le
    have hp_le := Finset.mem_range.mp hmem.1
    omega
  have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp'.pos
  rw [roughWeight_eq_moebius_sum z (n / p) hk]
  refine dyadic_partition _ J _ fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  exact ⟨(Nat.pos_of_dvd_of_pos hdvd hk).ne',
    lt_of_le_of_lt ((Nat.le_of_dvd hk hdvd).trans (Nat.div_le_self _ _)) hn⟩

/-- P0088 page 11 display 42. All relevant natural indices fit in at most
three times log X dyadic blocks. -/
theorem cofactor_dyadic_count {X : ℝ} (hX : 3 ≤ X) :
    ∃ J : ℕ, X < (2 : ℝ) ^ J ∧ (J : ℝ) ≤ 3 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < X)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⌊Real.logb 2 X⌋₊ + 1, ?_, ?_⟩
  · have hfloor : Real.logb 2 X < ((⌊Real.logb 2 X⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hfloor
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h
  · push_cast
    have hfloor := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX1.le)
    have hlog : Real.logb 2 X ≤ 2 * Real.log X := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith [Real.log_two_gt_d9]
    linarith

/-- P0088 page 11 display 42. The square of the number of divisor blocks
costs two powers of log X. -/
theorem cofactorEnergy_of_dyadic {X Y H α a b A C z Z M : ℝ}
    (hX : 3 ≤ X) (hY : Y ≤ X) (hab : a ≤ b) (hC : 0 ≤ C)
    (hblock : ∀ j : ℕ,
      cofactorEnergy Y H α a b (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        C * H ^ 2 / Real.log X ^ (A + 2)) :
    cofactorEnergy Y H α a b (fun n => ∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) ≤
      (9 * C) * H ^ 2 / Real.log X ^ A := by
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hnJ : ∀ n ∈ squareWindow Y, n < 2 ^ J := by
    intro n hn
    have hnY := ((Finset.mem_filter.mp hn).2).2
    have hs : Real.sqrt Y ≤ X := by
      apply (Real.sqrt_le_left (by linarith : 0 ≤ X)).2
      nlinarith
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := hnY.trans (hs.trans_lt hJ)
    exact_mod_cast hn'
  unfold cofactorEnergy quadraticEnergy at hblock ⊢
  have hsum : ∀ t : ℝ, (∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ j ∈ Finset.range J, cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j) n) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cofactorWeight_eq_sum_dyadic z Z M J n (hnJ n (Finset.mem_filter.mp hn).1)]
  simp only [hsum]
  refine (dyadic_mean_square_le (squareWindow Y) J
    (fun j => cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H a b (C * H ^ 2 / Real.log X ^ (A + 2)) hab (fun j _ => hblock j)).trans ?_
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL _
  have hpow : Real.log X ^ (A + 2) = Real.log X ^ A * Real.log X ^ 2 := by
    rw [Real.rpow_add hL, Real.rpow_two]
  rw [hpow]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hsq : (J : ℝ) ^ 2 ≤ 9 * Real.log X ^ 2 := by nlinarith
  calc
    _ ≤ (9 * Real.log X ^ 2) * (C * H ^ 2 / (Real.log X ^ A * Real.log X ^ 2)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (9 * C) * H ^ 2 / Real.log X ^ A := by field_simp

end LeanLab.KumchevLiu2007.BlockSplit628
