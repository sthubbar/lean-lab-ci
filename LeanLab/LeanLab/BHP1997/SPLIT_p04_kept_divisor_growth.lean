/-
SPLIT_p04_kept_divisor_growth. Split of the kept divisor growth bound into smaller leaves.
The split file imports the module that carries the kept window reduction.
-/
import LeanLab.BHP1997.SPLIT_p04_piece_kept_mean_square

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the innermost kept summand is at most one. Each inner term is either the zero branch of the covering test or a sifting indicator with values in the unit interval, so its absolute value is at most one. Used by the kept triple sum estimate leaf. -/
theorem p04_kept_summand_le_one (ε : ℝ) (Y : ℝ) (m : ℕ) (p1 p2 p3 : ℕ) :
    |(if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
            (Real.log p3 / Real.log Y)
        then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0)| ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- LEAF: the kept coefficient is nonnegative. It is a sum of nonnegative indicators, so the absolute value in the goal can be dropped before the counting argument. -/
theorem p04_kept_nonneg (ε : ℝ) (Y : ℝ) (m : ℕ) : 0 ≤ upperKept ε Y m := by
  unfold upperKept
  apply Finset.sum_nonneg
  intro p1 _
  apply Finset.sum_nonneg
  intro p2 _
  apply Finset.sum_nonneg
  intro p3 _
  split_ifs
  · exact upperRough_nonneg _ _
  · exact le_rfl

/-- LEAF: the absolute value of the kept coefficient equals the kept coefficient. This is the identity case of the nonnegativity leaf and is used to rewrite the goal before the counting argument. -/
theorem p04_kept_abs_eq (ε : ℝ) (Y : ℝ) (m : ℕ) :
    |upperKept ε Y m| = upperKept ε Y m := by
  exact abs_of_nonneg (p04_kept_nonneg ε Y m)

private theorem p04_upperRough_le_one_k7q2 (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- LEAF: the kept triple sum is at most the cube of the prime factor count. Each of the three nested sums runs over a prime factor filter, hence has at most the prime factor count as many terms, and every term is at most one by the summand leaf, so the nested sum is at most the cube. -/
theorem p04_kept_le_prime_factor_card_cube (ε : ℝ) (Y : ℝ) (m : ℕ) :
    upperKept ε Y m ≤ ((m.primeFactors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  have e3 : ((m.primeFactors.card : ℕ) : ℝ) ^ (3 : ℝ) =
      ((m.primeFactors.card : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Real.rpow_natCast ((m.primeFactors.card : ℕ) : ℝ) 3
  rw [e3]
  unfold upperKept
  have hK0 : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (Finset.sum_le_sum (g := fun _ => (m.primeFactors.card : ℝ) ^ 2)
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (Finset.sum_le_sum (g := fun _ => (m.primeFactors.card : ℝ))
      (fun p2 hp2 => ?_)) ?_
    · have hp2' := (Finset.mem_filter.mp hp2).1
      refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun p3 _ => ?_)) ?_
      · split_ifs
        · exact p04_upperRough_le_one_k7q2 _ _
        · norm_num
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact_mod_cast Finset.card_le_card
          ((route1207_pf_div hp2').trans (route1207_pf_div hp1'))
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((((m / p1).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ)
          ≤ (m.primeFactors.card : ℝ) := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact_mod_cast Finset.card_le_card (route1207_pf_div hp1')
      calc ((((m / p1).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ)
            * (m.primeFactors.card : ℝ)
          ≤ (m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hc hK0
        _ = (m.primeFactors.card : ℝ) ^ 2 := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((m.primeFactors.filter (fun p : ℕ =>
        Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)).card : ℕ) : ℝ)
        ≤ (m.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc (((m.primeFactors.filter (fun p : ℕ =>
          Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)).card : ℕ) : ℝ)
          * (m.primeFactors.card : ℝ) ^ 2
        ≤ (m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (m.primeFactors.card : ℝ) ^ 3 := by ring

/-- LEAF: prime factors inject into divisors. Every prime factor of m is a divisor of m, so the prime factor set is a subset of the divisor set and its cardinality is smaller or equal. -/
theorem p04_prime_factors_card_le_divisors_card (m : ℕ) :
    m.primeFactors.card ≤ m.divisors.card := by
  by_cases hm : m = 0
  · subst hm
    simp
  · exact Finset.card_le_card (fun p hp =>
      Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hm⟩)

/-- LEAF: the natural cube cast into the reals is monotone. If a and b are natural numbers with a at most b, then the real cube power of the cast of a is at most that of b. -/
theorem p04_natCast_rpow_cube_mono {a b : ℕ} (h : a ≤ b) :
    ((a : ℕ) : ℝ) ^ (3 : ℝ) ≤ ((b : ℕ) : ℝ) ^ (3 : ℝ) := by
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast h) (by norm_num)

/-- Split of the kept divisor growth bound. The kept coefficient is nonnegative, it is at most the cube of the prime factor count, prime factors inject into divisors, and the real cube is monotone in the base natural, so the constant one works. -/
theorem p04_kept_divisor_growth_split (ε : ℝ) : ∃ C : ℝ, ∀ x m, |upperKept ε (x ^ (11 / 20 + ε)) m| ≤ C * ((m.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  refine ⟨1, fun x m => ?_⟩
  rw [p04_kept_abs_eq ε (x ^ (11 / 20 + ε)) m]
  calc upperKept ε (x ^ (11 / 20 + ε)) m
      ≤ ((m.primeFactors.card : ℕ) : ℝ) ^ (3 : ℝ) :=
        p04_kept_le_prime_factor_card_cube ε (x ^ (11 / 20 + ε)) m
    _ ≤ ((m.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) :=
        p04_natCast_rpow_cube_mono (p04_prime_factors_card_le_divisors_card m)
    _ = 1 * ((m.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := (one_mul _).symm

end LeanLab.BHP1997.DecompC165d
