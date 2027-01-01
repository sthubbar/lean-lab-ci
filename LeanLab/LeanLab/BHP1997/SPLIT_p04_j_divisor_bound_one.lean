/-
Split of the j coefficient window estimate into smaller leaves.
The original statement stays untouched in P04PrintedScaleJ; this file adds the leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleJ

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Private helper. A sifting indicator is at most 1, since the definition takes the
values 0 and 1. Used to bound each term of the double sum by the unit. -/
private theorem upperRough_le_one_split (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- Private helper, r3v8. The j coefficient is a double sum of nonnegative sifting indicators. -/
private theorem upperJ_nonneg_r3v8 (ε Y : ℝ) (m : ℕ) : 0 ≤ upperJ ε Y m := by
  unfold upperJ
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => upperRough_nonneg _ _

/-- Private helper, r3v8. The j coefficient is bounded by the number of prime factor pairs in the range. -/
private theorem upperJ_le_pair_card_r3v8 (ε Y : ℝ) (m : ℕ) :
    upperJ ε Y m ≤
      ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
        ((((m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ) := by
  unfold upperJ
  calc ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
            upperRough (m / p1 / p2 : ℕ) (Y ^ upperC1 ε)
      ≤ ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
              (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)), (1 : ℝ) :=
        Finset.sum_le_sum fun p1 _ =>
          Finset.sum_le_sum fun p2 _ => upperRough_le_one_split _ _
    _ = ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ((((m / p1 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro p1 _
        simp [Finset.sum_const]

/-- Private helper, r3v8. A filtered set of prime factors of m / p1 injects into the divisors of m. -/
private theorem inner_card_le_divisors_r3v8 (ε x : ℝ) (m p1 : ℕ)
    (hp1 : p1 ∈ m.primeFactors) :
    ((m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (p1 : ℝ))).card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.primeFactors_zero] at hp1
    simp at hp1
  have hp1dvd : p1 ∣ m := (Nat.mem_primeFactors.mp hp1).2.1
  apply Finset.card_le_card
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpf := Nat.mem_primeFactors.mp hp'.1
  exact Nat.mem_divisors.mpr
    ⟨hpf.2.1.trans (Nat.div_dvd_of_dvd hp1dvd), hm0⟩

/-- Private helper, r3v8. A filtered set of prime factors of m injects into the divisors of m. -/
private theorem outer_card_le_divisors_r3v8 (ε x : ℝ) (m : ℕ) :
    (m.primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card ≤ m.divisors.card := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.primeFactors_zero, Nat.divisors_zero]
  · apply Finset.card_le_card
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpf := Nat.mem_primeFactors.mp hp'.1
    exact Nat.mem_divisors.mpr ⟨hpf.2.1, hm0⟩

/-- Private helper, r3v8. The number of prime pairs is at most the square of the divisor count. -/
private theorem pair_count_le_divisors_sq_r3v8 (ε x : ℝ) (m : ℕ) :
    ∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
      ((((m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ) ≤
      (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  set S := m.primeFactors.filter
    (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
      (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) with hS
  set D : ℝ := (m.divisors.card : ℝ) with hD
  have hDnn : 0 ≤ D := Nat.cast_nonneg _
  have hinner : ∀ p1 ∈ S,
      ((((m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ) ≤ D := by
    intro p1 hp1
    have hp1' := Finset.mem_filter.mp hp1
    rw [hD]
    exact_mod_cast inner_card_le_divisors_r3v8 ε x m p1 hp1'.1
  have hScard : (S.card : ℝ) ≤ D := by
    rw [hD, hS]
    exact_mod_cast outer_card_le_divisors_r3v8 ε x m
  calc ∑ p1 ∈ S,
        ((((m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ)
      ≤ ∑ _p1 ∈ S, D := Finset.sum_le_sum hinner
    _ = (S.card : ℝ) * D := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * D := mul_le_mul_of_nonneg_right hScard hDnn
    _ = D ^ (2 : ℝ) := by rw [Real.rpow_two]; ring

/-- LEAF: Step 1. Every summand of the double sum is a sifting indicator, and each
sifting indicator is nonnegative, so the whole double sum is nonnegative. This is the
step that removes the absolute value on the left side. -/
theorem p04_j_upperJ_nonneg (ε x : ℝ) (m : ℕ) :
    0 ≤ upperJ ε (x ^ (11 / 20 + ε)) m := by
  exact upperJ_nonneg_r3v8 ε (x ^ (11 / 20 + ε)) m

/-- LEAF: Step 2. Each sifting indicator is at most 1, so the double sum is at most the
number of prime factor pairs in the range, read as a real number. -/
theorem p04_j_upperJ_le_pair_count (ε x : ℝ) (m : ℕ) :
    upperJ ε (x ^ (11 / 20 + ε)) m ≤
      ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        (((m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (p1 : ℝ))).card : ℝ) := by
  exact upperJ_le_pair_card_r3v8 ε (x ^ (11 / 20 + ε)) m

/-- LEAF: Step 3a. The inner sum runs over prime factors of m / p1 lying below p1, and
every such prime factor is a divisor of m / p1. Since p1 divides m, every divisor of
m / p1 is a divisor of m, so the inner count is at most the divisor count of m. -/
theorem p04_j_inner_card_le_divisors (ε x : ℝ) (m p1 : ℕ) (hp1 : p1 ∈ m.primeFactors) :
    ((m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (p1 : ℝ))).card ≤ m.divisors.card := by
  exact inner_card_le_divisors_r3v8 ε x m p1 hp1

/-- LEAF: Step 3b. The outer sum runs over prime factors of m in the cutoff range, and
every prime factor of m is a divisor of m, so the outer count is at most the divisor
count of m. -/
theorem p04_j_outer_card_le_divisors (ε x : ℝ) (m : ℕ) :
    (m.primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card ≤ m.divisors.card := by
  exact outer_card_le_divisors_r3v8 ε x m

/-- LEAF: Step 4. The number of prime factor pairs is the sum over the outer prime
factors of the inner count. Each inner count is at most the divisor count of m and
there are at most the divisor count of m outer terms, so the total is at most the
square of the divisor count of m. -/
theorem p04_j_pair_count_le_divisors_sq (ε x : ℝ) (m : ℕ) :
    ∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
      (((m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (p1 : ℝ))).card : ℝ) ≤
      (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  exact pair_count_le_divisors_sq_r3v8 ε x m

/-- Step 5. Assemble the three estimates: nonnegativity removes the absolute value,
the pair count bounds the double sum from above, and the pair count is at most the
square of the divisor count of m. -/
theorem p04_j_divisor_bound_one_split (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [abs_of_nonneg (p04_j_upperJ_nonneg ε x m)]
  exact le_trans (p04_j_upperJ_le_pair_count ε x m) (p04_j_pair_count_le_divisors_sq ε x m)

end LeanLab.BHP1997.DecompC165d
