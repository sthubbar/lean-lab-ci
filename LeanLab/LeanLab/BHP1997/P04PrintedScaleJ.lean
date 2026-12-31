/-
P0069 page 53. Recut of the j coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory


/-- Private helper, k7q2. The sifting indicator takes values in {0, 1}. -/
private theorem upperRough_le_one_k7q2 (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- Private helper, k7q2. The j coefficient is a double sum of nonnegative sifting indicators. -/
private theorem upperJ_nonneg_k7q2 (ε Y : ℝ) (m : ℕ) : 0 ≤ upperJ ε Y m := by
  unfold upperJ
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => upperRough_nonneg _ _

/-- Private helper, k7q2. The j coefficient is bounded by the number of prime factor pairs in the range. -/
private theorem upperJ_le_pair_card_k7q2 (ε Y : ℝ) (m : ℕ) :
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
          Finset.sum_le_sum fun p2 _ => upperRough_le_one_k7q2 _ _
    _ = ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          ((((m / p1 : ℕ).primeFactors.filter
            (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro p1 _
        simp [Finset.sum_const]

/-- Private helper, k7q2. Every prime factor of a nonzero m divides m. -/
private theorem primeFactors_card_le_divisors_card_k7q2 (m : ℕ) :
    m.primeFactors.card ≤ m.divisors.card := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.primeFactors_zero, Nat.divisors_zero]
  · apply Finset.card_le_card
    intro p hp
    simp only [Nat.mem_primeFactors] at hp
    exact Nat.mem_divisors.mpr ⟨hp.2.1, hm⟩

/-- Private helper, k7q2. A filtered set of prime factors of m / p1 injects into the divisors of m. -/
private theorem inner_card_le_divisors_k7q2 (ε x : ℝ) (m p1 : ℕ)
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

/-- Private helper, k7q2. A filtered set of prime factors of m injects into the divisors of m. -/
private theorem outer_card_le_divisors_k7q2 (ε x : ℝ) (m : ℕ) :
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

/-- Private helper, k7q2. The number of prime pairs is at most the square of the divisor count. -/
private theorem pair_count_le_divisors_sq_k7q2 (ε x : ℝ) (m : ℕ) :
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
    exact_mod_cast inner_card_le_divisors_k7q2 ε x m p1 hp1'.1
  have hScard : (S.card : ℝ) ≤ D := by
    rw [hD, hS]
    exact_mod_cast outer_card_le_divisors_k7q2 ε x m
  calc ∑ p1 ∈ S,
        ((((m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (p1 : ℝ))).card : ℕ) : ℝ)
      ≤ ∑ _p1 ∈ S, D := Finset.sum_le_sum hinner
    _ = (S.card : ℝ) * D := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * D := mul_le_mul_of_nonneg_right hScard hDnn
    _ = D ^ (2 : ℝ) := by rw [Real.rpow_two]; ring

/-- LEAF: P0069 page 53. The coefficient is bounded by the divisor count
to the power 2 because each term is a sifting indicator. -/
theorem p04_j_divisor_bound_one (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [abs_of_nonneg (upperJ_nonneg_k7q2 ε (x ^ (11 / 20 + ε)) m)]
  exact le_trans (upperJ_le_pair_card_k7q2 ε (x ^ (11 / 20 + ε)) m)
    (pair_count_le_divisors_sq_k7q2 ε x m)

/-- LEAF: P0069 pages 43 and 49. Lemma 34 applies with the coefficient supported on products of two ordered primes between the cutoffs.
The weighted moment uses the printed prefactor. The exceptional set obeys the page 3 count.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem p04_j_printed_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperJ ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- P0069 page 53. The unchanged j window statement follows from the printed moment and Lemma 29.
CONDITIONAL on `p04_j_printed_51`, `p04_j_divisor_bound_one`, and `p04_nonprincipal_perron_energy`. -/
theorem p04_j_mean_square_printed_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  apply p04_piece_from_printed_51 (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2) hε
  · exact ⟨1, fun x m => by simpa only [one_mul] using p04_j_divisor_bound_one ε x m⟩
  · exact p04_j_printed_51 h4 h9 hε hε8

end LeanLab.BHP1997.DecompC165d
