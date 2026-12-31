/-
P0069 page 53. Recut of the h coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Private helper, k7q2. The sifting indicator is decided by a universal check on the
prime factors of `n`, so its value is at most 1. -/
private theorem rough_le_one_p9h2 (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- Private helper, k7q2. The h coefficient is a sum of nonnegative sifting indicators. -/
private theorem upperH_nonneg_p9h2 (ε Y : ℝ) (m : ℕ) : 0 ≤ upperH ε Y m := by
  unfold upperH
  exact Finset.sum_nonneg fun _ _ => upperRough_nonneg _ _

/-- Private helper, k7q2. The h coefficient is bounded by the number of summands,
that is, by the cardinality of the filtered set of large prime factors of `m`. -/
private theorem upperH_le_filter_card_p9h2 (ε Y : ℝ) (m : ℕ) :
    upperH ε Y m ≤ ((m.primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)).card : ℝ) := by
  unfold upperH
  calc ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          upperRough (m / p1 : ℕ) (Y ^ upperC1 ε)
      ≤ ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε), 1 :=
        Finset.sum_le_sum fun p _ => rough_le_one_p9h2 _ _
    _ = ((m.primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)).card : ℝ) := by
        simp [Finset.sum_const]

/-- Private helper, k7q2. Filtering a finset never increases its cardinality. -/
private theorem filter_card_le_p9h2 (m : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (m.primeFactors.filter f).card ≤ m.primeFactors.card :=
  Finset.card_filter_le _ _

/-- Private helper, k7q2. Every prime factor of `m` is a divisor of `m`, so the
prime factors form a subset of the divisors. Hence the cardinalities compare. -/
private theorem primeFactors_card_le_divisors_card_p9h2 (m : ℕ) :
    m.primeFactors.card ≤ m.divisors.card := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.primeFactors_zero, Nat.divisors_zero]
  · apply Finset.card_le_card
    intro p hp
    simp only [Nat.mem_primeFactors] at hp
    exact Nat.mem_divisors.mpr ⟨hp.2.1, hm⟩

/-- LEAF: P0069 page 53. The coefficient is bounded by the divisor count
to the power 1 because each term is a sifting indicator. -/
theorem p04_h_divisor_bound_one (ε x : ℝ) (m : ℕ) :
    |upperH ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) := by
  rw [abs_of_nonneg (upperH_nonneg_p9h2 ε (x ^ (11 / 20 + ε)) m)]
  have h1 := upperH_le_filter_card_p9h2 ε (x ^ (11 / 20 + ε)) m
  have h2 : ((m.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) ≤
      (m.primeFactors.card : ℝ) := by
    exact_mod_cast filter_card_le_p9h2 m
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
  have h3 : (m.primeFactors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast primeFactors_card_le_divisors_card_p9h2 m
  exact le_trans h1 (le_trans h2 h3)

/-- LEAF: P0069 pages 43 and 49. Lemma 34 applies with the coefficient supported on single primes between the two cutoffs.
The weighted moment uses the printed prefactor. The exceptional set obeys the page 3 count.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem p04_h_printed_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperH ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- P0069 page 53. The unchanged h window statement follows from the printed moment and Lemma 29.
CONDITIONAL on `p04_h_printed_51`, `p04_h_divisor_bound_one`, and `p04_nonprincipal_perron_energy`. -/
theorem p04_h_mean_square_printed_split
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
                ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  apply p04_piece_from_printed_51 (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 1) hε
  · exact ⟨1, fun x m => by simpa only [Real.rpow_one, one_mul] using p04_h_divisor_bound_one ε x m⟩
  · exact p04_h_printed_51 h4 h9 hε hε8

end LeanLab.BHP1997.DecompC165d
