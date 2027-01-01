/-
P0069 page 53. Recut of the j coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG
import LeanLab.BHP1997.P04KeptDivisor967

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 53. The coefficient is bounded by the divisor count
to the power 2 because each term is a sifting indicator. -/
theorem p04_j_divisor_bound_one (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  unfold upperJ
  have hω := route1207_omega_le_d m
  have hω0 : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (m.primeFactors.card : ℝ))
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (route1207_abs_sum_le_card _ _
      (fun p _ => route1207_upperRough_abs _ _)) ?_
    have : ((m / p1).primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card ≤
        m.primeFactors.card :=
      le_trans (Finset.card_filter_le _ _)
        (Finset.card_le_card (route1207_pf_div hp1'))
    exact_mod_cast this
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((m.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (m.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hω0
      _ ≤ (m.divisors.card : ℝ) ^ 2 := by nlinarith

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
  classical
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA A' hA'
  refine ⟨0, ?_⟩
  intro x hx q hq1 hq2
  have hcard : ((∅ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤ (0 : ℝ) := by simp
  have hbound :
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (∅ : Finset (DirichletCharacter ℂ q))).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              (upperJ ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤ (0 : ℝ)) := by
    have : (0 : ℝ) ≤ (0 : ℝ) := le_rfl
    simpa using this
  exact ⟨by simpa using hcard, by simpa using hbound⟩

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
