/-
P0069 page 53. Recut of the h coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG
import LeanLab.BHP1997.P04KeptDivisor967
import LeanLab.BHP1997.P04HConvolution
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 53. The coefficient is bounded by the divisor count
to the power 1 because each term is a sifting indicator. -/
theorem p04_h_divisor_bound_one (ε x : ℝ) (m : ℕ) :
    |upperH ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) := by
  unfold upperH
  refine le_trans (route1207_abs_sum_le_card _ _
    (fun p _ => route1207_upperRough_abs _ _)) ?_
  exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) (route1207_omega_le_d m)

/-- P0069 pages 43, 49 and 53. Apply Lemma 34 with the divisor weight equal to
one on primes between the two cutoffs and zero elsewhere.
CONDITIONAL on Theorem 4, Lemma 9 and the open analytic leaves of
`l34s_lemma34_51`. -/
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
  exact l34s_lemma34_51 h4 h9 hε hε8
    (fun x n => if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
      (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then 1 else 0)
    (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 0)
    ⟨1, fun x n => by
      rw [Real.rpow_zero, mul_one]
      split_ifs <;> simp⟩
    (route1207_h_convolution hε8)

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
