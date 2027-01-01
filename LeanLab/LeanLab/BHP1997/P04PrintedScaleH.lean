/-
P0069 page 53. Recut of the h coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG
import LeanLab.BHP1997.P04KeptDivisor967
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

/-- LEAF: the h-piece coefficient equals the displayed convolution sum over divisors n of k at most the threshold power of Y, where the weight on n is one exactly when n is a prime in the interval from Y^c1 to Y^c4, which is the identity needed to feed it into the display 5.1 estimate. -/
theorem p04_piece_h_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperH ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if Nat.Prime n ∧
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
            (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
          then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := by linarith
  have hc4 : 0 < upperC4 ε := by unfold upperC4; norm_num at hε8 ⊢; linarith
  have hσ : 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε = 2 * upperC4 ε := by
    unfold upperC4; ring
  have hc4σ : upperC4 ε ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    rw [hσ]; linarith [hc4]
  have hYσ : (x ^ (11 / 20 + ε)) ^ upperC4 ε ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc4σ
  have hfin : (k.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
        (fun n : ℕ => Nat.Prime n ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
          (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
      = k.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) := by
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hdvd, hk0⟩, _hle⟩, hprime, hc1, hc4'⟩
      exact ⟨⟨hprime, hdvd, hk0⟩, hc1, hc4'⟩
    · rintro ⟨⟨hprime, hdvd, hk0⟩, hc1, hc4'⟩
      have hnσ : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
        le_trans (le_of_lt hc4') hYσ
      exact ⟨⟨⟨hdvd, hk0⟩, hnσ⟩, hprime, hc1, hc4'⟩
  unfold upperH
  rw [← hfin, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hP : Nat.Prime n ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
      (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
  · rw [if_pos hP, if_pos hP, one_mul]
  · rw [if_neg hP, if_neg hP, zero_mul]

/-- LEAF: P0069 pages 43 and 49. Lemma 34 applies with the coefficient supported on single primes between the two cutoffs.
The weighted moment uses the printed prefactor. The exceptional set obeys the page 3 count.
CONDITIONAL on Theorem 4, Lemma 9 and the open Lemma 34 estimates
l34s_f_lemma30, l34s_g_big_lemma33 and l34s_g_small_iterate. -/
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
  let a : ℝ → ℕ → ℝ := fun x p =>
    if p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then 1 else 0
  refine l34s_lemma34_51 h4 h9 hε hε8 a
    (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (B := 0) ⟨1, ?_⟩ ?_
  · intro x p
    dsimp [a]
    split_ifs <;> simp
  · intro x hx m hm
    simpa only [a] using p04_piece_h_convolution hε8 x hx m hm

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
