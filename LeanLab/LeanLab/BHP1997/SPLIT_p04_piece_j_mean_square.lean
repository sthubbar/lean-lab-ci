/-
Split of the sealed statement p04_piece_j_mean_square into four smaller leaves:
the j-piece divisor bound, the convolution identity for the j-piece, the display 5.1
estimate for a coefficient of that shape, and the non-principal window mean square
estimate for a coefficient with the divisor bound given display 5.1.
The assembly theorem p04_piece_j_mean_square_split has the exact target statement and
is proved from the four leaves without using the target theorem. New file, no new
definition, no existing statement changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P04_upper_slack

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the j-piece coefficient is a sum of at most the square of the divisor count of k terms, each in the interval from zero to one, so its absolute value is at most the square of the divisor count, including the degenerate integer zero. -/
theorem p04_piece_j_divisor_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperJ ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  sorry

/-- LEAF: the j-piece coefficient equals the displayed convolution sum over divisors n of k at most the threshold power of Y, where the weight on n is one exactly when n is the product of two primes p1 p2 with Y^c1 <= p2 < p1 < Y^c4, which is the identity needed to feed it into the display 5.1 estimate. -/
theorem p04_piece_j_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if ∃ p1 p2 : ℕ,
            Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < (p1 : ℝ) ∧
            (p1 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
          then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  sorry

/-- LEAF: the display 5.1 estimate for a general coefficient given as that convolution sum, producing the exceptional family with its cardinality bound and the weighted horizontal integral estimate for every pair of logarithms A and A-prime. -/
theorem p04_piece_j_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hrep : ∀ x : ℝ, 2 ≤ x ^ (11 / 20 + ε) → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the non-principal window mean square estimate for any coefficient with the divisor growth bound and given an exceptional family satisfying the display 5.1 estimate, for every window parameter z in the displayed range. -/
theorem p04_piece_j_lemma29_nonprincipal
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- There are at most `q` Dirichlet characters of level `q`. -/
private lemma p04_piece_j_card_univ_le (q : ℕ) (hq : 1 ≤ q) :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card ≤ q := by
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity (R := ℂ) (n := q)
  rw [Finset.card_univ, h1]
  exact Nat.totient_le q

/-- Wiring step: combines the display 5.1 estimate with the non-principal window mean square estimate into the existential exceptional family and the target-shaped conjunction. PROVED from p04_piece_j_lemma29_nonprincipal. -/
private theorem p04_piece_j_of_51
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (h51 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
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
                (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h51
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := p04_piece_j_lemma29_nonprincipal b hε hb E
    (fun A hA A' hA' => (hE A hA A' hA').imp
      fun C hC x hx q hq hqQ => (hC x hx q hq hqQ).2) A hA
  refine ⟨max (max C1 C2) 3, fun x hx q hq hqQ => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have h1x : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2x : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1M : C1 ≤ max (max C1 C2) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : C2 ≤ max (max C1 C2) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · refine le_trans (hC1 x h1x q hq hqQ).1 ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _)
  · refine le_trans (hC2 x h2x q hq hqQ z hz1 hz2) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M (sq_nonneg _)) hY0) hLA

theorem p04_piece_j_mean_square_split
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
  let a : ℝ → ℕ → ℝ := fun x n =>
    if ∃ p1 p2 : ℕ,
        Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
        (p2 : ℝ) < (p1 : ℝ) ∧
        (p1 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
      then (1 : ℝ) else 0
  exact p04_piece_j_of_51 (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2) hε
    (p04_piece_j_divisor_bound ε)
    (p04_piece_j_display_51 h4 h9 hε hε8 a
      (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 0)
      ⟨1, fun x n => by
        rw [Real.rpow_zero, mul_one]
        dsimp [a]
        split_ifs <;> simp⟩
      (fun x hx k hk => by
        simpa only [a] using p04_piece_j_convolution hε8 x hx k hk))

end LeanLab.BHP1997.DecompC165d
