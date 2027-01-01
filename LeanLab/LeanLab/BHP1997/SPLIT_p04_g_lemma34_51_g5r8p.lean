/-
Split of the sealed statement p04_g_lemma34_51_g5r8p.
The display 5.1 estimate for the general displayed convolution coefficient is proved by
Buchstab's identity on J for large x: b is the rough part up to w = exp(log^(9/10) x),
minus the prime part with Y^eps <= p < Y^upperC1 ε, minus the prime part with
w <= p < Y^eps. The identity is one leaf, and each of the three pieces is a display 5.1 leaf.
The assembly theorem below carries the exact target statement and is proved from those leaves
without using the target theorem.
New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the Buchstab decomposition applied term by term to the displayed convolution on J.
Splitting upperRough at w = exp(log^(9/10) x) and at z = Y^eps turns each term of the
convolution into the rough part minus the prime part with z <= p < Y^upperC1 and minus the
prime part with w <= p < z, so that b x k is the rough piece minus the two prime pieces.
One identity, one step of convolution algebra before the three pieces can be estimated
separately. -/
theorem g51split_buchstab_identity {ε : ℝ} (hε : 0 < ε) (a b : ℝ → ℕ → ℝ)
    (hrep : ∀ x : ℝ, 2 ≤ x ^ (11 / 20 + ε) → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε))
    {x : ℝ} (hx : 2 ≤ x ^ (11 / 20 + ε))
    (hw : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (x ^ (11 / 20 + ε)) ^ ε)
    (k : ℕ) (hk : k ∈ rightInterval ε x) :
    b x k =
      (∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
      - (∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
          upperRough (k / n / p : ℕ) (p : ℝ))
      - (∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
          upperRough (k / n / p : ℕ) (p : ℝ)) := by
  sorry

/-- Buchstab's ordered split commutes with the convolution sum. P0069 pages 49 and 50. -/
theorem p04_buchstab_convolution_ordered (S : Finset ℕ) (a : ℕ → ℝ) (k : ℕ)
    {w z y : ℝ} (hwz : w ≤ z) (hzy : z ≤ y) :
    (∑ n ∈ S, a n * upperRough (k / n) y) =
      (∑ n ∈ S, a n * upperRough (k / n) w) -
      (∑ n ∈ S, a n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < y),
        upperRough (k / n / p) (p : ℝ)) -
      (∑ n ∈ S, a n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        upperRough (k / n / p) (p : ℝ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [l34s_buchstab (k / n) hwz hzy]
  ring

/-- LEAF: the rough part of the coefficient, the displayed sum over n with the inner factor
upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))), satisfies display 5.1 with an
exceptional set E whose size is at most C * q^(1/2) * log x ^ (-2A) and with the weighted
horizontal integral estimate outside E. This is the first piece of the Buchstab decomposition
of b on J. The only coefficient hypothesis is the divisor growth bound for a. -/
theorem g51split_f_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the prime part of the coefficient with (x ^ (11 / 20 + ε)) ^ ε <= p <
(x ^ (11 / 20 + ε)) ^ upperC1 ε, the displayed sum over n with the inner prime sum and the
factor upperRough (m / n / p : ℕ) (p : ℝ), satisfies display 5.1 with the exceptional set of the
same shape and its cardinality bound. This is the second piece of the Buchstab decomposition of
b on J, the large-prime alternative. The only coefficient hypothesis is the divisor growth
bound for a. -/
theorem g51split_g_big_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: the prime part of the coefficient with exp(log^(9/10) x) <= p <
(x ^ (11 / 20 + ε)) ^ ε, the displayed sum over n with the inner prime sum and the factor
upperRough (m / n / p : ℕ) (p : ℝ), satisfies display 5.1 with the exceptional set of the same
shape and its cardinality bound. This is the third piece of the Buchstab decomposition of
b on J, the small-prime iteration. The only coefficient hypothesis is the divisor growth
bound for a. -/
theorem g51split_g_small_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- Split assembly of the sealed display 5.1 estimate for the general displayed convolution
coefficient: Buchstab's identity on J for large x, the sum of the two prime pieces satisfies
display 5.1 by the two prime-part leaves, display 5.1 passes to the negative of a sum by the
complement of the exceptional sets, and the rough part combines with that negative by the
addition lemma for display 5.1. The statement is verbatim the sealed statement; the proof uses
only the leaves of this file and helpers with full proofs, never the sealed statement itself. -/
theorem p04_g_lemma34_51_g5r8p_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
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
  have hεc1 : ε ≤ upperC1 ε := by norm_num [upperC1]; linarith
  obtain ⟨Cw, hCw⟩ := l34s_w_le (c := (11 / 20 + ε) * ε) (by positivity)
  have hg := l34s_add (ε := ε)
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
        upperRough (m / n / p : ℕ) (p : ℝ))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / n / p : ℕ) (p : ℝ))
    _ ⟨0, fun _ _ _ _ => rfl⟩
    (g51split_g_big_display_51 h4 h9 hε hε8 a ha)
    (g51split_g_small_display_51 h4 h9 hε hε8 a ha)
  have hng := l34s_neg _ hg
  refine l34s_add
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    _ b ⟨max 4 Cw, fun x hx m hm => ?_⟩ (g51split_f_display_51 h4 h9 hε hε8 a ha) hng
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hY := l34s_two_le hε hx4
  have hw' : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (x ^ (11 / 20 + ε)) ^ ε := by
    rw [← Real.rpow_mul (by linarith)]
    exact hCw x (le_trans (le_max_right _ _) hx)
  have hz : (x ^ (11 / 20 + ε)) ^ ε ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hεc1
  rw [hrep x hY m hm, p04_buchstab_convolution_ordered _ (a x) m hw' hz]
  ring

end LeanLab.BHP1997.DecompC165d
