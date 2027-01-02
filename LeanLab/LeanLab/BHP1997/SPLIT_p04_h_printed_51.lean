/-
Split of the sealed statement p04_h_printed_51 into four smaller leaves:
the convolution identity for the h coefficient, the divisor growth bound for the
prime indicator coefficient, the divisor growth bound for the h coefficient and
the display 5.1 estimate for a general coefficient given as a displayed
convolution sum with divisor bounded factors.
The assembly theorem p04_h_printed_51_split has the exact target statement and is
proved from the four leaves without using the target theorem. New file, no new
definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleH

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the h coefficient on the right interval equals the displayed convolution
sum over divisors of k below the cutoff, with the prime indicator coefficient and
the sifting indicator of k divided by n, the identity needed before applying the
display 5.1 estimate. -/
theorem p04_h_upper_convolution_j7m3x {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperH ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
            (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hc : upperC4 ε ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    unfold upperC4
    norm_num at hε8 ⊢
    linarith
  have hpow : (x ^ (11 / 20 + ε)) ^ upperC4 ε ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  unfold upperH
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩
    exact ⟨⟨⟨hpk, hk0'⟩, le_trans hhi.le hpow⟩, hpp, hlo, hhi⟩
  · rintro ⟨⟨⟨hpk, hk0'⟩, _⟩, hpp, hlo, hhi⟩
    exact ⟨⟨hpp, hpk, hk0'⟩, hlo, hhi⟩

/-- LEAF: the prime indicator coefficient of the convolution identity takes values
zero or one, so its absolute value is at most one and it satisfies the divisor
growth bound with exponent zero and constant one. -/
theorem p04_h_indicator_bound_j7m3x {ε : ℝ} (x : ℝ) (n : ℕ) :
    |(if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
        (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0)| ≤
      (1 : ℝ) * ((n.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  rw [Real.rpow_zero, mul_one]
  split_ifs
  · norm_num
  · norm_num

/-- LEAF: the h coefficient is a sum over filtered prime factors each bounded by one,
so its absolute value is bounded by the divisor count with exponent one and
constant one. -/
theorem p04_h_divisor_bound_j7m3x (ε : ℝ) (x : ℝ) (m : ℕ) :
    |upperH ε (x ^ (11 / 20 + ε)) m| ≤
      (1 : ℝ) * ((m.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one, one_mul]
  exact p04_h_divisor_bound_one ε x m

/-- LEAF: the display 5.1 estimate for a coefficient given as a displayed
convolution sum with divisor bounded factors, producing the exceptional family
with its cardinality bound and the weighted horizontal integral estimate for
every pair of logarithms. -/
theorem p04_h_lemma34_51_j7m3x (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {Ba Bb : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ Ba)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ Bb)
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

/-- The h window moment bound reassembled from the four leaves: the representation of
the h coefficient as a convolution, the two divisor growth bounds and the display 5.1
estimate for the general convolution coefficient. -/
theorem p04_h_printed_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  obtain ⟨E, hE⟩ := p04_h_lemma34_51_j7m3x h4 h9 hε hε8
    (fun x n => if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
        (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0)
    (fun x m => upperH ε (x ^ (11 / 20 + ε)) m) (Ba := 0) (Bb := 1)
    ⟨1, fun x n => p04_h_indicator_bound_j7m3x x n⟩
    ⟨1, fun x k => p04_h_divisor_bound_j7m3x ε x k⟩
    (fun x hx k hk => p04_h_upper_convolution_j7m3x hε8 x hx k hk)
  exact ⟨E, hE⟩

end LeanLab.BHP1997.DecompC165d
