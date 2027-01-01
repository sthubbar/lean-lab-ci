/-
Split of the sealed statement p04_g_printed_51 into three smaller leaves:
the convolution identity for the coefficient of the printed estimate, the divisor
growth bound for that coefficient, and the display 5.1 estimate for a general
coefficient given as the same displayed convolution sum with a divisor bounded factor.
The assembly theorem p04_g_printed_51_split has the exact target statement and is
proved from the three leaves without using the target theorem. New file, no new
definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the coefficient on the right interval equals the displayed convolution sum
with the indicator of n = 1 weighted by the sifting indicator of k divided by n,
the identity needed before applying the display 5.1 estimate. -/
theorem p04_g_upper_convolution_g5r8p {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperG ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if n = 1 then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  unfold rightInterval at hk
  have hkpos : 0 < k := by
    have h := (Finset.mem_Ioc.mp hk).1
    omega
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hkpos
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have he : (0 : ℝ) ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    have hc : (0 : ℝ) ≤ 2 * (1 / 16 - 1 / 10 ^ 5) / 4 := by norm_num
    linarith
  have h1le : (1 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) :=
    Real.one_le_rpow hY1 he
  unfold upperG
  rw [Finset.sum_eq_single 1]
  · simp
  · intro n hn hn1
    simp [hn1]
  · intro h1not
    exfalso
    apply h1not
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd k, hk0⟩, by simpa using h1le⟩

/-- LEAF: the coefficient is the sifting indicator, so its absolute value is at most one
and it satisfies the divisor growth bound with exponent zero and constant one. -/
theorem p04_g_divisor_bound_g5r8p (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperG ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  rw [Real.rpow_zero, mul_one]
  unfold upperG
  rw [abs_of_nonneg (upperRough_nonneg _ _)]
  unfold upperRough
  split_ifs <;> norm_num

/-- LEAF: the display 5.1 estimate for a coefficient given as a displayed convolution sum
with a divisor bounded factor, producing the exceptional family with its cardinality
bound and the weighted horizontal integral estimate for every pair of logarithms. -/
theorem p04_g_lemma34_51_g5r8p (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  sorry

theorem p04_g_printed_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperG ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := p04_g_lemma34_51_g5r8p h4 h9 hε hε8
    (fun _ n => if n = 1 then (1 : ℝ) else 0)
    (fun x m => upperG ε (x ^ (11 / 20 + ε)) m) (B := 0)
    ⟨1, fun x n => by
      rw [Real.rpow_zero, mul_one]
      split_ifs <;> simp⟩
    (p04_g_divisor_bound_g5r8p ε)
    (fun x hx k hk => p04_g_upper_convolution_g5r8p hε8 x hx k hk)
  exact ⟨E, hE⟩

end LeanLab.BHP1997.DecompC165d
