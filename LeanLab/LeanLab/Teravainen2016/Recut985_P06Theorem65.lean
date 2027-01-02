/-
Teräväinen, arXiv:1611.08585v2, pages 23 to 29.
The upper switching estimate is divided into finite switching, linear sifting,
the convolution cut, evaluation of the model sum and error absorption.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Recut981_P06Theorem65

open Finset Filter
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- The set of switching scales in display 6.3, inside the range of Hypothesis 6.4. -/
noncomputable def switchingScales985 (K b : ℤ) (X : ℕ) (σ : ℝ) : Finset ℕ :=
  (linArcScales K b X 1).filter fun ℓ =>
    ∃ p m : ℕ, p.Prime ∧ p % 4 = 3 ∧ 3 < p ∧
      (X : ℝ) ^ (1 / σ) ≤ p ∧ 0 < m ∧
      (∀ q ∈ m.primeFactors, q % 4 = 1) ∧ Nat.Coprime m (K.natAbs / Int.gcd (b - 1) K) ∧
      p ^ 2 * m ≤ 3 * K.natAbs * X ∧ ℓ = Int.gcd (b - 1) K * p * m

/-- Sifting primes for the switched sequence at the linear cutoff of display 6.6. -/
noncomputable def switchingPrimes985 (K : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (range ⌈(X : ℝ) ^ ((1 : ℝ) / 5)⌉₊).filter
    fun p => p.Prime ∧ 2 < p ∧ Nat.Coprime p (K.natAbs * ℓ)

/-- Indices remaining after sifting the switched sequence at the linear cutoff. -/
noncomputable def switchingSifted985 (K b : ℤ) (X ℓ : ℕ) : Finset ℕ :=
  (linArcPrimeIndices K b X ℓ 1).filter fun n =>
    ∀ p ∈ switchingPrimes985 K X ℓ, ¬ (p : ℤ) ∣ K * (n : ℤ) + b

/-- The model mass before multiplication by the linear sieve function in display 6.6. -/
noncomputable def switchingModel985 (K b : ℤ) (X : ℕ) (L : Finset ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ L,
    (∏ p ∈ switchingPrimes985 K X ℓ, (1 - 1 / ((p : ℝ) - 1))) *
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) *
      (∑ n ∈ win X, ω n / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ)))

/-- The linear discrepancy of Hypothesis 6.4 evaluated on a scale weight. -/
noncomputable def switchingError985 (K b : ℤ) (X : ℕ) (ρ : ℝ)
    (u : ℕ → ℂ) (g : ℕ → ℂ) : ℝ :=
  ∑ d ∈ linArcModuli K X ρ, ‖discLin K b X u g d‖

/-- The class one multiplicative weight entering display 6.10 before the local correction. -/
noncomputable def switchingClassOneWeight985 (m : ℕ) : ℝ :=
  if 0 < m ∧ (∀ p ∈ m.primeFactors, p % 4 = 1) then
    ∏ p ∈ m.primeFactors, (1 - 1 / ((p : ℝ) - 1))⁻¹
  else 0

/-- The constant A divided by C sub four comma one in the mean value on page 28. -/
noncomputable def switchingClassOneConstant985 : ℝ :=
  (Real.sqrt (∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / (p : ℝ) ^ 2 else 1) /
    (2 * Real.sqrt 2)) /
    (∏' p : ℕ, if p.Prime ∧ p % 4 = 1 then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)

/-- The switched local factor in display 6.11 after cancelling the class one factors in f. -/
noncomputable def switchingLocal985 (K b : ℤ) : ℝ :=
  let δ := Int.gcd (b - 1) K
  let Q := K.natAbs / δ
  (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3), (1 - 1 / ((p : ℝ) - 1))⁻¹) *
    (∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q),
      (1 - 1 / (p : ℝ))⁻¹)

/-- LEAF: MEDIUM. Teräväinen, pages 23 to 24, display 6.3.
The least class three prime of a predecessor in the loss gives a switched term.
Amenability fixes the powers of two and three, and parity leaves exactly two
class three factors exceeding three at large scales. -/
theorem leaf_985_switching_geometry (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
          sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        ∑ ℓ ∈ switchingScales985 K b X σ, ∑ n ∈ switchingSifted985 K b X ℓ, ω n := by
  sorry

/-- LEAF: HARD. CONDITIONAL on the cited linear sieve.
Teräväinen, pages 25 to 27, displays 6.6 and 6.8.
John Friedlander and Henryk Iwaniec, Opera de cribro, AMS Colloquium Publications 57, 2010,
Theorems 11.12 and 11.13, pages 206 to 207. https://doi.org/10.1090/coll/057
Take dimension one and beta two. Sum the signed remainder with the common
linear weights before taking the absolute values over moduli. -/
theorem leaf_985_linear_sieve (ρ τ : ℝ) (hρlo : 1 / 3 < ρ) (hρhi : ρ < 1 / 2)
    (hτ : 0 < τ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K →
      ∀ L : Finset ℕ, L ⊆ linArcScales K b X 1 →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X L ω +
        switchingError985 K b X ρ (fun n => (ω n : ℂ)) (fun ℓ => if ℓ ∈ L then 1 else 0) := by
  sorry

/-- LEAF: MEDIUM. Teräväinen, page 26, the separation following display 6.8.
Separate the integer comparison between the square of the prime and the
floor of three times the modulus times the scale divided by the cofactor.
At each bit, average characters over the equal higher digits, and include
the equality case. This gives an exact expansion with logarithmic total
coefficient mass. Put delta into the second variable, including when the
cofactor is one. -/
theorem leaf_985_convolution_cut (σ : ℝ) (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∃ (J : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
        (∀ j ∈ J, ConvType X σ (g j)) ∧
        (∑ j ∈ J, ‖c j‖) ≤ B * Real.log X ∧
        ∀ ℓ ∈ linArcScales K b X 1,
          (if ℓ ∈ switchingScales985 K b X σ then (1 : ℂ) else 0) =
            ∑ j ∈ J, c j * g j ℓ := by
  sorry

/-- LEAF: EASY. Teräväinen, page 26, the discrepancy estimate after display 6.8.
The modulus sum of norms is subadditive and each separated test is
covered by Hypothesis 6.4. -/
theorem leaf_985_discrepancy_transfer {K b : ℤ} {X : ℕ} {ρ σ E : ℝ}
    {u g₀ : ℕ → ℂ} {J : Finset ℕ} {c : ℕ → ℂ} {g : ℕ → ℕ → ℂ}
    (hExpand : ∀ ℓ ∈ linArcScales K b X 1, g₀ ℓ = ∑ j ∈ J, c j * g j ℓ)
    (hConv : ∀ j ∈ J, ConvType X σ (g j))
    (hLin : ∀ f : ℕ → ℂ, ConvType X σ f → HypLin K b X u ρ f E) :
    switchingError985 K b X ρ u g₀ ≤ (∑ j ∈ J, ‖c j‖) * E := by
  have hDistribute (d : ℕ) :
      discLin K b X u g₀ d = ∑ j ∈ J, c j * discLin K b X u (g j) d := by
    change (∑ ℓ ∈ linArcScales K b X d, g₀ ℓ * brLin K b X u ℓ d) =
      ∑ j ∈ J, c j * ∑ ℓ ∈ linArcScales K b X d, g j ℓ * brLin K b X u ℓ d
    calc
      _ = ∑ ℓ ∈ linArcScales K b X d, ∑ j ∈ J, (c j * g j ℓ) * brLin K b X u ℓ d := by
        apply sum_congr rfl
        intro ℓ hℓ
        obtain ⟨hRange, hGcd, _⟩ := mem_filter.mp hℓ
        have hℓ₁ : ℓ ∈ linArcScales K b X 1 := mem_filter.mpr ⟨hRange, hGcd, by simp⟩
        rw [hExpand ℓ hℓ₁, sum_mul]
      _ = _ := by rw [sum_comm]; simp only [mul_assoc, ← mul_sum]
  calc
    switchingError985 K b X ρ u g₀ ≤
        ∑ d ∈ linArcModuli K X ρ, ∑ j ∈ J, ‖c j‖ * ‖discLin K b X u (g j) d‖ := by
      unfold switchingError985
      apply sum_le_sum
      intro d _
      rw [hDistribute]
      simpa only [norm_mul] using
        norm_sum_le J (fun j => c j * discLin K b X u (g j) d)
    _ = ∑ j ∈ J, ‖c j‖ * switchingError985 K b X ρ u (g j) := by
      rw [sum_comm]
      simp only [switchingError985, mul_sum]
    _ ≤ ∑ j ∈ J, ‖c j‖ * E := by
      exact sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hLin (g j) (hConv j hj)) (norm_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

/-- LEAF: HARD. CONDITIONAL on the cited mean value.
Jie Wu, Primes of the form p = 1 + m² + n² in short intervals, Proceedings of the American
Mathematical Society 126, 1998, pages 1 to 8, Lemma 3.
https://doi.org/10.1090/S0002-9939-98-04414-1
Kaisa Matomäki, Prime numbers of the form p = m² + n² + 1 in short intervals,
Acta Arithmetica 128, 2007, pages 193 to 200, Lemma 4 on page 195 gives the quantitative form. https://doi.org/10.4064/aa128-2-9
Teräväinen uses the leading term on page 28 after display 6.10. -/
theorem leaf_985_wu_mean :
    ∃ B x₀ : ℝ, 0 ≤ B ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |(∑ m ∈ Icc 1 ⌊x⌋₊, switchingClassOneWeight985 m) -
        switchingClassOneConstant985 * x / Real.sqrt (Real.log x)| ≤
        B * x / (Real.log x * Real.sqrt (Real.log x)) := by
  sorry

/-- LEAF: MEDIUM. Teräväinen, pages 28 to 29, display 6.12.
The primes dividing the modulus that are absent from its quotient by delta
are all in class one. The totient product then gives the shared local factor. -/
theorem leaf_985_local_identity {K b : ℤ} (hAmen : Amenable K b) :
    switchingLocal985 K b = sieve65Local K := by
  let δ := Int.gcd (b - 1) K
  let Q := K.natAbs / δ
  let P := K.natAbs.primeFactors
  let f (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hKnat : 0 < K.natAbs := by omega
  have hKcast : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKr : (K.natAbs : ℝ) = K := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKcast
  have hδK : δ ∣ K.natAbs := Nat.gcd_dvd_right _ _
  have hδQ : δ * Q = K.natAbs := Nat.mul_div_cancel' hδK
  have hδ0 : δ ≠ 0 := by
    intro h
    simp only [h, zero_mul] at hδQ
    omega
  have hQ0 : Q ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hδQ
    omega
  have hδb : (δ : ℤ) ∣ b - 1 := Int.gcd_dvd_left _ _
  have hTransfer {p e : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q)
      (hpK : (p : ℤ) ^ e ∣ K) : (p : ℤ) ^ e ∣ b - 1 := by
    have hpNat : p ^ e ∣ δ * Q := by
      rw [hδQ]
      exact Int.natCast_dvd.mp (by exact_mod_cast hpK)
    have hpδ : p ^ e ∣ δ :=
      (hp.coprime_pow_of_not_dvd hpQ).symm.dvd_of_dvd_mul_right hpNat
    exact (show (p : ℤ) ^ e ∣ (δ : ℤ) by exact_mod_cast hpδ).trans hδb
  obtain ⟨j, t, a, hb, ha, hPows⟩ := hAmen.2.2.2.2
  have h2 : 2 ∣ Q := by
    by_contra h
    have hTwoK : (2 : ℤ) ^ (j + 1) ∣ K :=
      ((pow_dvd_pow (2 : ℤ) (by omega : j + 1 ≤ j + 2)).trans
        (dvd_mul_right _ _)).trans hPows
    have hV : ¬ (2 : ℤ) ∣ 3 ^ (2 * t) * (4 * a + 1) := by
      have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      intro hEven
      rcases hp.dvd_mul.mp hEven with hPow | hCore
      · have := hp.dvd_of_dvd_pow hPow
        norm_num at this
      · omega
    have hDiv : (2 : ℤ) ^ (j + 1) ∣ b - 1 := hTransfer Nat.prime_two h hTwoK
    rw [hb, mul_assoc] at hDiv
    exact not_pow_succ_dvd_pow_mul_odd hV hDiv
  have h3 : 3 ∣ Q := by
    by_contra h
    have hThreeK : (3 : ℤ) ^ (2 * t + 1) ∣ K :=
      (dvd_mul_left _ _).trans hPows
    have hV : ¬ (3 : ℤ) ∣ 2 ^ j * (4 * a + 1) := by
      have hp : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
      intro hDiv
      rcases hp.dvd_mul.mp hDiv with hPow | hCore
      · have := hp.dvd_of_dvd_pow hPow
        norm_num at this
      · exact ha hCore
    have hDiv : (3 : ℤ) ^ (2 * t + 1) ∣ b - 1 := hTransfer Nat.prime_three h hThreeK
    have hb' : b - 1 = (3 : ℤ) ^ (2 * t) * (2 ^ j * (4 * a + 1)) := by
      rw [hb]
      ac_rfl
    rw [hb', pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0))]
      at hDiv
    exact hV hDiv
  have hOnly {p : ℕ} (hp : p ∈ P) (hpQ : ¬ p ∣ Q) : p % 4 = 1 := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun he => hpQ (he ▸ h2)
    have hp3 : p ≠ 3 := fun he => hpQ (he ▸ h3)
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp2
    by_contra hn
    have hClass : p % 4 = 3 := by omega
    have hpK : (p : ℤ) ∣ K := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    apply hAmen.2.2.2.1 p hpPrime hClass hp3 hpK
    simpa only [pow_one] using
      hTransfer hpPrime hpQ (by simpa only [pow_one] using hpK : (p : ℤ) ^ 1 ∣ K)
  have hDiff : P.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q) = P \ Q.primeFactors := by
    ext p
    rw [mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, _, hn⟩
      exact ⟨hp, fun hm => hn (Nat.dvd_of_mem_primeFactors hm)⟩
    · rintro ⟨hp, hn⟩
      have hpQ : ¬ p ∣ Q :=
        fun h => hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hQ0⟩)
      exact ⟨hp, hOnly hp hpQ, hpQ⟩
  have hSub : Q.primeFactors ⊆ P := by
    intro p hp
    have hQK : Q ∣ K.natAbs := hδQ ▸ dvd_mul_left Q δ
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hQK, hKnat.ne'⟩
  have hTotient (n : ℕ) (hn : n ≠ 0) : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, f p := by
    have hEuler : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_prod, Rat.cast_sub,
        Rat.cast_inv] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    have hProduct : 0 < ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      apply prod_pos
      intro p hp
      have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [← one_div, sub_pos, div_lt_one (by positivity)]
      exact h
    simp only [f, one_div]
    rw [hEuler, prod_inv_distrib]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn, hProduct.ne']
  have hRatio : (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) = (Q : ℝ) / (Q.totient : ℝ) := by
    rw [← hKr, ← hδQ]
    push_cast
    rw [mul_comm (δ : ℝ) (Q : ℝ), mul_comm (δ : ℝ) (Q.totient : ℝ),
      mul_div_mul_right _ _ (show (δ : ℝ) ≠ 0 by exact_mod_cast hδ0)]
  let V := ∏ p ∈ P.filter (fun p => p % 4 = 3), (1 - 1 / ((p : ℝ) - 1))⁻¹
  change (K : ℝ) / ((δ : ℝ) * (Q.totient : ℝ)) * V *
        (∏ p ∈ P.filter (fun p => p % 4 = 1 ∧ ¬ p ∣ Q), f p) =
    (K : ℝ) / (K.natAbs.totient : ℝ) * V
  rw [hRatio, ← hKr, hTotient _ hQ0, hTotient _ hKnat.ne', hDiff]
  calc
    _ = ((∏ p ∈ P \ Q.primeFactors, f p) * (∏ p ∈ Q.primeFactors, f p)) * V := by ac_rfl
    _ = _ := by rw [prod_sdiff hSub]

/-- LEAF: HARD. Teräväinen, pages 26 to 28, displays 6.7 and 6.9 to 6.11.
CONDITIONAL on the Wu mean value. Evaluate the model alone by the linear
Euler product, local removal of primes, and partial summation over the
two switching variables. The threshold is uniform under the logarithmic
modulus cap. The error tolerance includes the linear sieve function. -/
theorem leaf_985_model_moment (hWu : type_of% @leaf_985_wu_mean)
    (ρ σ : ℝ) (hρlo : 1 / 3 < ρ) (hρhi : ρ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      Real.log X ^ ((3 : ℝ) / 2) *
        ((2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ) + τ) *
          switchingModel985 K b X (switchingScales985 K b X σ) ω) ≤
        (sieve65Coefficient * sieve65I₂ ρ σ + η) *
          switchingLocal985 K b * (∑ n ∈ win X, ω n) := by
  sorry

/-- LEAF: EASY. Teräväinen, pages 26 to 27, the discrepancy at display 6.8.
After the logarithmic cost of separation and the final normalization,
the error kernel is smaller than any prescribed positive tolerance. -/
theorem leaf_985_log_absorption (B Cst η : ℝ) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      1 ≤ Real.log X ∧
      Real.log X ^ ((3 : ℝ) / 2) * (B * Real.log X * (|Cst| / Real.log X ^ 100)) ≤ η := by
  have hLog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (hLog.eventually (eventually_ge_atTop (max 1 (B * |Cst| / η))))
  refine ⟨X₀, fun X hX => ?_⟩
  let t := Real.log (X : ℝ)
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (hX₀ X hX)
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hBη : B * |Cst| ≤ η * t := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans (hX₀ X hX))
    simpa only [mul_comm] using h
  have hPow : t ^ ((3 : ℝ) / 2) ≤ t ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  refine ⟨ht1, ?_⟩
  change t ^ ((3 : ℝ) / 2) * (B * t * (|Cst| / t ^ 100)) ≤ η
  calc
    _ ≤ t ^ (2 : ℕ) * (B * t * (|Cst| / t ^ 100)) := by
      exact mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = (B * |Cst|) * t ^ (3 : ℕ) / t ^ 100 := by ring
    _ ≤ (η * t) * t ^ (3 : ℕ) / t ^ 100 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBη (by positivity)) (by positivity)
    _ = η * (t ^ (4 : ℕ) / t ^ 100) := by ring
    _ ≤ η * 1 := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      exact (div_le_one (pow_pos ht _)).mpr (pow_le_pow_right₀ ht1 (by decide))
    _ = η := mul_one η

/-- CONDITIONAL on the switching geometry, linear sieve, convolution cut,
Wu mean value and model moment.
Combine the independent model and discrepancy budgets. -/
theorem recut985_P06_theorem65_upper (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g → HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * (∑ n ∈ win X, ω n) := by
  have hHalf : 0 < η / 2 := by positivity
  obtain ⟨Xg, hGeom⟩ := leaf_985_switching_geometry σ hσlo hσhi A
  obtain ⟨B, hB, Xc, hCut⟩ := leaf_985_convolution_cut σ hσlo hσhi A
  obtain ⟨τ, hτ, Xm, hModel⟩ :=
    leaf_985_model_moment leaf_985_wu_mean ρ₁ σ hρlo hρhi hσlo hσhi A (η / 2) hHalf
  obtain ⟨Xs, hSieve⟩ := leaf_985_linear_sieve ρ₁ τ hρlo hρhi hτ
  obtain ⟨Xe, hAbsorb⟩ := leaf_985_log_absorption B Cst (η / 2) hB hHalf
  refine ⟨max (max Xg Xc) (max Xm (max Xs Xe)), ?_⟩
  intro X hX K b hAmen hb hbK hCap M ω hω hωM hMass hLin
  have hXg : Xg ≤ X := by omega
  have hXc : Xc ≤ X := by omega
  have hXm : Xm ≤ X := by omega
  have hXs : Xs ≤ X := by omega
  have hXe : Xe ≤ X := by omega
  let L := switchingScales985 K b X σ
  let u : ℕ → ℂ := fun n => (ω n : ℂ)
  let mass := ∑ n ∈ win X, ω n
  let E := |Cst| * mass / Real.log X ^ 100
  let z := Real.log X ^ ((3 : ℝ) / 2)
  let F := 2 * Real.exp Real.eulerMascheroniConstant / (5 * ρ₁) + τ
  have hMass0 : 0 ≤ mass := sum_nonneg fun n _ => hω n
  have hSub : L ⊆ linArcScales K b X 1 := filter_subset _ _
  obtain ⟨hLog, hSmall⟩ := hAbsorb X hXe
  have hLog0 : 0 ≤ Real.log (X : ℝ) := zero_le_one.trans hLog
  have hz : 0 ≤ z := Real.rpow_nonneg hLog0 _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hLin' (f : ℕ → ℂ) (hf : ConvType X σ f) : HypLin K b X u ρ₁ f E := by
    apply (hLin f hf).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Cst) hMass0) (pow_nonneg hLog0 100)
  obtain ⟨J, c, g, hConv, hCoeffs, hExpand⟩ := hCut X hXc K b hAmen hb hbK hCap
  have hErr := leaf_985_discrepancy_transfer hExpand hConv hLin'
  have hErrAbs : z * switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0) ≤
      (η / 2) * sieve65Local K * mass := by
    have hLocal : 1 ≤ sieve65Local K :=
      (leaf_981_local_product (zero_lt_one.trans_le hAmen.1)).2
    calc
      _ ≤ z * ((∑ j ∈ J, ‖c j‖) * E) := mul_le_mul_of_nonneg_left hErr hz
      _ ≤ z * ((B * Real.log X) * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeffs hE) hz
      _ = (z * (B * Real.log X * (|Cst| / Real.log X ^ 100))) * mass := by
        dsimp only [E]
        ring
      _ ≤ (η / 2) * mass := mul_le_mul_of_nonneg_right hSmall hMass0
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hHalf.le hLocal) hMass0
  have hMain := hModel X hXm K b hAmen hb hbK hCap ω hω
  rw [leaf_985_local_identity hAmen] at hMain
  calc
    _ ≤ z * (∑ ℓ ∈ L, ∑ n ∈ switchingSifted985 K b X ℓ, ω n) :=
      mul_le_mul_of_nonneg_left (hGeom X hXg K b hAmen hb hbK hCap ω hω) hz
    _ ≤ z * (F * switchingModel985 K b X L ω +
          switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0)) :=
      mul_le_mul_of_nonneg_left (hSieve X hXs K b hAmen hb hbK L hSub ω hω) hz
    _ = z * (F * switchingModel985 K b X L ω) +
          z * switchingError985 K b X ρ₁ u (fun ℓ => if ℓ ∈ L then 1 else 0) := mul_add _ _ _
    _ ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ + η / 2) * sieve65Local K * mass +
          (η / 2) * sieve65Local K * mass := add_le_add hMain hErrAbs
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016
