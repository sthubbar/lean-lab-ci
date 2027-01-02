/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, pages 39 to 40.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06LinearMajor

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- The product modulus after removing the common divisor in display 10.10. -/
noncomputable def recut989Modulus (K b : ℤ) (d : ℕ) : ℤ :=
  K / (Int.gcd (b - 1) K : ℤ) * (d : ℤ)

/-- The exact shifted product window, with an optional restriction on the two factors. -/
noncomputable def recut989WeightedPrimes (K b : ℤ) (X k d : ℕ) (g : ℕ → ℂ)
    (accept : ℕ → ℕ → Prop) [DecidableRel accept] : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ *
    (((range ((K * (↑(X + k) : ℤ) + b - 1).toNat + 1)).filter fun p : ℕ =>
        p.Prime ∧ K * (X : ℤ) + b - 1 ≤ (ℓ : ℤ) * p ∧
          (ℓ : ℤ) * p < K * (↑(X + k) : ℤ) + b - 1 ∧ accept ℓ p).card : ℂ)

/-- The reciprocal totient for the reduced product modulus in display 10.10. -/
noncomputable def recut989Density (K b : ℤ) (d : ℕ) : ℂ :=
  1 / ((recut989Modulus K b d).natAbs.totient : ℂ)

/-- The cumulative logarithmic model before division by the reduced totient. -/
noncomputable def recut989LogModel (K b : ℤ) (X k d : ℕ) (g : ℕ → ℂ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ *
    ((K : ℂ) * ∑ n ∈ Ico X (X + k), 1 / linArcDenominator K ℓ n)

/-- LEAF: EASY. Teräväinen, Section 10.3, page 39, display 10.9.
The product modulus has the same totient normalization as the logarithmic model. -/
theorem leaf_989_model_coefficient (K b : ℤ) (d : ℕ) (hcop : IsCoprime (d : ℤ) K) :
    recut989Density K b d * (K : ℂ) = linArcModelCoeff K b d := by
  have hδ : (Int.gcd (b - 1) K : ℤ) ∣ K := Int.gcd_dvd_right _ _
  have hquot : K / (Int.gcd (b - 1) K : ℤ) ∣ K :=
    ⟨_, (Int.ediv_mul_cancel hδ).symm⟩
  have hcop' := Int.isCoprime_iff_nat_coprime.mp (hcop.of_isCoprime_of_dvd_right hquot)
  rw [Int.natAbs_natCast, Int.natAbs_ediv_of_dvd hδ, Int.natAbs_natCast] at hcop'
  rw [recut989Density, recut989Modulus, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_ediv_of_dvd hδ, Int.natAbs_natCast, Nat.totient_mul hcop'.symm]
  simp only [linArcModelCoeff, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_intCast, div_eq_mul_inv,
    mul_inv_rev]
  ring

/-- LEAF: EASY. Teräväinen, Section 10.3, pages 39 to 40, before display 10.10.
Choose the reduced class at each modulus and retain the exact half-open prefix. -/
theorem leaf_989_choose_classes (K b : ℤ) (hK : 0 < K) (X k : ℕ) (hk : k ≤ X)
    (ρ : ℝ) (g : ℕ → ℂ) :
    ∃ c : ℕ → ℤ, ∀ d ∈ linArcModuli K X ρ,
      IsCoprime (c d) (recut989Modulus K b d) ∧
      (∑ j ∈ range k, linArcPoint K b X g d (X + j)) =
        recut989WeightedPrimes K b X k d g
          (fun ℓ p => ((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ)
            ≡ c d [ZMOD recut989Modulus K b d]) -
        recut989Density K b d * recut989LogModel K b X k d g := by
  let c (d : ℕ) : ℤ := if hd : d ∈ linArcModuli K X ρ then
      Classical.choose (linear_prefix_reduced_class K b hK hk g hd)
    else 0
  refine ⟨c, fun d hd => ?_⟩
  have hc := Classical.choose_spec (linear_prefix_reduced_class K b hK hk g hd)
  have hcd : c d = Classical.choose (linear_prefix_reduced_class K b hK hk g hd) := by
    simp only [c, dite_eq_left hd]
  rw [hcd]
  refine ⟨hc.1, ?_⟩
  have hcop : IsCoprime (d : ℤ) K := (Finset.mem_filter.mp hd).2.2
  refine hc.2.trans ?_
  conv_rhs => rw [recut989WeightedPrimes, recut989LogModel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hTerms (S T : Finset ℕ) (r : ℂ) (hST : S = T) :
      g ℓ * ((S.card : ℂ) - linArcModelCoeff K b d * r) =
        g ℓ * (T.card : ℂ) - recut989Density K b d * (g ℓ * ((K : ℂ) * r)) := by
    rw [hST, ← leaf_989_model_coefficient K b d hcop]
    ring
  exact hTerms _ _ _ rfl

/-- LEAF: MEDIUM. Teräväinen, Section 10.3, page 39, before display 10.9.
The shifted log integral and the ordinary prime number theorem replace the reciprocal
logarithm model by a count of all primes. The norm is taken after summing the scale weights. -/
theorem leaf_989_log_model_to_primes (ρ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∀ k ≤ X, ∑ d ∈ linArcModuli K X ρ,
        ‖recut989Density K b d * recut989WeightedPrimes K b X k d g (fun _ _ => True) -
          recut989Density K b d * recut989LogModel K b X k d g‖ ≤ C * X / Real.log X ^ H := by
  sorry

/-- LEAF: MEDIUM. Teräväinen, Section 10.3, page 40, before display 10.10.
Removing primes that divide the sieve modulus incurs a power-saving error.
For each eligible first factor, the reduced product is already coprime to the
reduced affine modulus once the prime exceeds the affine modulus. -/
theorem leaf_989_prime_divisor_correction (ρ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∀ k ≤ X, ∑ d ∈ linArcModuli K X ρ,
        ‖recut989Density K b d *
            recut989WeightedPrimes K b X k d g
              (fun ℓ p => IsCoprime (((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ))
                (recut989Modulus K b d)) -
          recut989Density K b d * recut989WeightedPrimes K b X k d g (fun _ _ => True)‖ ≤
          C * X / Real.log X ^ H := by
  sorry

/-- LEAF: HARD. CITED. CONDITIONAL on Henryk Iwaniec and Emmanuel Kowalski,
Analytic Number Theory, American Mathematical Society, Colloquium Publications 53,
2004, Theorem 17.4 with condition 17.13.
https://doi.org/10.1090/coll/053
Teräväinen applies this convolution estimate on page 40 in display 10.10.
Use the reduced first factor and the prime indicator. The lower support and
the nine tenths cutoff leave both factors above fixed positive powers of the scale. -/
theorem leaf_989_reduced_product_distribution (ρ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (σ : ℝ) (hσ : 3 < σ) (hσfour : σ < 4) (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / 4 : ℝ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∀ k ≤ X, ∀ c : ℕ → ℤ,
        (∀ d ∈ linArcModuli K X ρ, IsCoprime (c d) (recut989Modulus K b d)) →
        ∑ d ∈ linArcModuli K X ρ,
          ‖recut989WeightedPrimes K b X k d g
              (fun ℓ p => ((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ)
                ≡ c d [ZMOD recut989Modulus K b d]) -
            recut989Density K b d *
              recut989WeightedPrimes K b X k d g
                (fun ℓ p => IsCoprime (((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ))
                  (recut989Modulus K b d))‖ ≤ C * X / Real.log X ^ H := by
  sorry

/-- CONDITIONAL on the reduced convolution distribution, prime divisor correction,
and logarithmic model comparison in Section 10.3, pages 39 to 40. -/
theorem leaf_P06_linear_major_prefix_recut989 (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (hσ : 3 < σ) (hσfour : σ < 4) (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) → ∀ k ≤ X,
        ∑ d ∈ linArcModuli K X ρ, ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖ ≤
          C * X / Real.log X ^ H := by
  obtain ⟨A, hA, X₁, hModel⟩ := leaf_989_log_model_to_primes ρ hρ hρhalf B H
  obtain ⟨D, hD, X₂, hDivisor⟩ := leaf_989_prime_divisor_correction ρ hρ hρhalf B H
  obtain ⟨E, hE, X₃, hProduct⟩ := leaf_989_reduced_product_distribution ρ hρ hρhalf σ hσ hσfour B H
  refine ⟨E + D + A, by positivity, max 2 (max X₁ (max X₂ X₃)), ?_⟩
  intro X hX K b _ hb hbK hCap g hg hgSupport hgBound k hk
  have hK : 0 < K := hb.trans_lt hbK
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hBases : max X₁ (max X₂ X₃) ≤ X := (le_max_right _ _).trans hX
  have h₂₃ : max X₂ X₃ ≤ X := (le_max_right _ _).trans hBases
  have hPower : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / σ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega))
      (one_div_le_one_div_of_le (by linarith) hσfour.le)
  obtain ⟨c, hc⟩ := leaf_989_choose_classes K b hK X k hk ρ g
  have hClass := hProduct X ((le_max_right _ _).trans h₂₃) K b hK hb hbK hCap g hg
    (fun ℓ hℓ => hgSupport ℓ (hℓ.trans_le hPower)) hgBound k hk c fun d hd => (hc d hd).1
  have hCoprime := hDivisor X ((le_max_left _ _).trans h₂₃) K b hK hb hbK hCap g hgBound k hk
  have hLogModel := hModel X ((le_max_left _ _).trans hBases) K b hK hb hbK hCap g hgBound k hk
  let classCount (d : ℕ) := recut989WeightedPrimes K b X k d g
    (fun ℓ p => ((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ)
      ≡ c d [ZMOD recut989Modulus K b d])
  let coprimeCount (d : ℕ) := recut989Density K b d * recut989WeightedPrimes K b X k d g
    (fun ℓ p => IsCoprime (((ℓ : ℤ) / (Int.gcd (b - 1) K : ℤ)) * (p : ℤ)) (recut989Modulus K b d))
  let allCount (d : ℕ) := recut989Density K b d * recut989WeightedPrimes K b X k d g (fun _ _ => True)
  let logModel (d : ℕ) := recut989Density K b d * recut989LogModel K b X k d g
  calc
    _ ≤ ∑ d ∈ linArcModuli K X ρ,
        (‖classCount d - coprimeCount d‖ + ‖coprimeCount d - allCount d‖ + ‖allCount d - logModel d‖) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [(hc d hd).2]
      change ‖classCount d - logModel d‖ ≤ _
      rw [show classCount d - logModel d =
        ((classCount d - coprimeCount d) + (coprimeCount d - allCount d)) +
          (allCount d - logModel d) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (∑ d ∈ linArcModuli K X ρ, ‖classCount d - coprimeCount d‖) +
        (∑ d ∈ linArcModuli K X ρ, ‖coprimeCount d - allCount d‖) +
        (∑ d ∈ linArcModuli K X ρ, ‖allCount d - logModel d‖) := by simp only [Finset.sum_add_distrib]
    _ ≤ E * X / Real.log X ^ H + D * X / Real.log X ^ H + A * X / Real.log X ^ H :=
      add_le_add (add_le_add hClass hCoprime) hLogModel
    _ = _ := by ring

end LeanLab.Teravainen2016.P06
