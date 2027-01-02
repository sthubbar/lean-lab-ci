/-
Split of the lower weighted sieve decomposition leaf for P06 Theorem 6.5.
The main coefficient estimate and the sifted mass lower estimate are separated.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_P06_theorem65_lower

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Main sieve coefficient estimate. The product of the common sieve
coefficient, the lower sieve integral and the local factor times the total
weight is bounded by a fixed constant multiple of the logarithmic scale times
the beta sieve main product, whose modulus sum is restricted to semilinear
supported divisors of the product of the permitted primes below the cutoff.
This is the analytic main term step. -/
theorem leaf_P06_theorem65_lower_decomp_main
    (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      let D := (X : ℝ) ^ ρ₂
      let z := (X : ℝ) ^ (1 / σ)
      let P := (Finset.range ⌈z⌉₊).filter
        (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K)
      let G := ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter
          (fun d : ℕ => SemilinearSupport false D z d ∧ d ∣ ∏ p ∈ P, p),
        semilinearWeight false D z d / (d.totient : ℝ)
      sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * (∑ n ∈ win X, ω n) ≤
        (51 / 50 : ℝ) * (Real.log X ^ ((3 : ℝ) / 2) *
          (((K : ℝ) / K.natAbs.totient) *
            (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * G)) := by
  sorry

/-- LEAF. Sifted mass and discrepancy lower estimate. The small-cutoff sifted
weight plus the absolute semilinear discrepancy sum bounds from below a fixed
constant multiple of the beta sieve main product. This is the lower sieve
counting step, before the main coefficient is matched to the logarithmic
scale. -/
theorem leaf_P06_theorem65_lower_decomp_mass
    (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      let D := (X : ℝ) ^ ρ₂
      let z := (X : ℝ) ^ (1 / σ)
      let P := (Finset.range ⌈z⌉₊).filter
        (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K)
      let G := ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter
          (fun d : ℕ => SemilinearSupport false D z d ∧ d ∣ ∏ p ∈ P, p),
        semilinearWeight false D z d / (d.totient : ℝ)
      (∑ n ∈ sieve65Sifted K b X z, ω n) +
        (∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d : ℕ =>
            SemilinearSupport false D z d ∧ IsCoprime (d : ℤ) K),
          ‖discSem K b X (fun n => (ω n : ℂ)) d‖) ≥
        (26 / 25 : ℝ) *
          (((K : ℝ) / K.natAbs.totient) *
            (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * G) := by
  sorry

/-- Assembly of the lower semilinear sieve decomposition from the main
coefficient estimate and the sifted mass lower estimate. -/
theorem leaf_P06_theorem65_lower_decomp_split
    (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * (∑ n ∈ win X, ω n) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) +
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ d ∈ (Finset.range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
              SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧
                IsCoprime (d : ℤ) K),
            ‖discSem K b X (fun n => (ω n : ℂ)) d‖) := by
  obtain ⟨X₁, hMain⟩ := leaf_P06_theorem65_lower_decomp_main ρ₂ σ hρlo hρhi hσlo hσhi A
  obtain ⟨X₂, hMass⟩ := leaf_P06_theorem65_lower_decomp_mass ρ₂ σ hρlo hρhi hσlo hσhi A
  refine ⟨max (max X₁ X₂) 2, ?_⟩
  intro X hX K b hAmen hb hbK hKlog ω hω
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXge2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXge1 : 1 ≤ X := by omega
  have hXone : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXge1
  have hL0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXone
  have hLp0 : 0 ≤ Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hL0 _
  let D := (X : ℝ) ^ ρ₂
  let z := (X : ℝ) ^ (1 / σ)
  let P := (Finset.range ⌈z⌉₊).filter
    (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ K)
  let G := ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter
      (fun d : ℕ => SemilinearSupport false D z d ∧ d ∣ ∏ p ∈ P, p),
    semilinearWeight false D z d / (d.totient : ℝ)
  let Q0 : ℝ := ((K : ℝ) / K.natAbs.totient) *
    (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * G
  let Ssum : ℝ := ∑ n ∈ sieve65Sifted K b X z, ω n
  let Errs : ℝ := ∑ d ∈ (Finset.range (⌊D⌋₊ + 1)).filter (fun d : ℕ =>
      SemilinearSupport false D z d ∧ IsCoprime (d : ℤ) K),
    ‖discSem K b X (fun n => (ω n : ℂ)) d‖
  have hMainX := hMain X hX1 K b hAmen hb hbK hKlog ω hω
  have hMassX := hMass X hX2 K b hAmen hb hbK hKlog ω hω
  change sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * (∑ n ∈ win X, ω n) ≤
    (51 / 50 : ℝ) * (Real.log X ^ ((3 : ℝ) / 2) * Q0) at hMainX
  change Ssum + Errs ≥ (26 / 25 : ℝ) * Q0 at hMassX
  have hQ0 : Q0 ≤ (25 / 26 : ℝ) * (Ssum + Errs) := by
    have h := mul_le_mul_of_nonneg_left hMassX (by norm_num : (0 : ℝ) ≤ 25 / 26)
    have h2 : (25 / 26 : ℝ) * ((26 / 25 : ℝ) * Q0) = Q0 := by ring
    linarith only [h, h2]
  have hS0 : 0 ≤ Ssum + Errs := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun n _ => hω n
    · exact Finset.sum_nonneg fun d _ => norm_nonneg _
  have hc0 : (0 : ℝ) ≤ (51 / 50 : ℝ) * Real.log X ^ ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) hLp0
  calc
    sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * (∑ n ∈ win X, ω n)
        ≤ (51 / 50 : ℝ) * (Real.log X ^ ((3 : ℝ) / 2) * Q0) := hMainX
    _ = (51 / 50 : ℝ) * Real.log X ^ ((3 : ℝ) / 2) * Q0 := by ring
    _ ≤ (51 / 50 : ℝ) * Real.log X ^ ((3 : ℝ) / 2) * ((25 / 26 : ℝ) * (Ssum + Errs)) :=
        mul_le_mul_of_nonneg_left hQ0 hc0
    _ = (51 / 52 : ℝ) * (Real.log X ^ ((3 : ℝ) / 2) * (Ssum + Errs)) := by ring
    _ ≤ Real.log X ^ ((3 : ℝ) / 2) * (Ssum + Errs) := by
        simpa using mul_le_mul_of_nonneg_right
          (by norm_num : (51 / 52 : ℝ) ≤ 1) (mul_nonneg hLp0 hS0)
    _ = Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) +
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ d ∈ (Finset.range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
              SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧
                IsCoprime (d : ℤ) K),
            ‖discSem K b X (fun n => (ω n : ℂ)) d‖) := by
        dsimp only [Ssum, Errs, z, D]
        ring

end P06
end LeanLab.Teravainen2016
