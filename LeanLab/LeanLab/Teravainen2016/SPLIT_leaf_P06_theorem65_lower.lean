/-
Split of the lower weighted sieve estimate for P06 Theorem 6.5.
The main sieve step keeps the semilinear discrepancy sum explicit, then two
smaller leaves absorb that sum into the coefficient tolerance and bound the
local factor below by one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Theorem65

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Lower semilinear sieve decomposition with the discrepancy sum left
explicit. For all parameters in the required ranges and all large scales,
the main sieve term is bounded by the logarithmic scaling of the small-cutoff
sifted mass plus the same scaling of the absolute semilinear discrepancy sum.
This is the sieve-weight step, before the discrepancy sum is absorbed. -/
theorem leaf_P06_theorem65_lower_decomp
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
  sorry

/-- LEAF. Logarithmic threshold for absorbing the discrepancy error. For
every constant and every positive tolerance, sufficiently large scales make
the scaled logarithmic kernel below the tolerance. -/
theorem leaf_P06_theorem65_lower_log_threshold
    (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      Cst * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100 ≤ η := by
  sorry

/-- LEAF. The local sieve factor is bounded below by one at every admissible
modulus. The totient quotient is at least one and every remaining Euler factor
is a reciprocal of a positive number at most one. -/
theorem leaf_P06_theorem65_lower_local_one {K : ℤ} (hK : 1 ≤ K) :
    1 ≤ sieve65Local K := by
  sorry

/-- Assembly of the lower weighted sieve estimate from the explicit
decomposition, the logarithmic error absorption and the local factor lower
bound. -/
theorem leaf_P06_theorem65_lower_split
    (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      HypSem K b X (fun n => (ω n : ℂ)) ρ₂ σ
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) →
      (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) * sieve65Local K * (∑ n ∈ win X, ω n) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) := by
  obtain ⟨X₁, hDec⟩ := leaf_P06_theorem65_lower_decomp ρ₂ σ hρlo hρhi hσlo hσhi A
  obtain ⟨X₂, hThr⟩ := leaf_P06_theorem65_lower_log_threshold Cst η hη
  refine ⟨max (max X₁ X₂) 2, ?_⟩
  intro X hX K b hAmen hb hbK hKlog ω hω hSem
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXge2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXge1 : 1 ≤ X := by omega
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hXge1)
  have hL0 : 0 ≤ Real.log X ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hlog0 _
  have hLocal1 : (1 : ℝ) ≤ sieve65Local K :=
    leaf_P06_theorem65_lower_local_one hAmen.1
  have hLocal0 : 0 ≤ sieve65Local K := zero_le_one.trans hLocal1
  let mass : ℝ := ∑ n ∈ win X, ω n
  let errSum : ℝ := ∑ d ∈ (Finset.range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
      SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧
        IsCoprime (d : ℤ) K),
    ‖discSem K b X (fun n => (ω n : ℂ)) d‖
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun n _ => hω n
  have hDecX := hDec X hX1 K b hAmen hb hbK hKlog ω hω
  change sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * mass ≤
    Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) +
      Real.log X ^ ((3 : ℝ) / 2) * errSum at hDecX
  have hSemSum : errSum ≤ Cst * mass / Real.log X ^ 100 := by
    unfold HypSem at hSem
    simpa only [errSum, mass] using hSem
  have hErrMul : Real.log X ^ ((3 : ℝ) / 2) * errSum ≤
      Real.log X ^ ((3 : ℝ) / 2) * (Cst * mass / Real.log X ^ 100) :=
    mul_le_mul_of_nonneg_left hSemSum hL0
  have hThrX := hThr X hX2
  have hErrStep : Real.log X ^ ((3 : ℝ) / 2) * (Cst * mass / Real.log X ^ 100) =
      (Cst * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) * mass := by ring
  have hThrMass : (Cst * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) * mass ≤
      η * mass := mul_le_mul_of_nonneg_right hThrX hmass0
  have hmassLocal : mass ≤ sieve65Local K * mass := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLocal1 hmass0
  have hηmassLocal : η * mass ≤ η * sieve65Local K * mass := by
    calc η * mass ≤ η * (sieve65Local K * mass) :=
          mul_le_mul_of_nonneg_left hmassLocal hη.le
      _ = η * sieve65Local K * mass := by ring
  have hErrFinal : Real.log X ^ ((3 : ℝ) / 2) * errSum ≤
      η * sieve65Local K * mass := by
    calc Real.log X ^ ((3 : ℝ) / 2) * errSum
        ≤ Real.log X ^ ((3 : ℝ) / 2) * (Cst * mass / Real.log X ^ 100) := hErrMul
      _ = (Cst * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) * mass := hErrStep
      _ ≤ η * mass := hThrMass
      _ ≤ η * sieve65Local K * mass := hηmassLocal
  have hlin : sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * mass -
      η * sieve65Local K * mass ≤
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) := by
    linarith only [hDecX, hErrFinal]
  calc
    (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) * sieve65Local K * (∑ n ∈ win X, ω n)
        = sieve65Coefficient * sieve65I₁ ρ₂ σ * sieve65Local K * mass -
            η * sieve65Local K * mass := by dsimp only [mass]; ring
    _ ≤ Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) := hlin

end P06
end LeanLab.Teravainen2016
