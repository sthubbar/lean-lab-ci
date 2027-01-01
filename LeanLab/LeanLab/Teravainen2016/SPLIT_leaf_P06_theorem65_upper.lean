/-
Split of the upper weighted sieve estimate for P06 Theorem 6.5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Theorem65

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Upper linear sieve decomposition with the linear discrepancy error
and the truncation error left explicit. For all parameters in range and all
large scales, under the linear discrepancy hypothesis the weighted mass lost
between the two sifted sets is bounded by the upper-sieve main term plus the
scaled discrepancy error and a bounded truncation error. -/
theorem leaf_P06_theorem65_upper_sieve_decomp
    (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε : ℝ) (hε : 0 < ε) :
    ∃ Ctr : ℝ, 0 ≤ Ctr ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g →
        HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
          (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
            (∑ n ∈ win X, ω n) +
          Real.log X ^ ((3 : ℝ) / 2) *
            (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) +
          Real.log X ^ ((3 : ℝ) / 2) *
            (Ctr * M * Real.sqrt (X : ℝ)) := by
  sorry

/-- LEAF. Logarithmic threshold for absorbing the scaled linear discrepancy
error. For every constant and every positive tolerance, sufficiently large
scales make the scaled logarithmic kernel below the tolerance. -/
theorem leaf_P06_theorem65_upper_log_threshold
    (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100 ≤ η := by
  sorry

/-- LEAF. Square-root threshold for absorbing the scaled truncation error.
For every constant, every positive relative mass and every positive
tolerance, sufficiently large scales make the logarithmic factor divided
by the relative mass and the square root of the scale below the tolerance. -/
theorem leaf_P06_theorem65_upper_sqrt_threshold
    (Ctr ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |Ctr| * Real.log X ^ ((3 : ℝ) / 2) /
        (ε * Real.sqrt (X : ℝ)) ≤ η := by
  sorry

/-- LEAF. The local sieve factor is bounded below by one at every admissible
modulus. The totient quotient is at least one and every remaining Euler factor
is a reciprocal of a positive number at most one. -/
theorem leaf_P06_theorem65_upper_local_one {K : ℤ} (hK : 1 ≤ K) :
    1 ≤ sieve65Local K := by
  sorry

/-- Assembly of the upper weighted sieve estimate from the explicit
decomposition, the two error absorption thresholds and the local factor
lower bound. -/
theorem leaf_P06_theorem65_upper_split
    (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g →
        HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
          (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K *
            (∑ n ∈ win X, ω n) := by
  obtain ⟨Ctr, hCtr, X₁, hDec⟩ :=
    leaf_P06_theorem65_upper_sieve_decomp ρ₁ σ hρlo hρhi hσlo hσhi A Cst ε hε
  obtain ⟨X₂, hLog⟩ :=
    leaf_P06_theorem65_upper_log_threshold Cst (η / 2) (by linarith)
  obtain ⟨X₃, hSqrt⟩ :=
    leaf_P06_theorem65_upper_sqrt_threshold Ctr ε (η / 2) hε (by linarith)
  refine ⟨max (max X₁ X₂) (max X₃ 2), ?_⟩
  intro X hX K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3 : X₃ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXge2 : 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXge1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsqrtpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hXge1)
  have hL0 : 0 ≤ Real.log X ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hlog0 _
  have hLocal1 : (1 : ℝ) ≤ sieve65Local K :=
    leaf_P06_theorem65_upper_local_one hAmen.1
  have hLocal0 : 0 ≤ sieve65Local K := zero_le_one.trans hLocal1
  let mass : ℝ := ∑ n ∈ win X, ω n
  let errLog : ℝ := Real.log X ^ ((3 : ℝ) / 2) *
    (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)
  let errSqrt : ℝ := Real.log X ^ ((3 : ℝ) / 2) *
    (Ctr * M * Real.sqrt (X : ℝ))
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun n _ => hω n
  have hM0 : 0 ≤ M := (hω 0).trans (hωM 0)
  have hDecX := hDec X hX1 K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
  change Real.log X ^ ((3 : ℝ) / 2) *
      (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
          sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
    (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass +
      errLog + errSqrt at hDecX
  have hLogAbs : errLog ≤
      (|Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) * mass := by
    have hCst : Cst ≤ |Cst| := le_abs_self Cst
    have hNum : Cst * (∑ n ∈ win X, ω n) ≤ |Cst| * (∑ n ∈ win X, ω n) :=
      mul_le_mul_of_nonneg_right hCst hmass0
    have hDiv := div_le_div_of_nonneg_right hNum (pow_nonneg hlog0 100)
    have hm := mul_le_mul_of_nonneg_left hDiv hL0
    calc
      errLog = Real.log X ^ ((3 : ℝ) / 2) *
          (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) := rfl
      _ ≤ Real.log X ^ ((3 : ℝ) / 2) *
          (|Cst| * (∑ n ∈ win X, ω n) / Real.log X ^ 100) := hm
      _ = (|Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) * mass := by
        dsimp only [mass]
        ring
  have hLogThr := hLog X hX2
  have hLogErr : errLog ≤ (η / 2) * mass :=
    hLogAbs.trans (mul_le_mul_of_nonneg_right hLogThr hmass0)
  have hMXle : M * (ε * (X : ℝ)) ≤ mass := by
    have h := hMass
    change ε * M * (X : ℝ) ≤ mass at h
    calc
      M * (ε * (X : ℝ)) = ε * M * (X : ℝ) := by ring
      _ ≤ mass := h
  have hMle : M * Real.sqrt (X : ℝ) ≤ mass / (ε * Real.sqrt (X : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hε hsqrtpos)]
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hXpos.le
    calc
      (M * Real.sqrt (X : ℝ)) * (ε * Real.sqrt (X : ℝ))
          = M * ε * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = M * ε * (X : ℝ) := by rw [hsq]
      _ = M * (ε * (X : ℝ)) := by ring
      _ ≤ mass := hMXle
  have hSqrtAbs : errSqrt ≤
      (|Ctr| * Real.log X ^ ((3 : ℝ) / 2) /
        (ε * Real.sqrt (X : ℝ))) * mass := by
    have hCtr' : Ctr ≤ |Ctr| := le_abs_self Ctr
    have hCtr0 : 0 ≤ |Ctr| := abs_nonneg Ctr
    have hPart : Ctr * M * Real.sqrt (X : ℝ) ≤
        |Ctr| * (mass / (ε * Real.sqrt (X : ℝ))) := by
      calc
        Ctr * M * Real.sqrt (X : ℝ) = Ctr * (M * Real.sqrt (X : ℝ)) := by ring
        _ ≤ |Ctr| * (M * Real.sqrt (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hCtr' (mul_nonneg hM0 (Real.sqrt_nonneg _))
        _ ≤ |Ctr| * (mass / (ε * Real.sqrt (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hMle hCtr0
    calc
      errSqrt = Real.log X ^ ((3 : ℝ) / 2) *
          (Ctr * M * Real.sqrt (X : ℝ)) := rfl
      _ ≤ Real.log X ^ ((3 : ℝ) / 2) *
          (|Ctr| * (mass / (ε * Real.sqrt (X : ℝ)))) :=
        mul_le_mul_of_nonneg_left hPart hL0
      _ = (|Ctr| * Real.log X ^ ((3 : ℝ) / 2) /
          (ε * Real.sqrt (X : ℝ))) * mass := by ring
  have hSqrtThr := hSqrt X hX3
  have hSqrtErr : errSqrt ≤ (η / 2) * mass :=
    hSqrtAbs.trans (mul_le_mul_of_nonneg_right hSqrtThr hmass0)
  have hErrHalf : errLog + errSqrt ≤ (η / 2) * mass + (η / 2) * mass :=
    add_le_add hLogErr hSqrtErr
  have hErrSum : errLog + errSqrt ≤ η * mass := by
    calc
      errLog + errSqrt ≤ (η / 2) * mass + (η / 2) * mass := hErrHalf
      _ = η * mass := by ring
  have hMainErr : (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass +
        (errLog + errSqrt) ≤
      (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass + η * mass :=
    add_le_add le_rfl hErrSum
  have hEtaLocal : η * mass ≤ η * sieve65Local K * mass := by
    have hmLoc : mass ≤ sieve65Local K * mass := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hLocal1 hmass0
    calc
      η * mass ≤ η * (sieve65Local K * mass) := mul_le_mul_of_nonneg_left hmLoc hη.le
      _ = η * sieve65Local K * mass := by ring
  have hFinal : (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass +
        errLog + errSqrt ≤
      (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * mass := by
    calc
      (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass + errLog + errSqrt
          = (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass +
              (errLog + errSqrt) := by ring
      _ ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass + η * mass :=
        hMainErr
      _ ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K * mass +
            η * sieve65Local K * mass := add_le_add le_rfl hEtaLocal
      _ = (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * mass := by ring
  change Real.log X ^ ((3 : ℝ) / 2) *
      (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
          sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
    (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * mass
  exact hDecX.trans hFinal

end P06
end LeanLab.Teravainen2016
