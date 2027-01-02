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
  by_cases hCst : Cst ≤ 0
  · refine ⟨1, ?_⟩
    intro X hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
    by_cases hL0 : Real.log X = 0
    · rw [hL0, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), mul_zero,
        zero_pow (by norm_num : (100 : ℕ) ≠ 0), zero_div]
      exact hη.le
    · have hLp : 0 < Real.log X := lt_of_le_of_ne' hL hL0
      have h100 : (0 : ℝ) < Real.log X ^ 100 := pow_pos hLp 100
      rw [div_le_iff₀ h100]
      exact (mul_nonpos_of_nonpos_of_nonneg hCst (Real.rpow_nonneg hL _)).trans
        (mul_nonneg hη.le (pow_nonneg hL 100))
  · push_neg at hCst
    have hratio : 0 ≤ |Cst| / η := div_nonneg (abs_nonneg _) hη.le
    set L₀ := (|Cst| / η) ^ ((2 : ℝ) / 197) with hL₀
    refine ⟨⌈Real.exp L₀⌉₊ + 2, ?_⟩
    intro X hX
    have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
    have hc1 : (⌈Real.exp L₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
    have hexpX : Real.exp L₀ < (X : ℝ) := by
      have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hloglt : L₀ < Real.log X := by
      have h := Real.log_lt_log (Real.exp_pos _) hexpX
      rwa [Real.log_exp] at h
    have hL₀nn : 0 ≤ L₀ := Real.rpow_nonneg hratio _
    have hlogpos : 0 < Real.log X := hL₀nn.trans_lt hloglt
    have hkey : |Cst| / η ≤ Real.log X ^ ((197 : ℝ) / 2) := by
      have h1 : L₀ ^ ((197 : ℝ) / 2) = |Cst| / η := by
        rw [hL₀, ← Real.rpow_mul hratio ((2 : ℝ) / 197) ((197 : ℝ) / 2),
          show ((2 : ℝ) / 197) * ((197 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow hL₀nn hloglt.le (by norm_num)
    have h100 : (0 : ℝ) < Real.log X ^ 100 := pow_pos hlogpos 100
    rw [div_le_iff₀ h100]
    have hnn : (0 : ℝ) ≤ Real.log X ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hlogpos.le _
    have hCstbound : Cst ≤ η * Real.log X ^ ((197 : ℝ) / 2) := by
      calc Cst ≤ |Cst| := le_abs_self _
        _ ≤ Real.log X ^ ((197 : ℝ) / 2) * η := (div_le_iff₀ hη).1 hkey
        _ = η * Real.log X ^ ((197 : ℝ) / 2) := by ring
    have h100' : (Real.log X) ^ (100 : ℕ) =
        Real.log X ^ ((197 : ℝ) / 2) * Real.log X ^ ((3 : ℝ) / 2) := by
      have hexp : ((197 : ℝ) / 2 + 3 / 2 : ℝ) = ((100 : ℕ) : ℝ) := by norm_num
      rw [← Real.rpow_add hlogpos ((197 : ℝ) / 2) ((3 : ℝ) / 2), hexp, Real.rpow_natCast]
    rw [h100']
    calc Cst * Real.log X ^ ((3 : ℝ) / 2)
        ≤ (η * Real.log X ^ ((197 : ℝ) / 2)) * Real.log X ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hCstbound hnn
      _ = η * (Real.log X ^ ((197 : ℝ) / 2) * Real.log X ^ ((3 : ℝ) / 2)) := by ring

/-- LEAF. The local sieve factor is bounded below by one at every admissible
modulus. The totient quotient is at least one and every remaining Euler factor
is a reciprocal of a positive number at most one. -/
theorem leaf_P06_theorem65_lower_local_one {K : ℤ} (hK : 1 ≤ K) :
    1 ≤ sieve65Local K := by
  have hKpos : 0 < K := by omega
  have hKnatpos : 0 < K.natAbs := Int.natAbs_pos.mpr hKpos.ne'
  have hKcast : ((K.natAbs : ℕ) : ℝ) = (K : ℝ) := by
    have h := Int.natAbs_of_nonneg hKpos.le
    calc
      ((K.natAbs : ℕ) : ℝ) = ((K.natAbs : ℤ) : ℝ) := by simp
      _ = (K : ℝ) := by exact_mod_cast h
  have hφpos : (0 : ℝ) < (K.natAbs.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hKnatpos)
  have hφle : (K.natAbs.totient : ℝ) ≤ (K : ℝ) := by
    calc
      (K.natAbs.totient : ℝ) ≤ (K.natAbs : ℝ) := by
        exact_mod_cast Nat.totient_le K.natAbs
      _ = (K : ℝ) := hKcast
  have hRatio1 : (1 : ℝ) ≤ (K : ℝ) / (K.natAbs.totient : ℝ) := by
    rw [le_div_iff₀ hφpos]
    simpa using hφle
  let S := K.natAbs.primeFactors.filter (fun p => p % 4 = 3)
  have hProd1 : (1 : ℝ) ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
    have hp4 : p % 4 = 3 := hp'.2
    have hp3 : 3 ≤ p := by
      have hp2 := hpPrime.two_le
      by_contra hlt
      have hle2 : p ≤ 2 := by omega
      have heq2 : p = 2 := le_antisymm hle2 hp2
      rw [heq2] at hp4
      norm_num at hp4
    have hpr : (1 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hpos : 0 < (p : ℝ) - 1 := lt_trans zero_lt_one hpr
    have hden : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      have hlt : 1 / ((p : ℝ) - 1) < 1 := by
        rw [div_lt_one hpos]; exact hpr
      linarith
    have hdivnn : 0 ≤ 1 / ((p : ℝ) - 1) := le_of_lt (one_div_pos.mpr hpos)
    rw [inv_eq_one_div, le_div_iff₀ hden, one_mul]
    linarith
  unfold sieve65Local
  change (1 : ℝ) ≤ (K : ℝ) / (K.natAbs.totient : ℝ) *
    ∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3),
      (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hRatio0 : 0 ≤ (K : ℝ) / (K.natAbs.totient : ℝ) :=
    le_trans zero_le_one hRatio1
  have hProd0 : 0 ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    le_trans zero_le_one hProd1
  calc
    (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ ((K : ℝ) / (K.natAbs.totient : ℝ)) *
          ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
      mul_le_mul hRatio1 hProd1 (by norm_num) hRatio0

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
