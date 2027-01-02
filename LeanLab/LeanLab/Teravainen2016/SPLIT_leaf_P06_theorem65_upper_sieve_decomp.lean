/-
Split of the upper weighted sieve decomposition leaf for P06 Theorem 6.5.
The analytic sieve step is separated from the truncation-constant sign
adjustment and from the sign obstruction for a negative discrepancy budget.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_P06_theorem65_upper

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. General upper linear sieve decomposition with an arbitrary
nonnegative linear discrepancy budget and an unrestricted real truncation
constant. This is the analytic sieve-weight estimate before the truncation
constant is made nonnegative and before the discrepancy budget is specialized
to the given scaled mass. -/
theorem leaf_P06_theorem65_upper_sieve_decomp_core
    (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Ctr : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      ∀ E : ℝ, 0 ≤ E →
      (∀ g : ℕ → ℂ, ConvType X σ g →
        HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g E) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
            (∑ n ∈ win X, ω n) +
          Real.log X ^ ((3 : ℝ) / 2) * E +
          Real.log X ^ ((3 : ℝ) / 2) * (Ctr * M * Real.sqrt (X : ℝ)) := by
  sorry

/-- LEAF. Nonnegativity upgrade for the truncation constant: replacing any
real truncation constant by its absolute value makes it nonnegative and can
only increase the nonnegative truncation contribution. -/
theorem leaf_P06_theorem65_upper_sieve_decomp_trunc_nonneg (Ctr : ℝ) :
    ∃ Ctr' : ℝ, 0 ≤ Ctr' ∧ ∀ (M : ℝ) (X : ℕ),
      0 ≤ M → 0 ≤ Real.sqrt (X : ℝ) →
        Ctr * M * Real.sqrt (X : ℝ) ≤ Ctr' * M * Real.sqrt (X : ℝ) := by
  sorry

/-- LEAF. Sign obstruction for a negative linear discrepancy budget: the
linear discrepancy at the zero convolution test is zero, so any budget that
dominates every convolution test must be nonnegative. -/
theorem leaf_P06_theorem65_upper_sieve_decomp_error_nonneg
    (ρ₁ σ : ℝ) (X : ℕ) (K b : ℤ) (ω : ℕ → ℝ) (E : ℝ)
    (hZero : ConvType X σ (fun _ : ℕ => (0 : ℂ)))
    (hLin : ∀ g : ℕ → ℂ, ConvType X σ g →
      HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g E) : 0 ≤ E := by
  sorry

/-- The zero sequence is of convolution type for every scale and parameter. -/
private theorem convType_zero_upper_decomp (X : ℕ) (σ : ℝ) :
    ConvType X σ (fun _ : ℕ => (0 : ℂ)) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro k
    have hlog : 0 ≤ Real.log (k : ℝ) := by
      by_cases hk : k = 0
      · simp [hk]
      · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        exact Real.log_nonneg h1
    have hcard : 0 ≤ (((Nat.divisors k).card : ℝ) ^ 2) := sq_nonneg _
    simpa using mul_nonneg hcard hlog
  · intro k
    have hlog : 0 ≤ Real.log (k : ℝ) := by
      by_cases hk : k = 0
      · simp [hk]
      · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        exact Real.log_nonneg h1
    have hcard : 0 ≤ (((Nat.divisors k).card : ℝ) ^ 2) := sq_nonneg _
    simpa using mul_nonneg hcard hlog
  · intro ℓ
    simp

/-- Assembly of the upper weighted sieve decomposition from the general
analytic sieve estimate, the truncation-constant sign upgrade, and the sign
obstruction for a negative discrepancy budget. -/
theorem leaf_P06_theorem65_upper_sieve_decomp_split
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
  obtain ⟨Ctr, X₁, hCore⟩ :=
    leaf_P06_theorem65_upper_sieve_decomp_core ρ₁ σ hρlo hρhi hσlo hσhi A ε hε
  obtain ⟨Ctr', hCtr'0, hCtr'Mono⟩ :=
    leaf_P06_theorem65_upper_sieve_decomp_trunc_nonneg Ctr
  refine ⟨Ctr', hCtr'0, max X₁ 2, ?_⟩
  intro X hX K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
  have hX1 : X₁ ≤ X := (le_max_left X₁ 2).trans hX
  have hX2 : 2 ≤ X := (le_max_right X₁ 2).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 0 < X by omega)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogL0 : 0 ≤ Real.log X ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hlogpos.le _
  have hM0 : 0 ≤ M := (hω 0).trans (hωM 0)
  have hsqrt0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  let mass : ℝ := ∑ n ∈ win X, ω n
  let E : ℝ := Cst * mass / Real.log X ^ 100
  have hLinE : ∀ g : ℕ → ℂ, ConvType X σ g →
      HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g E := by
    intro g hg
    simpa only [E, mass] using hLin g hg
  by_cases hE0 : 0 ≤ E
  · have hcoreX :=
      hCore X hX1 K b hAmen hb hbK hKlog M ω hω hωM hMass E hE0 hLinE
    have hterm : Ctr * M * Real.sqrt (X : ℝ) ≤
        Ctr' * M * Real.sqrt (X : ℝ) :=
      hCtr'Mono M X hM0 hsqrt0
    have htermL : Real.log X ^ ((3 : ℝ) / 2) *
          (Ctr * M * Real.sqrt (X : ℝ)) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          (Ctr' * M * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hterm hlogL0
    have hcmp : Real.log X ^ ((3 : ℝ) / 2) * E +
          Real.log X ^ ((3 : ℝ) / 2) * (Ctr * M * Real.sqrt (X : ℝ)) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
            (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) +
          Real.log X ^ ((3 : ℝ) / 2) *
            (Ctr' * M * Real.sqrt (X : ℝ)) := by
      have hEeq : E = Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100 := by
        dsimp only [E, mass]
      rw [hEeq]
      linarith only [htermL]
    calc
      Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
              sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n)
          ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
                (∑ n ∈ win X, ω n) +
              Real.log X ^ ((3 : ℝ) / 2) * E +
              Real.log X ^ ((3 : ℝ) / 2) *
                (Ctr * M * Real.sqrt (X : ℝ)) := hcoreX
      _ = (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
                (∑ n ∈ win X, ω n) +
            (Real.log X ^ ((3 : ℝ) / 2) * E +
              Real.log X ^ ((3 : ℝ) / 2) *
                (Ctr * M * Real.sqrt (X : ℝ))) := by ring
      _ ≤ (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
                (∑ n ∈ win X, ω n) +
            (Real.log X ^ ((3 : ℝ) / 2) *
                (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) +
              Real.log X ^ ((3 : ℝ) / 2) *
                (Ctr' * M * Real.sqrt (X : ℝ))) :=
            (by linarith only [hcmp])
      _ = (sieve65Coefficient * sieve65I₂ ρ₁ σ) * sieve65Local K *
                (∑ n ∈ win X, ω n) +
            Real.log X ^ ((3 : ℝ) / 2) *
              (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) +
            Real.log X ^ ((3 : ℝ) / 2) *
              (Ctr' * M * Real.sqrt (X : ℝ)) := by ring
  · have hEneg : E < 0 := lt_of_not_ge hE0
    have hEnonneg : 0 ≤ E :=
      leaf_P06_theorem65_upper_sieve_decomp_error_nonneg ρ₁ σ X K b ω E
        (convType_zero_upper_decomp X σ) hLinE
    linarith

end P06
end LeanLab.Teravainen2016
