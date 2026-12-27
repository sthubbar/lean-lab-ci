/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, pages 43 to 44.
The convolution prime sum and the reciprocal-logarithm model are estimated separately.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- The prime convolution part of display 10.2. -/
noncomputable def linArcPrime (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * ∑ n ∈ linArcPrimeIndices K b X ℓ d, u n

/-- The reciprocal-logarithm part of display 10.2. -/
noncomputable def linArcModel (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ linArcScales K b X d, g ℓ * (linArcModelCoeff K b d *
    ∑ n ∈ win X, u n / linArcDenominator K ℓ n)

/-- Separate the prime and model contributions in the linear discrepancy of Hypothesis 6.4. -/
theorem discLin_eq_prime_sub_model (K b : ℤ) (X : ℕ) (u g : ℕ → ℂ) (d : ℕ) :
    discLin K b X u g d = linArcPrime K b X u g d - linArcModel K b X u g d := by
  unfold discLin linArcPrime linArcModel linArcScales linArcPrimeIndices linArcModelCoeff
    linArcDenominator brLin
  simp_rw [mul_sub, sum_sub_distrib]

/-- LEAF. CONDITIONAL. Published estimate from Section 10.5, pages 43 to 44.
Use the convolution representation and the linear support factorization, then the Type II estimate. -/
theorem leaf_P06_linear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- LEAF. MEDIUM. Model part of Section 10.5, page 43, before the prime convolution.
Use `antitone_weighted_additive_sum_le` from MajorArcSummation for the reciprocal logarithm.
The coefficient estimate `convType_support_and_bound` is in P06LinearMajor.
Sum the coefficient bound with weight one over the convolution index. -/
theorem leaf_P06_linear_minor_model :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      ∑ d ∈ linArcModuli ((Q : ℤ) * WW J w) X (1 / 2 - 10 * ε),
        ‖linArcModel ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) g d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- CONDITIONAL on the prime convolution and model estimates of Section 10.5. -/
theorem phaseLinMinor_of_parts
    (hPrime : type_of% @leaf_P06_linear_minor_prime)
    (hModel : type_of% @leaf_P06_linear_minor_model) : PhaseLin false := by
  obtain ⟨εP, hεP, hPrime⟩ := hPrime
  obtain ⟨εM, hεM, hModel⟩ := hModel
  refine ⟨min εP εM, lt_min hεP hεM, ?_⟩
  intro ε hε hεmax Cc
  obtain ⟨AP, hPrime⟩ := hPrime ε hε (hεmax.trans (min_le_left _ _)) Cc
  obtain ⟨AM, hModel⟩ := hModel ε hε (hεmax.trans (min_le_right _ _)) Cc
  refine ⟨max AP AM, ?_⟩
  intro A hA J w hJ hw
  obtain ⟨CP, NP, hPrime⟩ := hPrime A ((le_max_left _ _).trans hA) J w hJ hw
  obtain ⟨CM, NM, hModel⟩ := hModel A ((le_max_right _ _).trans hA) J w hJ hw
  refine ⟨CP + CM, max NP NM, ?_⟩
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα g hg
  have hp := hPrime N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  have hm := hModel N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα g hg
  let K := (Q : ℤ) * WW J w
  let c := WW J w * c₀ + b
  let u := fun m : ℕ => eC (-((Q : ℝ) * α) * m)
  let S := linArcModuli K X (1 / 2 - 10 * ε)
  change ∑ d ∈ S, ‖discLin K c X u g d‖ ≤ _
  simp_rw [discLin_eq_prime_sub_model]
  calc
    _ ≤ ∑ d ∈ S, (‖linArcPrime K c X u g d‖ + ‖linArcModel K c X u g d‖) :=
      sum_le_sum fun d _ => norm_sub_le _ _
    _ ≤ CP * X / Real.log X ^ 200 + CM * X / Real.log X ^ 200 := by
      rw [sum_add_distrib]
      exact add_le_add hp hm
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016
