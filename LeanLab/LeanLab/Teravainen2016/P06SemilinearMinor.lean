/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 40 to 43.
The prime exponential sum and the reciprocal-logarithm model are separate estimates.
AI wrote the Lean code. Goldbach is open.
-/

import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- Moduli of the semilinear estimate in Hypothesis 6.4. -/
noncomputable def semArcModuli (K : ℤ) (X : ℕ) (ρ σ : ℝ) : Finset ℕ :=
  (range (⌊(X : ℝ) ^ ρ⌋₊ + 1)).filter (fun d : ℕ =>
    SemilinearSupport false ((X : ℝ) ^ ρ) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K)

/-- Prime term in display 10.1 before subtracting the expected value. -/
noncomputable def semArcPrime (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ n ∈ (win X).filter (fun n : ℕ =>
    (K * (n : ℤ) + b).toNat.Prime ∧ (d : ℤ) ∣ K * (n : ℤ) + b - 1), u n

/-- Reciprocal-logarithm term in display 10.1. -/
noncomputable def semArcModel (K : ℤ) (X : ℕ) (u : ℕ → ℂ) (d : ℕ) : ℂ :=
  (((1 / (Nat.totient d : ℝ)) * ((K : ℝ) / (Nat.totient K.natAbs : ℝ)) : ℝ) : ℂ) *
    ∑ n ∈ win X, u n / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)

/-- LEAF. CONDITIONAL. Published estimate from Section 10.4, pages 41 to 43, after displays 10.11 and 10.12.
The prime term uses the Vaughan decomposition and the three Type II cases. -/
theorem leaf_P06_semilinear_minor_prime :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcPrime ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- LEAF. MEDIUM. Model term of the minor-arc estimate on page 40.
Use `antitone_weighted_additive_sum_le` from MajorArcSummation and
`LeanLab.PNTPort.BV.sum_inv_totient_le` from BV.Helpers. The minor denominator
condition gives the required lower bound on the distance to an integer. -/
theorem leaf_P06_semilinear_minor_model :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      ∑ d ∈ semArcModuli ((Q : ℤ) * WW J w) X (3 / 7 - 10 * ε) (3 + ε),
        ‖semArcModel ((Q : ℤ) * WW J w) X
          (fun m : ℕ => eC (-((Q : ℝ) * α) * m)) d‖ ≤ Cst * X / Real.log X ^ 200 := by
  sorry

/-- CONDITIONAL on the prime and model estimates of Section 10.4.
The two terms of the semilinear discrepancy combine by the triangle inequality. -/
theorem phaseSemMinor_of_parts
    (hPrime : type_of% @leaf_P06_semilinear_minor_prime)
    (hModel : type_of% @leaf_P06_semilinear_minor_model) : PhaseSem false := by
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
  intro N hN Q hQ hQlog X hXlo hXhi b hb hbW hAmen c₀ hc₀ α hα
  have hp := hPrime N ((le_max_left _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  have hm := hModel N ((le_max_right _ _).trans hN) Q hQ hQlog X hXlo hXhi b hb hbW
    hAmen c₀ hc₀ α hα
  let K := (Q : ℤ) * WW J w
  let c := WW J w * c₀ + b
  let u := fun m : ℕ => eC (-((Q : ℝ) * α) * m)
  let S := semArcModuli K X (3 / 7 - 10 * ε) (3 + ε)
  change ∑ d ∈ S, ‖semArcPrime K c X u d - semArcModel K X u d‖ ≤ _
  calc
    _ ≤ ∑ d ∈ S, (‖semArcPrime K c X u d‖ + ‖semArcModel K X u d‖) :=
      sum_le_sum fun d _ => norm_sub_le _ _
    _ ≤ CP * X / Real.log X ^ 200 + CM * X / Real.log X ^ 200 := by
      rw [sum_add_distrib]
      exact add_le_add hp hm
    _ = _ := by ring

end P06
end LeanLab.Teravainen2016
