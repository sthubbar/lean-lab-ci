import LeanLab.LanguascoPerelli1996.Decomp545a

/-!
Split of the sharp character explicit formula estimate of Decomp545a into the
principal character branch and the two conductor size ranges of the
nonprincipal branch. The assembly selects the corresponding constant by case
split.
-/

namespace LeanLab.LanguascoPerelli1996.Decomp545a
open Real Filter MeasureTheory intervalIntegral
open scoped Classical

/-- LEAF. Principal character branch of the sharp character explicit formula
estimate. This is the single inequality of the target restricted to the
principal character. -/
theorem sharp_character_explicit_formula_principal :
    GRH → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ = 1 →
      ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (x : ℂ) else 0) +
          ∑ᶠ ρ ∈ ntZeros χ T,
            (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
          C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2 := by
  sorry

/-- LEAF. Nonprincipal character branch with the conductor at most x.
This is the single inequality of the target restricted to a nonprincipal
character whose modulus does not exceed x. -/
theorem sharp_character_explicit_formula_nonprincipal_small :
    GRH → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 →
      ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → (q : ℝ) ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (x : ℂ) else 0) +
          ∑ᶠ ρ ∈ ntZeros χ T,
            (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
          C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2 := by
  sorry

/-- LEAF. Nonprincipal character branch with the conductor larger than x.
This is the single inequality of the target restricted to a nonprincipal
character whose modulus exceeds x. -/
theorem sharp_character_explicit_formula_nonprincipal_large :
    GRH → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 →
      ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → x < (q : ℝ) →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (x : ℂ) else 0) +
          ∑ᶠ ρ ∈ ntZeros χ T,
            (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
          C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2 := by
  sorry

/-- Assembly of the split sharp character explicit formula estimate from the
principal branch and the two conductor size ranges of the nonprincipal branch. -/
theorem sharp_character_explicit_formula_split :
    GRH → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
          (if χ = 1 then (x : ℂ) else 0) +
          ∑ᶠ ρ ∈ ntZeros χ T,
            (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
          C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2 := by
  intro hG
  obtain ⟨C1, hC1, h1⟩ := sharp_character_explicit_formula_principal hG
  obtain ⟨C2, hC2, h2⟩ := sharp_character_explicit_formula_nonprincipal_small hG
  obtain ⟨C3, hC3, h3⟩ := sharp_character_explicit_formula_nonprincipal_large hG
  refine ⟨C1 + C2 + C3, by positivity, ?_⟩
  intro q inst χ x T hx hT
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hA : 0 ≤ 1 + x / T := by
    have hdiv : 0 ≤ x / T := div_nonneg hx0.le hT0.le
    linarith
  have hL2 : 0 ≤ Real.log ((q : ℝ) * x * T) ^ 2 := sq_nonneg _
  by_cases hχ : χ = 1
  · have hb := h1 q χ hχ x T hx hT
    have hcle : C1 ≤ C1 + C2 + C3 := by linarith [hC2, hC3]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hA) hL2)
  · by_cases hqx : (q : ℝ) ≤ x
    · have hb := h2 q χ hχ x T hx hT hqx
      have hcle : C2 ≤ C1 + C2 + C3 := by linarith [hC1, hC3]
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hA) hL2)
    · have hxq : x < (q : ℝ) := lt_of_not_ge hqx
      have hb := h3 q χ hχ x T hx hT hxq
      have hcle : C3 ≤ C1 + C2 + C3 := by linarith [hC1, hC2]
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hA) hL2)
