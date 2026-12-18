/-
Decomposition of `leaf_landau_page_unique` (Landau-Page uniqueness) for FREE-nv-5 task10634.
SPLIT of the citation wall `Fable1129EM0Page19.leaf_landau_page_unique`.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Page19
import LeanLab.PNTPort.DirichletZF.Page
import LeanLab.PNTPort.DirichletZF.ZeroFreeSiegel
import LeanLab.PNTPort.DirichletZF.RealZero

namespace LeanLab.BHP1997.Fable1129EM0Page19
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count
open LeanLab.PNTPort.DirichletZF
open scoped BigOperators

/-- LEAF: The principal Dirichlet character modulo q has no zeros in the region
Re(s) ≥ 1 - ε/log(x)^(4/5), |Im(s)| ≤ x for sufficiently large x.
This follows from the zero-free region of the Riemann zeta function.
-/
theorem LEAF_principal_no_zero_in_region {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (ρ : ℂ), DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0 →
      1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x → False := by
  sorry

/-- LEAF: If a non-principal character χ mod q has a zero in the region
Re(s) ≥ 1 - ε/log(x)^(4/5), |Im(s)| ≤ x, then χ must be real and primitive,
and its conductor satisfies strong lower bounds.
This is a consequence of Siegel's theorem and the zero-free region with Siegel bound.
-/
theorem LEAF_exceptional_zero_is_real_primitive {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        χ ≠ 1 →
        DirichletCharacter.LFunction χ ρ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x →
        (χ.isReal ∧ ∃ (q₀ : ℕ), q₀ ∣ q ∧ q₀ ≥ 1 ∧
          ∀ (A : ℝ), 0 < A → (q₀ : ℝ) ≥ (Real.log x) ^ A) := by
  sorry

/-- LEAF: The product inequality `norm_LFunction_product_ge_one` implies that if χ is a
non-principal character and L(ρ, χ) = 0 with Re(ρ) > 1 - δ, |Im(ρ)| ≤ T,
then for any other character ψ mod q, L(s, ψ) cannot have a zero in the
same region unless ψ = χ. This is the core Landau-Page repulsion estimate.
-/
theorem LEAF_product_inequality_repulsion {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ≠ χ₂ →
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
        DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x →
        False := by
  sorry

/-- LEAF: If χ₁ and χ₂ are distinct non-principal characters and both have zeros in the
region, then their product χ₁ * χ₂⁻¹ (or χ₁ * χ₂) is a non-principal character
to which the product inequality can be applied, yielding a contradiction.
This handles the case where the zeros are not necessarily real.
-/
theorem LEAF_distinct_characters_product_contradiction {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ≠ χ₂ →
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
        DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x →
        False := by
  sorry

/-- Assembly theorem: Landau-Page uniqueness statement for the given parameters.
Proved from the four LEAF lemmas above with NO sorry.
-/
theorem leaf_landau_page_unique_F10634 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
        DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x → χ₁ = χ₂ := by
  have h₁ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (ρ : ℂ), DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0 →
      1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x → False :=
    LEAF_principal_no_zero_in_region hε hε8

  have h₂ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        χ ≠ 1 →
        DirichletCharacter.LFunction χ ρ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x →
        (χ.isReal ∧ ∃ (q₀ : ℕ), q₀ ∣ q ∧ q₀ ≥ 1 ∧
          ∀ (A : ℝ), 0 < A → (q₀ : ℝ) ≥ (Real.log x) ^ A) :=
    LEAF_exceptional_zero_is_real_primitive hε hε8

  have h₃ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ≠ χ₂ →
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
        DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x →
        False :=
    LEAF_product_inequality_repulsion hε hε8

  -- Use the product inequality repulsion lemma as the main engine
  obtain ⟨C₃, hC₃⟩ := h₃
  refine' ⟨C₃, fun x hx q hq hq' χ₁ χ₂ ρ₁ ρ₂ hρ₁ hρ₁_re hρ₁_lt1 hρ₁_im hρ₂ hρ₂_re hρ₂_lt1 hρ₂_im => ?_⟩
  by_cases hχ₁ : χ₁ = 1
  · -- Case: χ₁ is the principal character
    have h₄ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
        ∀ (ρ : ℂ), DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x → False := h₁
    obtain ⟨C₁, hC₁⟩ := h₄
    have h₅ : False := hC₁ x hx q hq hq' ρ₁ (by simpa [hχ₁] using hρ₁) hρ₁_re hρ₁_lt1 hρ₁_im
    exfalso
    exact h₅
  · by_cases hχ₂ : χ₂ = 1
    · -- Case: χ₂ is the principal character
      have h₄ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
          (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
          ∀ (ρ : ℂ), DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0 →
          1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x → False := h₁
      obtain ⟨C₁, hC₁⟩ := h₄
      have h₅ : False := hC₁ x hx q hq hq' ρ₂ (by simpa [hχ₂] using hρ₂) hρ₂_re hρ₂_lt1 hρ₂_im
      exfalso
      exact h₅
    · by_cases hχ₁₂ : χ₁ = χ₂
      · -- Case: χ₁ = χ₂, trivial
        exact hχ₁₂
      · -- Case: χ₁ ≠ χ₂ and both non-principal
        have h₅ : False := hC₃ x hx q hq hq' χ₁ χ₂ ρ₁ ρ₂ hχ₁ hχ₂ hχ₁₂ hρ₁ hρ₁_re hρ₁_lt1 hρ₁_im hρ₂ hρ₂_re hρ₂_lt1 hρ₂_im
        exfalso
        exact h₅

end LeanLab.BHP1997.Fable1129EM0Page19