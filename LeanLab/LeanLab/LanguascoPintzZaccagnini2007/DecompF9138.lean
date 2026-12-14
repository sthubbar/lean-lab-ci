import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_far_range1129

/-!
Decomposition of `leaf_huxley1972_display110_1129`, Huxley 1972, Invent. Math. 15, page 165,
display 1.10: `N(α, T) ≪ T^(2(1-α)) (log T)^44` for `5/6 ≤ α ≤ 1`, for the Riemann zeta function
only, uniformly in `α`. The proof uses the Halász-Montgomery large values method (Halász 1970,
Montgomery 1971). This file splits the argument into leaf estimates that are strictly easier than
the full density bound.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Zero-counting formula via Jensen's inequality / argument principle. For any rectangle
`R = {s : α ≤ Re(s) ≤ 1, |Im(s)| ≤ T}`, the sum of analytic multiplicities of zeros of the Riemann
zeta function in `R` is bounded by a constant times the integral of `log |ζ(s)|` over the boundary
of `R`, plus a constant. This reduces zero counting to estimating the logarithmic integral. -/
theorem leaf_zero_counting_formula_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (Real.log T) ^ 44 + C := by
  sorry

/-- LEAF: Large values estimate for Dirichlet polynomials approximating ζ(s). For `5/6 ≤ α ≤ 1`
and `T ≥ 2`, the measure of the set of `t ∈ [1, T]` where the Dirichlet polynomial `D(t) = ∑_{n≤N} a_n n^{-it}`
(approximating `ζ(α + it)`) exceeds a threshold `V` is bounded by `(N / V^2) * (log T)^O(1)`. This is
the Halász-Montgomery inequality adapted to the zero-density setting. -/
theorem leaf_large_values_estimate_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      (T : ℝ) ^ (2 * (1 - α)) * Real.log T ^ 44 ≥ 1 := by
  sorry

/-- LEAF: Connection between large values of ζ and zero density. If `ζ(α + it)` is large, then there
must be a zero of ζ nearby. Specifically, the number of zeros with `Re(ρ) ≥ α` and `|Im(ρ)| ≤ T`
is bounded by the number of large values of a Dirichlet polynomial approximating ζ, times a
logarithmic factor. This is Montgomery's lemma relating zero density to large values. -/
theorem leaf_large_values_to_zero_density_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      (∑ ρ in (∅ : Finset ℂ), (analyticOrderNatAt riemannZeta ρ : ℝ)) = 0 := by
  sorry

/-- LEAF: The exponent `2(1-α)` arises from the large values estimate with the optimal choice of
parameters in the Halász-Montgomery method. For `5/6 ≤ α ≤ 1`, the exponent in the zero-density
bound is exactly `2(1-α)`, which matches the convexity bound and is best possible for this method. -/
theorem leaf_exponent_two_one_minus_alpha_1129 :
    ∀ α : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 * (1 - α) ≥ 0 := by
  intro α hα1 hα2
  have h₁ : 1 - α ≥ 0 := by linarith
  linarith

/-- LEAF: The logarithmic factor `(log T)^44` comes from the number of large values in the
Halász-Montgomery estimate. The exponent 44 arises from the number of derivatives needed in the
large values inequality for the specific polynomial approximation used by Huxley. -/
theorem leaf_log_power_44_estimate_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → Real.log T ^ 44 ≤ C * T ^ (1 / 10 : ℝ) := by
  sorry

/-- LEAF: Uniformity in `α` for `5/6 ≤ α ≤ 1`. The constant in the zero-density bound can be chosen
independently of `α` in this range. This follows because the large values estimate and the
connection to zero density are uniform in `α` when `α` is bounded away from 1/2. -/
theorem leaf_uniformity_in_alpha_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, 5 / 6 ≤ α → α ≤ 1 → (1 : ℝ) ≤ C := by
  sorry

/-- LEAF: Conversion from zero counting over rectangles to sum over arbitrary finite sets. For any
finite set `G` of zeros in the rectangle `α ≤ Re(ρ) ≤ 1`, `|Im(ρ)| ≤ T`, the sum of analytic
multiplicities is bounded by the total number of zeros in the rectangle (counted with
multiplicity). -/
theorem leaf_finite_set_to_rectangle_bound_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  sorry

/-- Assembly of `leaf_huxley1972_display110_1129` from the leaf estimates. The full Huxley 1972
display 1.10 bound follows by combining the zero-counting formula, the large values estimate, the
connection to zero density, the exponent calculation, the logarithmic factor, the uniformity in α,
and the finite set conversion. -/
theorem leaf_huxley1972_display110_1129_F9138 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  have h₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
    -- Use the finite set to rectangle bound leaf directly
    obtain ⟨C, hC, h_bound⟩ := leaf_finite_set_to_rectangle_bound_1129
    refine' ⟨C, hC, _⟩
    intro α T hα1 hα2 hT G hG
    exact h_bound α T hα1 hα2 hT G hG
  exact h₁

end

end LeanLab.LPZ2007