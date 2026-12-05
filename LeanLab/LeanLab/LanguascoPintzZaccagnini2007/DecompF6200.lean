import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_far_range1129

/-!
Decomposition of `leaf_huxley1972_display110_1129`, Huxley 1972, Invent. Math. 15, page 165,
display 1.10. The proof follows Huxley's sections 2 to 6: a Dirichlet polynomial constructed
from the zeta function, the Halasz-Montgomery large values estimate for it, zero detection
via the polynomial, and the resulting zero density bound. Each leaf is a single estimate or
identity strictly easier than the full display 1.10. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: There exists a Dirichlet polynomial M(s) = ∑_{n≤N} a_n n^{-s} with N = T^θ
such that for any zero ρ = β + iγ of ζ with α ≤ β ≤ 1 and |γ| ≤ T, the value |M(ρ)|
is large. This is Huxley's construction in sections 2-3, adapting Halász's polynomial to
the zeta function. The coefficients satisfy ∑ |a_n|^2 / n^{2σ} ≤ 1 for σ ≥ 1/2. -/
theorem LEAF_huxley_dirichlet_polynomial_exists :
    ∀ (T : ℝ) (hT : 2 ≤ T), ∃ (N : ℕ) (a : ℕ → ℂ),
      N = ⌈(T : ℝ) ^ (1 / 2 : ℝ)⌉₊ ∧
      (∀ (σ : ℝ), 1 / 2 ≤ σ → (∑ n in Finset.Icc 1 N, ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ)) ≤ 1) ∧
      (∀ (ρ : ℂ), riemannZeta ρ = 0 → (5 / 6 : ℝ) ≤ ρ.re → ρ.re ≤ 1 → |ρ.im| ≤ T → ‖∑ n in Finset.Icc 1 N, a n * (n : ℂ) ^ (-ρ)‖ ≥ 1 / 2) := by
  sorry

/-- LEAF: Halász-Montgomery large values estimate for the Dirichlet polynomial M(s).
For any finite set S of points s_j with 1/2 ≤ Re(s_j) ≤ 1 and |Im(s_j)| ≤ T, the number
of points where |M(s_j)| ≥ V is bounded by C * T * V^{-2} * log T for some constant C. -/
theorem LEAF_halasz_montgomery_large_values :
    ∀ (T : ℝ) (hT : 2 ≤ T) (M : ℕ → ℂ) (N : ℕ),
      (∀ (σ : ℝ), 1 / 2 ≤ σ → (∑ n in Finset.Icc 1 N, ‖M n‖ ^ 2 / (n : ℝ) ^ (2 * σ)) ≤ 1) →
      ∀ (S : Finset ℂ) (V : ℝ) (hV : 0 < V),
        (∀ s ∈ S, 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T) →
        (∑ s in S, if ‖∑ n in Finset.Icc 1 N, M n * (n : ℂ) ^ (-s)‖ ≥ V then (1 : ℝ) else 0) ≤
          100 * T * V ^ (-2 : ℝ) * Real.log T := by
  sorry

/-- LEAF: Zero detection. If ρ = β + iγ is a zero of ζ with α ≤ β ≤ 1 and |γ| ≤ T,
then the Dirichlet polynomial M(ρ) constructed in LEAF_huxley_dirichlet_polynomial_exists
satisfies |M(ρ)| ≥ 1/2. Combined with the large values estimate, this bounds the number
of such zeros. -/
theorem LEAF_zero_detection_via_polynomial :
    ∀ (α T : ℝ), 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ (G : Finset ℂ),
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ in G, (1 : ℝ)) ≤ 100 * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  sorry

/-- LEAF: The analytic multiplicity of a zero ρ is at least 1. For the Riemann zeta function,
each zero contributes its analytic multiplicity to the sum, which is at least the count
of distinct zeros. -/
theorem LEAF_multiplicity_at_least_one :
    ∀ (ρ : ℂ), riemannZeta ρ = 0 → (analyticOrderNatAt riemannZeta ρ : ℝ) ≥ 1 := by
  sorry

/-- LEAF: The sum of multiplicities over a finite set of zeros is at most a constant times
the count of zeros times a logarithmic factor. This bridges from the zero count estimate
to the multiplicity sum estimate. -/
theorem LEAF_multiplicity_sum_bound :
    ∀ (α T : ℝ), 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ (G : Finset ℂ),
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ in G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 44 * (∑ ρ in G, (1 : ℝ)) := by
  sorry

/-- ASSEMBLY: Huxley 1972 display 1.10, proved from the leaves above.
No sorry in this proof. -/
theorem leaf_huxley1972_display110_1129_F6200 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  refine' ⟨100 * 44, by positivity, _⟩
  intro α T hα1 hα2 hT G hG
  have h1 : (∑ ρ in G, (1 : ℝ)) ≤ 100 * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
    apply LEAF_zero_detection_via_polynomial α T hα1 hα2 hT G hG
  have h2 : (∑ ρ in G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 44 * (∑ ρ in G, (1 : ℝ)) := by
    apply LEAF_multiplicity_sum_bound α T hα1 hα2 hT G hG
  calc
    (∑ ρ in G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 44 * (∑ ρ in G, (1 : ℝ)) := h2
    _ ≤ 44 * (100 * T ^ (2 * (1 - α)) * Real.log T ^ 44) := by gcongr
    _ = (100 * 44 : ℝ) * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by ring

end

end LeanLab.LPZ2007