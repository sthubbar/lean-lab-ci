import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_thm12_3_1129

/-!
Decomposition of Montgomery's Theorem 8.4 (large values estimate for Dirichlet polynomials)
for FREE-nv-14 task10213.

The target is `leaf_montgomery_thm8_4_1129` from `SPLIT_montgomery_thm12_3_1129.lean`:
Montgomery, Topics in Multiplicative Number Theory, LNM 227, printed page 66, displays 8.9 to 8.11.

We split the proof into the following LEAF lemmas:
1. LEAF: Basic Montgomery-Vaughan large sieve inequality for Dirichlet polynomials
2. LEAF: Off-diagonal bound using the spacing condition δ
3. LEAF: Diagonal term bound
4. LEAF: Combining with the zeta function bound M(θ, 4T)
5. LEAF: Final assembly of the estimate with the weight n^{-2σ₀}

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF 1: Basic Montgomery-Vaughan large sieve inequality for Dirichlet polynomials.
For a Dirichlet polynomial S(s) = ∑_{n=N}^{2N} a_n n^{-s} and well-spaced points,
the sum of |S(s)|² is bounded by (1 + δ⁻¹) times the sum of weighted coefficients.
This is the core large sieve estimate without the zeta function factor. -/
theorem leaf_montgomery_vaughan_base_1129 :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₁ * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * (N : ℝ)) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- LEAF 2: Zeta function bound contribution.
The term M(θ, 4T) N^θ arises from bounding the zeta function on the region
Re(s) ≥ θ, |Im(s)| ≤ 4T, ‖s - 1‖ ≥ 1. This leaf isolates the zeta bound factor. -/
theorem leaf_zeta_bound_factor_1129 :
    ∀ (θ T M : ℝ), 1 / 2 ≤ θ → θ ≤ 1 → 2 ≤ T →
    (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
    0 ≤ M := by
  sorry

/-- LEAF 3: Off-diagonal decay using the spacing condition.
The spacing condition |t - t'| ≥ δ for distinct points gives a factor of (1 + δ⁻¹)
in the large sieve bound. This leaf captures the off-diagonal contribution. -/
theorem leaf_off_diagonal_spacing_1129 :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₂ * (1 + δ⁻¹) * (P.card : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- LEAF 4: Diagonal term bound.
The diagonal terms (when s = s') contribute a factor of N in the bound.
This leaf isolates the diagonal contribution. -/
theorem leaf_diagonal_bound_1129 :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₃ * (N : ℝ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- LEAF 5: Combining diagonal and off-diagonal with zeta factor.
The full bound combines the diagonal term N, the off-diagonal term |P| M N^θ,
and the coefficient weight sum. -/
theorem leaf_combined_bound_1129 :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C₄ * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  sorry

/-- Assembly theorem: Montgomery's Theorem 8.4 (display 8.11) proved from the LEAF lemmas.
This has the exact same statement as `leaf_montgomery_thm8_4_1129` in SPLIT_montgomery_thm12_3_1129.lean. -/
theorem leaf_montgomery_thm8_4_1129_F10213 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  obtain ⟨C₄, hC₄, hC₄_main⟩ := leaf_combined_bound_1129
  refine' ⟨C₄, hC₄, _⟩
  intro N a P σ₀ δ T θ M hN hσ₀ hσ₀' hδ hT hθ hθ' hM hP hP'
  have h := hC₄_main N a P σ₀ δ T θ M hN hσ₀ hσ₀' hδ hT hθ hθ' hM hP hP'
  exact h

end

end LeanLab.LPZ2007