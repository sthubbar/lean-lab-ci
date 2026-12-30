import LeanLab.LPZ2007.Statements

open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- LEAF: Step 1 chooses the positive constants, the bounded smallness
threshold and the natural-number threshold function used by the later estimates. -/
theorem leaf_lemma41_constants :
    ∃ c ε0 B H0 T0 : ℝ, 0 < c ∧ 0 < ε0 ∧ ε0 ≤ 1 ∧ 0 < B ∧ 1 ≤ H0 ∧ 1 ≤ T0 ∧
      ∃ Cε : ℝ → ℕ, (∀ ε, 1 ≤ Cε ε) := by
  sorry

/-- LEAF: Step 2 chooses a common large-X threshold and an admissible
major-arc parameter at every larger X. -/
theorem leaf_lemma41_prange_choice :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P := by
  sorry

/-- LEAF: Step 3 proves the nonnegativity of the singular series at every
natural number, including the empty and zero cases. -/
theorem leaf_lemma41_sing_nonneg (n : ℕ) : 0 ≤ sing n := by
  sorry

/-- LEAF: Step 4 selects the indexed zero family, with the pole at index zero,
zero conductor at the pole pair and nonzero Gamma denominators. -/
theorem leaf_lemma41_zero_family (X H T P : ℝ) :
    ∃ (K : ℕ) (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
      (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ),
      r 0 = 1 ∧ ρ 0 = 1 ∧ cond 0 0 = 0 ∧
      (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈
        EZero X H T P) ∧
      (∀ i j, Complex.Gamma (ρ i + ρ j) ≠ 0) := by
  sorry

/-- LEAF: Step 5 constructs the generalized singular-series coefficients with
the pole normalization, the uniform norm bound and the smallness estimate. -/
theorem leaf_lemma41_singular_series
    {K : ℕ} (r : Fin (K + 1) → ℕ)
    (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
    (Cε : ℝ → ℕ) (ε0 : ℝ)
    (hr0 : r 0 = 1) (hcond00 : cond 0 0 = 0)
    (hε0 : 0 < ε0) (hε0le : ε0 ≤ 1)
    (hsing : ∀ n, 0 ≤ sing n) :
    ∃ Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ,
      (∀ n, Sg 0 0 n = sing n) ∧ (∀ i j n, ‖Sg i j n‖ ≤ sing n) ∧
      (∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ i j n,
        ¬ (r i ∣ Cε ε * n ∧ r j ∣ Cε ε * n ∧ (cond i j : ℝ) < ε ^ (-3 : ℤ)) →
          ‖Sg i j n‖ ≤ ε) := by
  sorry

/-- LEAF: Step 6 bounds the difference between the major-arc integral and
the indexed Gamma sum by the explicit exponential and height error. -/
theorem leaf_lemma41_remainder
    (c B H T X P : ℝ) {K : ℕ}
    (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
    (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
    (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ)
    (Cε : ℝ → ℕ) (ε0 : ℝ)
    (hc : 0 < c) (hB : 0 < B) (hH : 1 ≤ H) (hT : 1 ≤ T) (hX : 1 ≤ X)
    (hP : PRange X P) (hr0 : r 0 = 1) (hρ0 : ρ 0 = 1)
    (hcond00 : cond 0 0 = 0)
    (hzero : ∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈
      EZero X H T P)
    (hSg00 : ∀ n, Sg 0 0 n = sing n)
    (hSgbound : ∀ i j n, ‖Sg i j n‖ ≤ sing n)
    (hSgsmall : ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ i j n,
      ¬ (r i ∣ Cε ε * n ∧ r j ∣ Cε ε * n ∧ (cond i j : ℝ) < ε ^ (-3 : ℤ)) →
        ‖Sg i j n‖ ≤ ε)
    (hgamma : ∀ i j, Complex.Gamma (ρ i + ρ j) ≠ 0) :
    ∀ n : ℕ, Even n → InJ X n →
      ‖RM X P n - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
          (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
          (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (X * Real.exp (-c * H) + X / √T) := by
  sorry

/-- Assembly of the six steps into the sealed statement. -/
theorem lemma41_split : Lemma41 := by
  unfold Lemma41
  obtain ⟨c, ε0, B, H0, T0, hc, hε0, hε0le, hB, hH0, hT0, Cε, hCε⟩ :=
    leaf_lemma41_constants
  refine ⟨c, ε0, B, H0, T0, hc, hε0, Cε, hCε, ?_⟩
  intro H T hH hT
  obtain ⟨X0, hX0, hchoice⟩ := leaf_lemma41_prange_choice
  refine ⟨X0, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := hX0.trans hX
  have hH1 : 1 ≤ H := hH0.trans hH
  have hT1 : 1 ≤ T := hT0.trans hT
  obtain ⟨P, hP⟩ := hchoice X hX
  refine ⟨P, hP, ?_⟩
  obtain ⟨K, r, χ, ρ, cond, hr0, hρ0, hcond00, hzero, hgamma⟩ :=
    leaf_lemma41_zero_family X H T P
  obtain ⟨Sg, hSg00, hSgbound, hSgsmall⟩ :=
    leaf_lemma41_singular_series r cond Cε ε0 hr0 hcond00 hε0 hε0le
      (fun n => leaf_lemma41_sing_nonneg n)
  refine ⟨K, r, χ, ρ, cond, Sg, hr0, hρ0, hzero, hSg00, hSgbound, hSgsmall, ?_⟩
  exact leaf_lemma41_remainder c B H T X P r χ ρ cond Sg Cε ε0
    hc hB hH1 hT1 hX1 hP hr0 hρ0 hcond00 hzero hSg00 hSgbound hSgsmall hgamma

end LeanLab.LPZ2007
