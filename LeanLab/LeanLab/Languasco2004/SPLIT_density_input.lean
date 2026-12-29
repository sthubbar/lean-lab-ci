/-
Split of the fixed modulus zero density input into one principal character bound,
two nonprincipal character sum bounds on complementary real part ranges, and the
elementary endpoint identity at real part one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp489a

namespace LeanLab.Languasco2004.Decomp489a
open Finset Real MeasureTheory Decomp279b
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. The single principal character term: for every positive epsilon there is
a positive constant bounding the zero count of the principal character uniformly in
the modulus, height and real part in the upper half of the strip. -/
theorem leaf_principal_density :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ _ : NeZero q,
        ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
          Density279.zeroCount (1 : DirichletCharacter ℂ q) σ T ≤
            ENNReal.ofReal (C * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ)) := by
  sorry

/-- LEAF. The nonprincipal character sum in the lower half of the strip: for every
positive epsilon there is a positive constant bounding the sum of the zero counts over
all characters different from one. -/
theorem leaf_nonprincipal_low :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ _ : NeZero q,
        ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 3 / 4 →
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              Density279.zeroCount χ σ T) ≤
            ENNReal.ofReal (C * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ)) := by
  sorry

/-- LEAF. The nonprincipal character sum in the upper half of the strip: for every
positive epsilon there is a positive constant bounding the sum of the zero counts over
all characters different from one. -/
theorem leaf_nonprincipal_high :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ _ : NeZero q,
        ∀ T σ : ℝ, 2 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 →
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              Density279.zeroCount χ σ T) ≤
            ENNReal.ofReal (C * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ)) := by
  sorry

/-- LEAF. The endpoint identity at real part one: the sum over all characters of the
zero counts at sigma equal to one is zero. -/
theorem leaf_endpoint_sigma_one :
    ∀ q : ℕ, ∀ _ : NeZero q, ∀ T : ℝ,
      (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ 1 T) = 0 := by
  intro q hq T
  letI : NeZero q := hq
  exact Finset.sum_eq_zero (fun χ _ => Density279.zeroCount_at_one χ T)

/-- The sum over all characters splits into the principal character plus the sum over
the characters different from one. -/
private lemma sum_split_char {q : ℕ} [NeZero q] (σ T : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, Density279.zeroCount χ σ T) =
      Density279.zeroCount (1 : DirichletCharacter ℂ q) σ T +
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          Density279.zeroCount χ σ T := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun χ : DirichletCharacter ℂ q => χ ≠ 1)
    (fun χ => Density279.zeroCount χ σ T)
  have hnot : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ¬ χ ≠ 1)).sum
      (fun χ => Density279.zeroCount χ σ T) =
      Density279.zeroCount (1 : DirichletCharacter ℂ q) σ T := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
    · intro b hb hb1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
      exact absurd hb hb1
    · intro h1
      exact absurd (by simp : (1 : DirichletCharacter ℂ q) ∈
        Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ¬ χ ≠ 1)) h1
  rw [hnot, add_comm] at h
  exact h.symm

/-- Assembly of the fixed modulus density input from the four leaves. -/
theorem density_input_split : FixedModulusDensity := by
  unfold FixedModulusDensity
  intro ε hε
  obtain ⟨C1, hC1pos, hP⟩ := leaf_principal_density ε hε
  obtain ⟨C2, hC2pos, hL⟩ := leaf_nonprincipal_low ε hε
  obtain ⟨C3, hC3pos, hH⟩ := leaf_nonprincipal_high ε hε
  refine ⟨2 * max C1 (max C2 C3), by positivity, ?_⟩
  intro q hq' T σ hT hσlo hσhi
  letI : NeZero q := hq'
  by_cases hσone : σ = 1
  · subst σ
    rw [leaf_endpoint_sigma_one q hq' T]
    positivity
  · have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hq1 : 1 ≤ q := by omega
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hprod : (0 : ℝ) < (q : ℝ) * T := by nlinarith
    have hprod1 : (1 : ℝ) < (q : ℝ) * T := by nlinarith
    have hlog : 0 < Real.log ((q : ℝ) * T) := Real.log_pos hprod1
    have hXpos : 0 < ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
        Real.log ((q : ℝ) * T) ^ (14 : ℕ) := by positivity
    have hsplit := sum_split_char (q := q) σ T
    have hP' := hP q hq' T σ hT hσlo hσhi
    have hnon : (∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          Density279.zeroCount χ σ T) ≤
        ENNReal.ofReal (max C2 C3 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ)) := by
      by_cases hσ34 : σ ≤ 3 / 4
      · have hb := hL q hq' T σ hT hσlo hσ34
        have hC23 : C2 ≤ max C2 C3 := le_max_left C2 C3
        have hle : C2 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ (14 : ℕ) ≤
            max C2 C3 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC23
            (Real.rpow_nonneg (le_of_lt hprod) _)) (pow_nonneg (le_of_lt hlog) 14)
        exact le_trans hb (ENNReal.ofReal_le_ofReal hle)
      · have hσ34' : 3 / 4 ≤ σ := le_of_lt (lt_of_not_ge hσ34)
        have hb := hH q hq' T σ hT hσ34' hσhi
        have hC23 : C3 ≤ max C2 C3 := le_max_right C2 C3
        have hle : C3 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ (14 : ℕ) ≤
            max C2 C3 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC23
            (Real.rpow_nonneg (le_of_lt hprod) _)) (pow_nonneg (le_of_lt hlog) 14)
        exact le_trans hb (ENNReal.ofReal_le_ofReal hle)
    have hsum_le : Density279.zeroCount (1 : DirichletCharacter ℂ q) σ T +
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            Density279.zeroCount χ σ T) ≤
        ENNReal.ofReal (C1 * ((q : ℝ) * T) ^ ((12 / 5 + ε) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ (14 : ℕ)) +
          ENNReal.ofReal (max C2 C3 * ((q : ℝ) * T) ^
            ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ)) :=
      add_le_add hP' hnon
    have hcomb : ENNReal.ofReal (C1 * ((q : ℝ) * T) ^
            ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ)) +
          ENNReal.ofReal (max C2 C3 * ((q : ℝ) * T) ^
            ((12 / 5 + ε) * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ (14 : ℕ)) =
        ENNReal.ofReal ((C1 + max C2 C3) * ((q : ℝ) * T) ^
            ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ)) := by
      rw [← ENNReal.ofReal_add]
      · congr 1; ring
      · positivity
      · positivity
    have hCbound : C1 + max C2 C3 ≤ 2 * max C1 (max C2 C3) := by
      have h1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
      have h2 : max C2 C3 ≤ max C1 (max C2 C3) := le_max_right _ _
      nlinarith
    have hle2 : (C1 + max C2 C3) * ((q : ℝ) * T) ^
          ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ) ≤
        (2 * max C1 (max C2 C3)) * ((q : ℝ) * T) ^
            ((12 / 5 + ε) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ (14 : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbound
        (Real.rpow_nonneg (le_of_lt hprod) _))
        (pow_nonneg (le_of_lt hlog) 14)
    rw [hsplit]
    exact le_trans hsum_le (le_trans (le_of_eq hcomb) (ENNReal.ofReal_le_ofReal hle2))

#print axioms density_input_split
end
end LeanLab.Languasco2004.Decomp489a
