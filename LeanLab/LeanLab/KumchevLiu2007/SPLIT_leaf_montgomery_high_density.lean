import LeanLab.KumchevLiu2007.P10Density916

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF. Separated high-density zero count: for a primitive character, a
finite set of zeros whose distinct ordinates are at least one apart obeys the
high real-part density bound with logarithm power thirteen. This is the
counting step after thinning the zero set to separated ordinates. -/
theorem leaf_separated_high_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- LEAF. Unit-height thinning step: from any finite zero set one selects a
subset of zeros with pairwise separated ordinates, preserving the high
real-part multiplicity sum up to one logarithmic factor. This is the thinning
step that loses a single logarithm before the separated count is applied. -/
theorem leaf_unit_height_thinning :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          ∃ R : Finset ℂ, R ⊆ Z ∧
            (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) ∧
            (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
              C * Real.log ((q : ℝ) * T) *
                (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
  sorry

/-- Assembly of the high-density zero count from the thinning step and the
separated count. -/
theorem leaf_montgomery_high_density_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (14 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  obtain ⟨C₁, hC₁, hsep⟩ := leaf_separated_high_density
  obtain ⟨C₂, hC₂, hthin⟩ := leaf_unit_height_thinning
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : 2 ≤ (q : ℝ) * T := by
    calc
      (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (q : ℝ) * T := mul_le_mul hq hT (by norm_num) (by linarith)
  have hlogpos : 0 < Real.log ((q : ℝ) * T) := Real.log_pos (by linarith)
  obtain ⟨R, hRsub, hRsep, hZbound⟩ := hthin q χ hχ T hT Z hZ σ hσ
  have hRzero : ∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    exact (hZ ρ).1 (hRsub hρ)
  have hRbound := hsep q χ hχ T hT R hRzero hRsep σ hσ
  refine hZbound.trans ?_
  have hlog14 : Real.log ((q : ℝ) * T) *
      Real.log ((q : ℝ) * T) ^ (13 : ℝ) =
      Real.log ((q : ℝ) * T) ^ (14 : ℝ) := by
    calc
      Real.log ((q : ℝ) * T) * Real.log ((q : ℝ) * T) ^ (13 : ℝ)
          = Real.log ((q : ℝ) * T) ^ (1 : ℝ) *
              Real.log ((q : ℝ) * T) ^ (13 : ℝ) := by
            rw [Real.rpow_one]
      _ = Real.log ((q : ℝ) * T) ^ ((1 : ℝ) + 13) := by
            rw [Real.rpow_add hlogpos]
      _ = Real.log ((q : ℝ) * T) ^ (14 : ℝ) := by norm_num
  calc
    C₂ * Real.log ((q : ℝ) * T) *
        (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
      ≤ C₂ * Real.log ((q : ℝ) * T) *
          (C₁ * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
            ((q : ℝ) * T) ^ (2 * (1 - σ) / σ))) := by
        exact mul_le_mul_of_nonneg_left hRbound (mul_nonneg hC₂ hlogpos.le)
    _ = (C₂ * C₁) * (Real.log ((q : ℝ) * T) ^ (14 : ℝ) *
          ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
        rw [← hlog14]
        ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
