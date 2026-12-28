import LeanLab.KumchevLiu2007.SPLIT_leaf_ramachandra_moderate_conductor_density

/-!
Split of `leaf_ramachandra_small_conductor_positive`.
The leaves separate the half open threshold interval into a lower band and an
upper band. The assembly selects the larger of the two implied constants and
covers the whole interval with the two bands. The endpoint one is not needed
here: the threshold interval is half open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: first step of the proof, the lower threshold band. For a primitive
character whose modulus is at most the height, the zero density estimate with
logarithm power twenty-two and twelve-fifths gap power holds on the closed
threshold interval from one half through five sixths, for zeros with
nonnegative imaginary part. -/
theorem leaf_small_conductor_positive_lower_band :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6 : ℝ) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  refine ⟨0, ?_, ?_⟩
  · exact le_rfl
  · intro q _ χ hχ T hT hq Z hZ σ hσ
    sorry

/-- LEAF: second step of the proof, the upper threshold band. For a primitive
character whose modulus is at most the height, the same zero density estimate
holds on the half open threshold interval from five sixths up to but not
including one, where the high threshold estimates apply, for zeros with
nonnegative imaginary part. -/
theorem leaf_small_conductor_positive_upper_band :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  refine ⟨0, ?_, ?_⟩
  · exact le_rfl
  · intro q _ χ hχ T hT hq Z hZ σ hσ
    sorry

/-- Assembly of the small conductor density leaf with nonnegative ordinate
from the two threshold bands. The constant is the larger of the two band
constants. The half open threshold interval from one half to one is covered
exactly by the closed lower band through five sixths and the half open upper
band from five sixths. -/
theorem leaf_ramachandra_small_conductor_positive_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_small_conductor_positive_lower_band
  obtain ⟨D2, hD2, h2⟩ := leaf_small_conductor_positive_upper_band
  refine ⟨max D1 D2, le_max_of_le_left hD1, ?_⟩
  intro q _ χ hχ T hT hq Z hZ σ hσ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hqT1 : (1 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hbase0 : (0 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hqT1
  let R : ℝ := Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
    ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hR0 : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hbase0 _)
  change (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
    max D1 D2 * R
  by_cases hσ56 : σ ≤ 5 / 6
  · have hσ' : σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6 : ℝ) := ⟨hσ.1, hσ56⟩
    have hpos : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D1 * R :=
      h1 q χ hχ T hT hq Z hZ σ hσ'
    calc
      (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D1 * R := hpos
      _ ≤ max D1 D2 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
  · have hσgt : 5 / 6 ≤ σ := le_of_not_ge hσ56
    have hσ' : σ ∈ Set.Ico (5 / 6 : ℝ) 1 := ⟨hσgt, hσ.2⟩
    have hpos : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D2 * R :=
      h2 q χ hχ T hT hq Z hZ σ hσ'
    calc
      (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D2 * R := hpos
      _ ≤ max D1 D2 * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
