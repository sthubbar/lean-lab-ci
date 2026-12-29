import LeanLab.KumchevLiu2007.SPLIT_leaf_ramachandra_moderate_conductor_density

/-!
Split of `leaf_ramachandra_large_conductor_positive`.

The large conductor range `T ≤ (q : ℝ) ≤ T ^ 2` is divided at the
conductor `T ^ (3 / 2)` and the real part threshold interval
`Set.Ico (1 / 2 : ℝ) 1` is divided at `3 / 4`. The four leaves keep the
same upper bound, restricted to one conductor band and one real part band.
The assembly takes the maximum of the four constants and selects the
band containing the conductor and the real part.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: large conductor positive ordinate zero sum in the lower conductor
band and the lower real part band. -/
theorem leaf_large_conductor_positive_q_low_sigma_low :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      (q : ℝ) ≤ T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD0, hD⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD0, ?_⟩
  intro q _ χ hχ T hT hTq hqT2 Z hZ σ hσ
  have hσIcc : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hqT2pow : (q : ℝ) ≤ T ^ 2 := by
    calc (q : ℝ) ≤ T ^ (3 / 2 : ℝ) := hqT2
      _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T ^ 2 := by rw [Real.rpow_ofNat]
  have hbound := hD q χ hχ T hT hqT2pow Z hZ σ hσIcc
  refine le_trans ?_ hbound
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    exact (Finset.mem_filter.mp hρ).1
  · intro ρ _ _
    exact Nat.cast_nonneg _

/-- LEAF: large conductor positive ordinate zero sum in the lower conductor
band and the upper real part band. -/
theorem leaf_large_conductor_positive_q_low_sigma_high :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      (q : ℝ) ≤ T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (3 / 4 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD0, hD⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD0, ?_⟩
  intro q _ χ hχ T hT hTq hqT2 Z hZ σ hσ
  have hσIcc : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hqT2pow : (q : ℝ) ≤ T ^ 2 := by
    calc (q : ℝ) ≤ T ^ (3 / 2 : ℝ) := hqT2
      _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T ^ 2 := by rw [Real.rpow_ofNat]
  have hbound := hD q χ hχ T hT hqT2pow Z hZ σ hσIcc
  refine le_trans ?_ hbound
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    exact (Finset.mem_filter.mp hρ).1
  · intro ρ _ _
    exact Nat.cast_nonneg _

/-- LEAF: large conductor positive ordinate zero sum in the upper conductor
band and the lower real part band. -/
theorem leaf_large_conductor_positive_q_high_sigma_low :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      T ^ (3 / 2 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD0, hD⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD0, ?_⟩
  intro q _ χ hχ T hT hTq hqTlow hqT2 Z hZ σ hσ
  have hσIcc : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hbound := hD q χ hχ T hT hqT2 Z hZ σ hσIcc
  refine le_trans ?_ hbound
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    exact (Finset.mem_filter.mp hρ).1
  · intro ρ _ _
    exact Nat.cast_nonneg _

/-- LEAF: large conductor positive ordinate zero sum in the upper conductor
band and the upper real part band. -/
theorem leaf_large_conductor_positive_q_high_sigma_high :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) →
      T ^ (3 / 2 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (3 / 4 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD0, hD⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916.leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD0, ?_⟩
  intro q _ χ hχ T hT hTq hqTlow hqT2 Z hZ σ hσ
  have hσIcc : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hbound := hD q χ hχ T hT hqT2 Z hZ σ hσIcc
  refine le_trans ?_ hbound
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    exact (Finset.mem_filter.mp hρ).1
  · intro ρ _ _
    exact Nat.cast_nonneg _

/-- Assembly of the large conductor positive ordinate density leaf from the
four conductor and real part bands. -/
theorem leaf_ramachandra_large_conductor_positive_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_large_conductor_positive_q_low_sigma_low
  obtain ⟨D2, hD2, h2⟩ := leaf_large_conductor_positive_q_low_sigma_high
  obtain ⟨D3, hD3, h3⟩ := leaf_large_conductor_positive_q_high_sigma_low
  obtain ⟨D4, hD4, h4⟩ := leaf_large_conductor_positive_q_high_sigma_high
  let D := max D1 (max D2 (max D3 D4))
  have hD0 : 0 ≤ D := le_trans hD1 (le_max_left _ _)
  refine ⟨D, hD0, ?_⟩
  intro q _ χ hχ T hT hTq hqT2 Z hZ σ hσ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hbase0 : (0 : ℝ) ≤ (q : ℝ) * T := by nlinarith [hq1, hT]
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) :=
    Real.log_nonneg (by nlinarith [hq1, hT])
  let R : ℝ := Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
    ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hR0 : 0 ≤ R :=
    mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hbase0 _)
  have hD2le : D2 ≤ D :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hD3le : D3 ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hD4le : D4 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  change (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
      (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D * R
  by_cases hlt : σ < 3 / 4
  · by_cases hq : (q : ℝ) ≤ T ^ (3 / 2 : ℝ)
    · have hb := h1 q χ hχ T hT hTq hq Z hZ σ ⟨hσ.1, hlt⟩
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0)
    · have hqge : T ^ (3 / 2 : ℝ) ≤ (q : ℝ) := le_of_lt (not_le.mp hq)
      have hb := h3 q χ hχ T hT hTq hqge hqT2 Z hZ σ ⟨hσ.1, hlt⟩
      exact hb.trans (mul_le_mul_of_nonneg_right hD3le hR0)
  · have hσge : (3 / 4 : ℝ) ≤ σ := le_of_not_gt hlt
    by_cases hq : (q : ℝ) ≤ T ^ (3 / 2 : ℝ)
    · have hb := h2 q χ hχ T hT hTq hq Z hZ σ ⟨hσge, hσ.2⟩
      exact hb.trans (mul_le_mul_of_nonneg_right hD2le hR0)
    · have hqge : T ^ (3 / 2 : ℝ) ≤ (q : ℝ) := le_of_lt (not_le.mp hq)
      have hb := h4 q χ hχ T hT hTq hqge hqT2 Z hZ σ ⟨hσge, hσ.2⟩
      exact hb.trans (mul_le_mul_of_nonneg_right hD4le hR0)

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
