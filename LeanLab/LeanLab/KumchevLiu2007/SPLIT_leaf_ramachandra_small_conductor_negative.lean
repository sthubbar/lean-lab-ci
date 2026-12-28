import LeanLab.KumchevLiu2007.SPLIT_leaf_ramachandra_moderate_conductor_density

/-!
Split of `leaf_ramachandra_small_conductor_negative`.

The small conductor range `(q : ℝ) ≤ T` is split into a very small conductor
part `(q : ℝ) ≤ T ^ (1 / 2 : ℝ)` and a middle conductor part
`T ^ (1 / 2 : ℝ) ≤ (q : ℝ) ≤ T`, and the threshold interval
`Set.Ico (1 / 2 : ℝ) 1` is split into a lower part `Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ)`
and an upper part `Set.Ico (3 / 4 : ℝ) 1`. The four leaves state the negative
ordinate zero count estimate on those four subregions separately. The assembly
takes the maximum of the four constants and performs the two case distinctions
on the conductor and on the real part threshold.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: very small conductor, lower real part band. On `(q : ℝ) ≤ T ^ (1 / 2 : ℝ)`
and `σ` in `Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ)`, the multiplicity count of zeros
with `σ ≤ ρ.re` and strictly negative ordinate is bounded by one constant times
the logarithmic and power weight. -/
theorem leaf_small_conductor_negative_tiny_low :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T ^ (1 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hdens⟩ := leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, _⟩
  intro q hq χ hχ T hT hqT Z hZ σ hσ
  have hLeqT2 : (q : ℝ) ≤ T ^ 2 := by
    have h₁ : (q : ℝ) ≤ T ^ (1 / 2 : ℝ) := hqT
    have h₂ : (T ^ (1 / 2 : ℝ) : ℝ) ≤ T := by
      apply Real.rpow_le_rpow_of_exponent_le
      · norm_num
      · linarith
    have h₃ : (T : ℝ) ≤ T ^ 2 := by
      nlinarith [sq_nonneg (T - 1)]
    linarith
  have hσRange : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    exact ⟨hσ.1, by linarith [hσ.2]⟩
  have hBound : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) ≤
      D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
    have h₁ : (q : ℝ) ≤ T ^ 2 := hLeqT2
    have h₂ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := hσRange
    exact hdens q hq χ hχ T hT h₁ Z hZ σ h₂
  have hSubset : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := by
    apply Finset.filter_subset
  have hSum : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0),
      (mult χ ρ : ℝ)) ≤ (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) := by
    have h₁ : ∀ (x : ℂ), 0 ≤ (mult χ x : ℝ) := by
      intro x
      exact Nat.cast_nonneg _
    exact Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun x hx => h₁ x)
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0),
        (mult χ ρ : ℝ)) ≤ (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) := hSum
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hBound

/-- LEAF: very small conductor, upper real part band. On
`(q : ℝ) ≤ T ^ (1 / 2 : ℝ)` and `σ` in `Set.Ico (3 / 4 : ℝ) 1`, the same
negative ordinate multiplicity count bound holds. -/
theorem leaf_small_conductor_negative_tiny_high :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T ^ (1 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (3 / 4 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D, hD, hdens⟩ := leaf_ramachandra_moderate_conductor_density
  refine ⟨D, hD, _⟩
  intro q hq χ hχ T hT hqT Z hZ σ hσ
  have hLeqT2 : (q : ℝ) ≤ T ^ 2 := by
    have h₁ : (q : ℝ) ≤ T ^ (1 / 2 : ℝ) := hqT
    have h₂ : (T ^ (1 / 2 : ℝ) : ℝ) ≤ T := by
      apply Real.rpow_le_rpow_of_exponent_le
      · norm_num
      · linarith
    have h₃ : (T : ℝ) ≤ T ^ 2 := by
      nlinarith [sq_nonneg (T - 1)]
    linarith
  have hσRange : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    exact ⟨hσ.1, by linarith [hσ.2]⟩
  have hBound : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) ≤
      D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
    have h₁ : (q : ℝ) ≤ T ^ 2 := hLeqT2
    have h₂ : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := hσRange
    exact hdens q hq χ hχ T hT h₁ Z hZ σ h₂
  have hSubset : (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0) ⊆
      Z.filter (fun ρ => σ ≤ ρ.re) := by
    apply Finset.filter_subset
  have hSum : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0),
      (mult χ ρ : ℝ)) ≤ (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) := by
    have h₁ : ∀ (x : ℂ), 0 ≤ (mult χ x : ℝ) := by
      intro x
      exact Nat.cast_nonneg _
    exact Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun x hx => h₁ x)
  calc
    (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => ρ.im < 0),
        (mult χ ρ : ℝ)) ≤ (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)), (mult χ ρ : ℝ)) := hSum
    _ ≤ D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := hBound

/-- LEAF: middle conductor, lower real part band. On
`T ^ (1 / 2 : ℝ) ≤ (q : ℝ) ≤ T` and `σ` in
`Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ)`, the negative ordinate multiplicity count
bound holds. -/
theorem leaf_small_conductor_negative_mid_low :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ^ (1 / 2 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ) →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- LEAF: middle conductor, upper real part band. On
`T ^ (1 / 2 : ℝ) ≤ (q : ℝ) ≤ T` and `σ` in `Set.Ico (3 / 4 : ℝ) 1`, the
negative ordinate multiplicity count bound holds. -/
theorem leaf_small_conductor_negative_mid_high :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ^ (1 / 2 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (3 / 4 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- Assembly of the small conductor negative ordinate estimate from the four
subregion leaves: choose the maximum constant and split first on the conductor
threshold `T ^ (1 / 2 : ℝ)` and then on the real part threshold `3 / 4`. -/
theorem leaf_ramachandra_small_conductor_negative_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_small_conductor_negative_tiny_low
  obtain ⟨D2, hD2, h2⟩ := leaf_small_conductor_negative_tiny_high
  obtain ⟨D3, hD3, h3⟩ := leaf_small_conductor_negative_mid_low
  obtain ⟨D4, hD4, h4⟩ := leaf_small_conductor_negative_mid_high
  have hmax12 : 0 ≤ max D1 D2 := le_max_of_le_left hD1
  have hmax34 : 0 ≤ max D3 D4 := le_max_of_le_left hD3
  refine ⟨max (max D1 D2) (max D3 D4),
    le_trans hmax12 (le_max_left _ _), ?_⟩
  intro q _ χ hχ T hT hqT Z hZ σ hσ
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
      (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
    max (max D1 D2) (max D3 D4) * R
  have hD1D : D1 ≤ max (max D1 D2) (max D3 D4) :=
    le_trans (le_max_left D1 D2) (le_max_left _ _)
  have hD2D : D2 ≤ max (max D1 D2) (max D3 D4) :=
    le_trans (le_max_right D1 D2) (le_max_left _ _)
  have hD3D : D3 ≤ max (max D1 D2) (max D3 D4) :=
    le_trans (le_max_left D3 D4) (le_max_right _ _)
  have hD4D : D4 ≤ max (max D1 D2) (max D3 D4) :=
    le_trans (le_max_right D3 D4) (le_max_right _ _)
  by_cases hqroot : (q : ℝ) ≤ T ^ (1 / 2 : ℝ)
  · by_cases hband : σ < 3 / 4
    · have hσband : σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ) := ⟨hσ.1, hband⟩
      have hb := h1 q χ hχ T hT hqroot Z hZ σ hσband
      calc
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D1 * R := hb
        _ ≤ max (max D1 D2) (max D3 D4) * R :=
          mul_le_mul_of_nonneg_right hD1D hR0
    · have h34 : (3 / 4 : ℝ) ≤ σ := le_of_not_gt hband
      have hσband : σ ∈ Set.Ico (3 / 4 : ℝ) 1 := ⟨h34, hσ.2⟩
      have hb := h2 q χ hχ T hT hqroot Z hZ σ hσband
      calc
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D2 * R := hb
        _ ≤ max (max D1 D2) (max D3 D4) * R :=
          mul_le_mul_of_nonneg_right hD2D hR0
  · have hroot : T ^ (1 / 2 : ℝ) ≤ (q : ℝ) := le_of_not_ge hqroot
    by_cases hband : σ < 3 / 4
    · have hσband : σ ∈ Set.Ico (1 / 2 : ℝ) (3 / 4 : ℝ) := ⟨hσ.1, hband⟩
      have hb := h3 q χ hχ T hT hroot hqT Z hZ σ hσband
      calc
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D3 * R := hb
        _ ≤ max (max D1 D2) (max D3 D4) * R :=
          mul_le_mul_of_nonneg_right hD3D hR0
    · have h34 : (3 / 4 : ℝ) ≤ σ := le_of_not_gt hband
      have hσband : σ ∈ Set.Ico (3 / 4 : ℝ) 1 := ⟨h34, hσ.2⟩
      have hb := h4 q χ hχ T hT hroot hqT Z hZ σ hσband
      calc
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D4 * R := hb
        _ ≤ max (max D1 D2) (max D3 D4) * R :=
          mul_le_mul_of_nonneg_right hD4D hR0

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
