import LeanLab.KumchevLiu2007.P10Density916

/-!
Split of `leaf_ramachandra_moderate_conductor_density`.
The leaves separate the small conductor range, where `(q : ℝ) ≤ T`, from
the moderate conductor range `T ≤ (q : ℝ) ≤ T ^ 2`, and separate zeros with
nonnegative ordinate from zeros with negative ordinate. The assembly selects
one constant large enough for both conductor ranges and both ordinate signs,
and handles the upper endpoint `σ = 1` because no zero in `IsZeroSet` has
real part at least one.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: small conductor range with nonnegative ordinate. For a primitive
character whose modulus is at most the height, the zero density estimate with
logarithm power twenty-two holds on the half open real part threshold interval
from one half to one, for zeros with nonnegative imaginary part. -/
theorem leaf_ramachandra_small_conductor_positive :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- LEAF: small conductor range with negative ordinate. The same zero density
estimate on the small conductor range and half open threshold interval, now
for zeros with strictly negative imaginary part. -/
theorem leaf_ramachandra_small_conductor_negative :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- LEAF: moderate conductor range with nonnegative ordinate. For a primitive
character whose modulus lies between the height and its square, the zero
density estimate holds on the half open threshold interval for zeros with
nonnegative imaginary part. -/
theorem leaf_ramachandra_large_conductor_positive :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- LEAF: moderate conductor range with negative ordinate. The same estimate
on the range from the height to its square and the half open threshold
interval, for zeros with strictly negative imaginary part. -/
theorem leaf_ramachandra_large_conductor_negative :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → T ≤ (q : ℝ) → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ico (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  sorry

/-- Assembly of the moderate conductor density leaf from the four pieces:
small and moderate conductor ranges, and nonnegative and negative ordinates.
The remaining endpoint at threshold one has an empty filtered zero set. -/
theorem leaf_ramachandra_moderate_conductor_density_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T ^ 2 →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) 1 →
          (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨D1, hD1, h1⟩ := leaf_ramachandra_small_conductor_positive
  obtain ⟨D2, hD2, h2⟩ := leaf_ramachandra_small_conductor_negative
  obtain ⟨D3, hD3, h3⟩ := leaf_ramachandra_large_conductor_positive
  obtain ⟨D4, hD4, h4⟩ := leaf_ramachandra_large_conductor_negative
  have hD12 : 0 ≤ D1 + D2 := by linarith
  have hD34 : 0 ≤ D3 + D4 := by linarith
  refine ⟨max (D1 + D2) (D3 + D4), le_max_of_le_left hD12, ?_⟩
  intro q _ χ hχ T hT hqT2 Z hZ σ hσ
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
  change (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
    max (D1 + D2) (D3 + D4) * R
  by_cases hσ1 : σ = 1
  · subst σ
    have hfilter : Z.filter (fun ρ : ℂ => (1 : ℝ) ≤ ρ.re) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ρ hρ hle
      have hlt : ρ.re < 1 := ((hZ ρ).mp hρ).2.2.1
      linarith
    rw [hfilter, Finset.sum_empty]
    exact mul_nonneg (le_max_of_le_left hD12) hR0
  · have hσlt : σ < 1 := lt_of_le_of_ne hσ.2 hσ1
    have hσIco : σ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨hσ.1, hσlt⟩
    by_cases hq : (q : ℝ) ≤ T
    · have hpos : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D1 * R :=
        h1 q χ hχ T hT hq Z hZ σ hσIco
      have hneg : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D2 * R :=
        h2 q χ hχ T hT hq Z hZ σ hσIco
      have hsplit : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) =
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) +
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Z.filter (fun ρ => σ ≤ ρ.re))
          (fun ρ : ℂ => 0 ≤ ρ.im) (fun ρ => (mult χ ρ : ℝ))]
        simp only [not_le]
      calc
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
            = (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
                (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) +
              (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
                (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) := hsplit
        _ ≤ D1 * R + D2 * R := add_le_add hpos hneg
        _ = (D1 + D2) * R := by ring
        _ ≤ max (D1 + D2) (D3 + D4) * R :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
    · have hqge : T ≤ (q : ℝ) := le_of_lt (lt_of_not_ge hq)
      have hpos : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤ D3 * R :=
        h3 q χ hχ T hT hqge hqT2 Z hZ σ hσIco
      have hneg : (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) ≤ D4 * R :=
        h4 q χ hχ T hT hqge hqT2 Z hZ σ hσIco
      have hsplit : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) =
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) +
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Z.filter (fun ρ => σ ≤ ρ.re))
          (fun ρ : ℂ => 0 ≤ ρ.im) (fun ρ => (mult χ ρ : ℝ))]
        simp only [not_le]
      calc
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
            = (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
                (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) +
              (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
                (fun ρ => ρ.im < 0), (mult χ ρ : ℝ)) := hsplit
        _ ≤ D3 * R + D4 * R := add_le_add hpos hneg
        _ = (D3 + D4) * R := by ring
        _ ≤ max (D1 + D2) (D3 + D4) * R :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hR0

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
