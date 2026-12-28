import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_high_density

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF. Lower-range positive-ordinate separated zero count: for a primitive
character and a finite set of zeros in the strip with nonnegative ordinates at
least one apart, the multiplicity sum above a threshold in the lower real-part
range is bounded by one absolute constant times the thirteenth logarithm power
and the power factor. -/
theorem leaf_separated_high_density_positive_low :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        (∀ ρ ∈ R, 0 ≤ ρ.im) →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) (11 / 12 : ℝ) →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- LEAF. Upper-range positive-ordinate separated zero count: for a primitive
character and a finite set of zeros in the strip with nonnegative ordinates at
least one apart, the multiplicity sum above a threshold strictly below one in
the upper real-part range is bounded by one absolute constant times the
thirteenth logarithm power and the power factor. -/
theorem leaf_separated_high_density_positive_high :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        (∀ ρ ∈ R, 0 ≤ ρ.im) →
        ∀ σ : ℝ, σ ∈ Set.Ico (11 / 12 : ℝ) 1 →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- LEAF. Lower-range negative-ordinate separated zero count: for a primitive
character and a finite set of zeros in the strip with strictly negative
ordinates at least one apart, the multiplicity sum above a threshold in the
lower real-part range is bounded by one absolute constant times the thirteenth
logarithm power and the power factor. -/
theorem leaf_separated_high_density_negative_low :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        (∀ ρ ∈ R, ρ.im < 0) →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) (11 / 12 : ℝ) →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- LEAF. Upper-range negative-ordinate separated zero count: for a primitive
character and a finite set of zeros in the strip with strictly negative
ordinates at least one apart, the multiplicity sum above a threshold strictly
below one in the upper real-part range is bounded by one absolute constant
times the thirteenth logarithm power and the power factor. -/
theorem leaf_separated_high_density_negative_high :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        (∀ ρ ∈ R, ρ.im < 0) →
        ∀ σ : ℝ, σ ∈ Set.Ico (11 / 12 : ℝ) 1 →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  sorry

/-- Assembly of the separated high-density zero count from the four ordinate
and real-part range pieces, with the endpoint at one handled by the empty
filtered zero set. -/
theorem leaf_separated_high_density_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ R : Finset ℂ,
        (∀ ρ ∈ R, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ z ∈ R, ∀ w ∈ R, z ≠ w → 1 ≤ |z.im - w.im|) →
        ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
          (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
            C * (Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
              ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)) := by
  obtain ⟨Cpp, hCpp, hpp⟩ := leaf_separated_high_density_positive_low
  obtain ⟨Cph, hCph, hph⟩ := leaf_separated_high_density_positive_high
  obtain ⟨Cnp, hCnp, hnp⟩ := leaf_separated_high_density_negative_low
  obtain ⟨Cnh, hCnh, hnh⟩ := leaf_separated_high_density_negative_high
  let C : ℝ := Cpp + Cph + Cnp + Cnh
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ T hT R hRzero hRsep σ hσ
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqT : 2 ≤ (q : ℝ) * T := by
    calc
      (2 : ℝ) = 1 * 2 := by norm_num
      _ ≤ (q : ℝ) * T := mul_le_mul hq hT (by norm_num) (by linarith)
  have hbase0 : (0 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by linarith)
  let B : ℝ := Real.log ((q : ℝ) * T) ^ (13 : ℝ) *
    ((q : ℝ) * T) ^ (2 * (1 - σ) / σ)
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hbase0 _)
  by_cases hσ1 : σ = 1
  · subst σ
    have hfilter : R.filter (fun ρ : ℂ => (1 : ℝ) ≤ ρ.re) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro ρ hρ hle
      have hlt : ρ.re < 1 := (hRzero ρ hρ).2.2.1
      linarith
    rw [hfilter, Finset.sum_empty]
    change 0 ≤ C * B
    exact mul_nonneg hC hB0
  · have hσlt : σ < 1 := lt_of_le_of_ne hσ.2 hσ1
    let Rpos : Finset ℂ := R.filter (fun ρ => 0 ≤ ρ.im)
    let Rneg : Finset ℂ := R.filter (fun ρ => ρ.im < 0)
    have hzpos : ∀ ρ ∈ Rpos,
        χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      exact hRzero ρ (Finset.mem_filter.mp hρ).1
    have hzneg : ∀ ρ ∈ Rneg,
        χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      exact hRzero ρ (Finset.mem_filter.mp hρ).1
    have hspos : ∀ z ∈ Rpos, ∀ w ∈ Rpos, z ≠ w → 1 ≤ |z.im - w.im| := by
      intro z hz w hw hzw
      exact hRsep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hzw
    have hsneg : ∀ z ∈ Rneg, ∀ w ∈ Rneg, z ≠ w → 1 ≤ |z.im - w.im| := by
      intro z hz w hw hzw
      exact hRsep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1 hzw
    have hsignpos : ∀ ρ ∈ Rpos, 0 ≤ ρ.im := by
      intro ρ hρ
      exact (Finset.mem_filter.mp hρ).2
    have hsignneg : ∀ ρ ∈ Rneg, ρ.im < 0 := by
      intro ρ hρ
      exact (Finset.mem_filter.mp hρ).2
    have hsplit :
        (∑ ρ ∈ R.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) =
          (∑ ρ ∈ Rpos.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) +
            (∑ ρ ∈ Rneg.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) := by
      have h := Finset.sum_filter_add_sum_filter_not
        (R.filter (fun ρ => σ ≤ ρ.re)) (fun ρ : ℂ => 0 ≤ ρ.im)
        (fun ρ => (mult χ ρ : ℝ))
      have hp : (R.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ : ℂ => 0 ≤ ρ.im) =
          Rpos.filter (fun ρ => σ ≤ ρ.re) := by
        ext ρ
        simp only [Finset.mem_filter, Rpos]
        constructor
        · rintro ⟨⟨hR, hσ'⟩, him⟩
          exact ⟨⟨hR, him⟩, hσ'⟩
        · rintro ⟨⟨hR, him⟩, hσ'⟩
          exact ⟨⟨hR, hσ'⟩, him⟩
      have hn : (R.filter (fun ρ => σ ≤ ρ.re)).filter
            (fun ρ : ℂ => ¬ 0 ≤ ρ.im) =
          Rneg.filter (fun ρ => σ ≤ ρ.re) := by
        ext ρ
        simp only [Finset.mem_filter, Rneg]
        constructor
        · rintro ⟨⟨hR, hσ'⟩, hnot⟩
          exact ⟨⟨hR, not_le.mp hnot⟩, hσ'⟩
        · rintro ⟨⟨hR, him⟩, hσ'⟩
          exact ⟨⟨hR, hσ'⟩, not_le.mpr him⟩
      rw [hp, hn] at h
      exact h.symm
    by_cases hmid : σ ≤ (11 / 12 : ℝ)
    · have hσlow : σ ∈ Set.Icc (5 / 6 : ℝ) (11 / 12 : ℝ) := ⟨hσ.1, hmid⟩
      have hp := hpp q χ hχ T hT Rpos hzpos hspos hsignpos σ hσlow
      have hn := hnp q χ hχ T hT Rneg hzneg hsneg hsignneg σ hσlow
      rw [hsplit]
      calc
        (∑ ρ ∈ Rpos.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) +
            (∑ ρ ∈ Rneg.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
            ≤ Cpp * B + Cnp * B := add_le_add hp hn
        _ = (Cpp + Cnp) * B := by ring
        _ ≤ C * B := by
            apply mul_le_mul_of_nonneg_right _ hB0
            dsimp only [C]
            linarith
    · have hσhigh : σ ∈ Set.Ico (11 / 12 : ℝ) 1 :=
        ⟨le_of_lt (lt_of_not_ge hmid), hσlt⟩
      have hp := hph q χ hχ T hT Rpos hzpos hspos hsignpos σ hσhigh
      have hn := hnh q χ hχ T hT Rneg hzneg hsneg hsignneg σ hσhigh
      rw [hsplit]
      calc
        (∑ ρ ∈ Rpos.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) +
            (∑ ρ ∈ Rneg.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
            ≤ Cph * B + Cnh * B := add_le_add hp hn
        _ = (Cph + Cnh) * B := by ring
        _ ≤ C * B := by
            apply mul_le_mul_of_nonneg_right _ hB0
            dsimp only [C]
            linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
