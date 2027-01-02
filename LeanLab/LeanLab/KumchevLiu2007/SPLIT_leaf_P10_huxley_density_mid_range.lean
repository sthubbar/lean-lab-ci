import LeanLab.KumchevLiu2007.SPLIT_leaf_P10_huxley_density

/-!
Split of the middle-range zero-density leaf for one primitive character. The
range from one half to three quarters is divided at five eighths into two
strictly smaller range estimates, which the assembly combines with one common
constant and one common logarithm exponent. Both leaves carry sorry. AI wrote
the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: the middle-range zero-density estimate on the lower half of the
middle range, `σ ∈ [1 / 2, 5 / 8]`. It bounds the multiplicity-weighted count
of zeros with real part at least `σ` and height at most `T` by the common power
of `Real.log ((q : ℝ) * T)` times `((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))`. -/
theorem leaf_P10_huxley_density_mid_range_lower :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 8 : ℝ) →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-- LEAF: the middle-range zero-density estimate on the upper half of the
middle range, `σ ∈ [5 / 8, 3 / 4]`. It bounds the same filtered zero count by
the common power of `Real.log ((q : ℝ) * T)` times
`((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))`, over real parts from five eighths to
three quarters. -/
theorem leaf_P10_huxley_density_mid_range_upper :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (5 / 8 : ℝ) (3 / 4 : ℝ) →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

private lemma huxley_log_rpow_le_mid {x d e : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hde : e ≤ d) :
    Real.log x ^ e ≤ Real.log 2 ^ (-d) * Real.log x ^ d := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hscale : (1 : ℝ) ≤ Real.log 2 ^ (-d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlog2pos hlog2le (by linarith)
  by_cases h1 : (1 : ℝ) ≤ Real.log x
  · have hpow : Real.log x ^ e ≤ Real.log x ^ d :=
      Real.rpow_le_rpow_of_exponent_le h1 hde
    have hpow0 : 0 ≤ Real.log x ^ d := Real.rpow_nonneg hlogx.le d
    calc Real.log x ^ e ≤ Real.log x ^ d := hpow
      _ = 1 * Real.log x ^ d := (one_mul _).symm
      _ ≤ Real.log 2 ^ (-d) * Real.log x ^ d :=
          mul_le_mul_of_nonneg_right hscale hpow0
  · push_neg at h1
    have hpow1 : Real.log x ^ e ≤ 1 := Real.rpow_le_one hlogx.le h1.le he
    have hbase : Real.log 2 ^ d ≤ Real.log x ^ d :=
      Real.rpow_le_rpow hlog2pos.le hlog2x hd
    have hmul : Real.log 2 ^ (-d) * Real.log 2 ^ d = 1 := by
      rw [← Real.rpow_add hlog2pos]
      rw [show -d + d = 0 by ring, Real.rpow_zero]
    have hone : (1 : ℝ) ≤ Real.log 2 ^ (-d) * Real.log x ^ d := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hlog2pos.le (-d))
    exact le_trans hpow1 hone

private lemma huxley_mul_log_le_mid {x M C d e : ℝ} (hx : 2 ≤ x) (hC : 0 ≤ C) (hCM : C ≤ M)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : e ≤ d) :
    C * Real.log x ^ e ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
  have h1 := huxley_log_rpow_le_mid hx hd he hde
  have hsc : 0 ≤ Real.log 2 ^ (-d) := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hpow : 0 ≤ Real.log x ^ d := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc C * Real.log x ^ e ≤ C * (Real.log 2 ^ (-d) * Real.log x ^ d) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = C * Real.log 2 ^ (-d) * Real.log x ^ d := by ring
    _ ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
        apply mul_le_mul_of_nonneg_right _ hpow
        exact mul_le_mul_of_nonneg_right hCM hsc

/-- The middle-range estimate follows from the two half-range leaves: split at
five eighths, compare each leaf exponent with the common maximum exponent
through the elementary logarithm power bound, and choose the common constant. -/
theorem leaf_P10_huxley_density_mid_range_split :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4 : ℝ) →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  obtain ⟨D1, d1, hD1, hd1, hlow⟩ := leaf_P10_huxley_density_mid_range_lower
  obtain ⟨D2, d2, hD2, hd2, hhigh⟩ := leaf_P10_huxley_density_mid_range_upper
  set d : ℝ := max d1 d2 with hd_def
  set M : ℝ := max D1 D2 with hM_def
  set D : ℝ := M * Real.log 2 ^ (-d) with hD_def
  have hd0 : 0 ≤ d := by rw [hd_def]; exact le_trans hd1 (le_max_left _ _)
  have hM0 : 0 ≤ M := by rw [hM_def]; exact le_trans hD1 (le_max_left _ _)
  have hD0 : 0 ≤ D :=
    mul_nonneg hM0 (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  refine ⟨D, d, hD0, hd0, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hx : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hT0 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hx0 : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hle12 : d1 ≤ d := by rw [hd_def]; exact le_max_left _ _
  have hle22 : d2 ≤ d := by rw [hd_def]; exact le_max_right _ _
  have hD12 : D1 ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hD22 : D2 ≤ M := by rw [hM_def]; exact le_max_right _ _
  have hmono1 : D1 * Real.log ((q : ℝ) * T) ^ d1 ≤
      D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le_mid (x := (q : ℝ) * T) hx hD1 hD12 hd0 hd1 hle12
  have hmono2 : D2 * Real.log ((q : ℝ) * T) ^ d2 ≤
      D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le_mid (x := (q : ℝ) * T) hx hD2 hD22 hd0 hd2 hle22
  by_cases hmid : σ ≤ 5 / 8
  · have hb := hlow q χ hχ T hT Z hZ σ ⟨hσ.1, hmid⟩
    calc (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
        ≤ D1 * Real.log ((q : ℝ) * T) ^ d1 *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := hb
      _ = (D1 * Real.log ((q : ℝ) * T) ^ d1) *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by ring
      _ ≤ (D * Real.log ((q : ℝ) * T) ^ d) *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
          mul_le_mul_of_nonneg_right hmono1 (Real.rpow_nonneg hx0.le _)
      _ = D * Real.log ((q : ℝ) * T) ^ d *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by ring
  · push_neg at hmid
    have hb := hhigh q χ hχ T hT Z hZ σ ⟨le_of_lt hmid, hσ.2⟩
    calc (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ))
        ≤ D2 * Real.log ((q : ℝ) * T) ^ d2 *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := hb
      _ = (D2 * Real.log ((q : ℝ) * T) ^ d2) *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by ring
      _ ≤ (D * Real.log ((q : ℝ) * T) ^ d) *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
          mul_le_mul_of_nonneg_right hmono2 (Real.rpow_nonneg hx0.le _)
      _ = D * Real.log ((q : ℝ) * T) ^ d *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10
