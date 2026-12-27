import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy

/-!
Split of `leaf_P10_huxley_density` for one primitive character. The three
leaves separate the total zero count at exponent six fifths, used below one
half, from the large values zero density bound on the middle range and on the
upper range from three quarters to one. The assembly combines the three
estimates with one common constant and one common logarithm exponent.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: the zero-count step below half. This is the total count of zeros of
a primitive character with height at most `T` and multiplicity, bounded by a
power of `Real.log ((q : ℝ) * T)` times `((q : ℝ) * T) ^ (6 / 5 : ℝ)`. It supplies
the range `σ ≤ 1 / 2` after the exponent comparison. -/
theorem leaf_P10_huxley_total_zero_count :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        (∑ ρ ∈ Z, (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ (6 / 5 : ℝ) := by
  sorry

/-- LEAF: the large values zero-density bound on the middle range
`σ ∈ [1 / 2, 3 / 4]`. The number of zeros of a primitive character with real
part at least `σ` and height at most `T`, counted with multiplicity, is at most
`D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))`. -/
theorem leaf_P10_huxley_density_mid_range :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4 : ℝ) →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-- LEAF: the zero-density bound on the upper range `σ ∈ [3 / 4, 1]`. The same
estimate as on the middle range, now for zeros closest to the line
`Re s = 1`, where the exponent `(12 / 5) * (1 - σ)` is at most three fifths. -/
theorem leaf_P10_huxley_density_high_range :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (3 / 4 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  sorry

/-- For `x ≥ 2` and `0 ≤ e ≤ d`, the logarithm power `Real.log x ^ e` is at
most `Real.log 2 ^ (-d)` times `Real.log x ^ d`. This lets one common exponent
dominate every smaller logarithm exponent. -/
private lemma huxley_log_rpow_le {x d e : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d) (he : 0 ≤ e)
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

/-- Dominating one branch bound with a bigger constant and common exponent. -/
private lemma huxley_mul_log_le {x M C d e : ℝ} (hx : 2 ≤ x) (hC : 0 ≤ C) (hCM : C ≤ M)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : e ≤ d) :
    C * Real.log x ^ e ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
  have h1 := huxley_log_rpow_le hx hd he hde
  have hsc : 0 ≤ Real.log 2 ^ (-d) := Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
  have hpow : 0 ≤ Real.log x ^ d := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  calc C * Real.log x ^ e ≤ C * (Real.log 2 ^ (-d) * Real.log x ^ d) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = C * Real.log 2 ^ (-d) * Real.log x ^ d := by ring
    _ ≤ M * Real.log 2 ^ (-d) * Real.log x ^ d := by
        apply mul_le_mul_of_nonneg_right _ hpow
        exact mul_le_mul_of_nonneg_right hCM hsc

set_option maxHeartbeats 1000000 in
theorem leaf_P10_huxley_density_split :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  obtain ⟨D1, d1, hD1, hd1, hzero⟩ := leaf_P10_huxley_total_zero_count
  obtain ⟨D2, d2, hD2, hd2, hmid⟩ := leaf_P10_huxley_density_mid_range
  obtain ⟨D3, d3, hD3, hd3, hhigh⟩ := leaf_P10_huxley_density_high_range
  set d : ℝ := max (max d1 d2) d3 with hd_def
  set M : ℝ := max (max D1 D2) D3 with hM_def
  set D : ℝ := M * Real.log 2 ^ (-d) with hD_def
  have hd0 : 0 ≤ d := by
    rw [hd_def]
    exact le_trans (le_trans hd1 (le_max_left _ _)) (le_max_left _ _)
  have hM0 : 0 ≤ M := by
    rw [hM_def]
    exact le_trans (le_trans hD1 (le_max_left _ _)) (le_max_left _ _)
  have hD0 : 0 ≤ D := by
    rw [hD_def]
    exact mul_nonneg hM0 (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  refine ⟨D, d, hD0, hd0, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hx : (2 : ℝ) ≤ (q : ℝ) * T := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith
  have hx0 : (0 : ℝ) < (q : ℝ) * T := by linarith
  have hx1 : (1 : ℝ) ≤ (q : ℝ) * T := by linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg hx1
  have hle12 : d1 ≤ d := by rw [hd_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hle22 : d2 ≤ d := by rw [hd_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hle32 : d3 ≤ d := by rw [hd_def]; exact le_max_right _ _
  have hD12 : D1 ≤ M := by rw [hM_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hD22 : D2 ≤ M := by rw [hM_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hD32 : D3 ≤ M := by rw [hM_def]; exact le_max_right _ _
  have hmono1 : D1 * Real.log ((q : ℝ) * T) ^ d1 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD1 hD12 hd0 hd1 hle12
  have hmono2 : D2 * Real.log ((q : ℝ) * T) ^ d2 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD2 hD22 hd0 hd2 hle22
  have hmono3 : D3 * Real.log ((q : ℝ) * T) ^ d3 ≤ D * Real.log ((q : ℝ) * T) ^ d := by
    rw [hD_def]
    exact huxley_mul_log_le (x := (q : ℝ) * T) hx hD3 hD32 hd0 hd3 hle32
  by_cases h1 : σ ≤ 1 / 2
  · have hsub : Z.filter (fun ρ => σ ≤ ρ.re) ⊆ Z := Finset.filter_subset (fun ρ : ℂ => σ ≤ ρ.re) Z
    have hsum : (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
        (∑ ρ ∈ Z, (mult χ ρ : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    have hzero' : (∑ ρ ∈ Z, (mult χ ρ : ℝ)) ≤
        D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ (6 / 5 : ℝ) :=
      hzero q χ hχ T hT Z hZ
    have hexp : (6 : ℝ) / 5 ≤ (12 / 5) * (1 - σ) := by
      have hσ1 := hσ.2
      linarith
    have hpow : ((q : ℝ) * T) ^ (6 / 5 : ℝ) ≤
        ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp
    have hmul1 : D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ (6 / 5 : ℝ) ≤
        D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hD1 (Real.rpow_nonneg hlog0 _))
    have hmul2 : D1 * Real.log ((q : ℝ) * T) ^ d1 * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) ≤
        D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) :=
      mul_le_mul_of_nonneg_right hmono1 (Real.rpow_nonneg hx0.le _)
    exact le_trans hsum (le_trans hzero' (le_trans hmul1 hmul2))
  · push_neg at h1
    by_cases h2 : σ ≤ 3 / 4
    · have hmid' := hmid q χ hχ T hT Z hZ σ ⟨le_of_lt h1, h2⟩
      exact le_trans hmid' (mul_le_mul_of_nonneg_right hmono2 (Real.rpow_nonneg hx0.le _))
    · push_neg at h2
      have hhigh' := hhigh q χ hχ T hT Z hZ σ ⟨le_of_lt h2, hσ.2⟩
      exact le_trans hhigh' (mul_le_mul_of_nonneg_right hmono3 (Real.rpow_nonneg hx0.le _))

end LeanLab.KumchevLiu2007.BlockSplit628.P10
