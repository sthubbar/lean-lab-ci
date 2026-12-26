/-
Split of `leaf_wuHux_zero_free` into three leaves: the zero free bound at
bounded height, the zero free bound at large height, and the elementary
positivity and monotonicity of the logarithmic denominator. No new
definition; AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: bounded heights. Every nontrivial zero of zeta with `|Im rho| <= 3`
stays a fixed positive distance from the line `Re s = 1`, because there is no
zero on that line and the zeros in the closed strip up to height three form a
compact set. -/
theorem leaf_wuHux_zero_free_small :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 3 → ρ.re ≤ 1 - c := by
  classical
  have hfinite :
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3}.Finite := by
    have hrectangle := (IsCompact.reProdIm (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
      (isCompact_Icc : IsCompact (Set.Icc (-3 : ℝ) 3))).inter_riemannZetaZeros_finite
    apply hrectangle.subset
    intro ρ hρ
    exact ⟨⟨⟨hρ.2.1.le, hρ.2.2.1.le⟩, abs_le.mp hρ.2.2.2⟩, hρ.1⟩
  let S := hfinite.toFinset
  have hmem (ρ : ℂ) :
      ρ ∈ S ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3 := by
    simp [S]
  by_cases hS : S.Nonempty
  · obtain ⟨ρ, hρ, hmax⟩ := S.exists_max_image Complex.re hS
    refine ⟨1 - ρ.re, sub_pos.mpr ((hmem ρ).1 hρ).2.2.1, ?_⟩
    intro w hw hw0 hw1 hw3
    have hwmax := hmax w ((hmem w).2 ⟨hw, hw0, hw1, hw3⟩)
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ρ hρ hρ0 hρ1 hρ3
    exact (hS ⟨ρ, (hmem ρ).2 ⟨hρ, hρ0, hρ1, hρ3⟩⟩).elim

/-- LEAF: large heights. The Vinogradov Korobov zero free region in the shape
needed here: above height three every nontrivial zero of zeta satisfies the
stated reciprocal-logarithm bound. -/
theorem leaf_wuHux_zero_free_large :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      3 < |ρ.im| →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- LEAF: denominator control. The logarithmic denominator is positive at
height zero and is nondecreasing for nonnegative heights, so its value at zero
is a uniform positive lower bound. -/
theorem leaf_wuHux_zero_free_denom :
    0 < Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3) ∧
    ∀ t : ℝ, 0 ≤ t →
      Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3) ≤
        Real.log (t + 3) ^ ((2 : ℝ) / 3) *
          Real.log (Real.log (t + 3)) ^ ((1 : ℝ) / 3) := by
  have hlog₃ : 1 < log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hlog₃_pos : 0 < log 3 := zero_lt_one.trans hlog₃
  have hloglog₃_pos : 0 < log (log 3) := Real.log_pos hlog₃
  constructor
  · simpa only [zero_add] using
      mul_pos (Real.rpow_pos_of_pos hlog₃_pos (2 / 3))
        (Real.rpow_pos_of_pos hloglog₃_pos (1 / 3))
  · intro t ht
    simp only [zero_add]
    have hlog : log 3 ≤ log (t + 3) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hloglog : log (log 3) ≤ log (log (t + 3)) :=
      Real.log_le_log hlog₃_pos hlog
    exact mul_le_mul (Real.rpow_le_rpow hlog₃_pos.le hlog (by norm_num))
      (Real.rpow_le_rpow hloglog₃_pos.le hloglog (by norm_num))
      (Real.rpow_nonneg hloglog₃_pos.le _) (Real.rpow_nonneg (hlog₃_pos.le.trans hlog) _)

/-- Assembly of the zero free region from the bounded-height leaf, the
large-height leaf and the denominator control leaf. -/
theorem leaf_wuHux_zero_free_split :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨c1, hc1, hsmall⟩ := leaf_wuHux_zero_free_small
  obtain ⟨c2, hc2, hlarge⟩ := leaf_wuHux_zero_free_large
  obtain ⟨hD0pos, hD0mono⟩ := leaf_wuHux_zero_free_denom
  let D0 : ℝ := Real.log ((0 : ℝ) + 3) ^ ((2 : ℝ) / 3) *
    Real.log (Real.log ((0 : ℝ) + 3)) ^ ((1 : ℝ) / 3)
  have hcpos : 0 < min (c1 * D0) c2 := lt_min (mul_pos hc1 hD0pos) hc2
  refine ⟨min (c1 * D0) c2, hcpos, ?_⟩
  intro ρ hzero hre0 hre1
  have him0 : 0 ≤ |ρ.im| := abs_nonneg _
  have hDpos : 0 < Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) :=
    lt_of_lt_of_le hD0pos (by simpa only [D0] using hD0mono |ρ.im| him0)
  by_cases hle : |ρ.im| ≤ 3
  · have hbound := hsmall ρ hzero hre0 hre1 hle
    have hfirst : min (c1 * D0) c2 ≤ c1 * D0 := min_le_left _ _
    have hmono : D0 ≤ Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) :=
      hD0mono |ρ.im| him0
    have hmul : c1 * D0 ≤ c1 * (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hmono hc1.le
    have hdiv : min (c1 * D0) c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) ≤ c1 := by
      rw [div_le_iff₀ hDpos]
      exact hfirst.trans hmul
    linarith
  · have hgt : 3 < |ρ.im| := lt_of_not_ge hle
    have hbound := hlarge ρ hzero hre0 hre1 hgt
    have hdiv : min (c1 * D0) c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) ≤
        c2 / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_right (min_le_right _ _) hDpos.le
    linarith

end LeanLab.Cai2002
