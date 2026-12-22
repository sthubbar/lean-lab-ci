/-
Counterexample to the auxiliary weighted strip estimate for the P0069 pages 22 and 23
contour argument at display 3.36. AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.RealSqrt

namespace LeanLab.BHP1997.StripWeightedInterpolationFalse
open Complex

/-- The exact statement of leaf_weighted_pl_strip is false. The rational function
z divided by 256 minus z satisfies both boundary bounds on the strip from 0 to 128.
The proposed bound fails at real part 64 and imaginary part one quarter. -/
theorem leaf_weighted_pl_strip_false :
    ¬ (∀ (F : ℂ → ℂ) (a b α A B : ℝ)
    (_hab : a < b) (_hα : 0 ≤ α) (_hA : 0 < A) (_hB : 0 < B)
    (_hana : AnalyticOnNhd ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (_hgr : ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * (|s.im| + 1) ^ k)
    (_hleft : ∀ u : ℝ, ‖F ((a : ℂ) + u * I)‖ ≤ A * (|u| + 1) ^ α)
    (_hright : ∀ u : ℝ, ‖F ((b : ℂ) + u * I)‖ ≤ B),
    ∀ σ τ : ℝ, a ≤ σ → σ ≤ b → 1 / 4 ≤ |τ| →
      ‖F ((σ : ℂ) + τ * I)‖ ≤
        2 * (|τ| + 1) ^ (α * (b - σ) / (b - a)) * A ^ ((b - σ) / (b - a)) *
          B ^ ((σ - a) / (b - a))) := by
  intro h
  let F (z : ℂ) := z / (256 - z)
  have hne (z : ℂ) (hz : z.re ≤ 128) : (256 : ℂ) - z ≠ 0 := by
    intro hzero
    have he := congrArg Complex.re hzero
    norm_num at he
    linarith
  have hana : AnalyticOnNhd ℂ F {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 128} := by
    intro z hz
    have hz' : z.re ≤ 128 := hz.2
    have hden := hne z hz'
    unfold F
    fun_prop (disch := exact hden)
  have hnorm (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 128) : ‖F z‖ ≤ 1 := by
    change ‖z / (256 - z)‖ ≤ 1
    rw [norm_div]
    apply (div_le_one (norm_pos_iff.mpr (hne z hz1))).mpr
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have h := pow_le_pow_left₀ hz0 (show z.re ≤ 256 - z.re by linarith) 2
    nlinarith only [h]
  have hgr : ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 128 → ‖F z‖ ≤ C * (|z.im| + 1) ^ k := by
    refine ⟨1, 0, by norm_num, by norm_num, fun z hz0 hz1 => ?_⟩
    simpa only [Real.rpow_zero, mul_one] using hnorm z hz0 hz1
  have hleft (u : ℝ) : ‖F ((0 : ℝ) + u * I)‖ ≤ (1 / 256 : ℝ) * (|u| + 1) ^ (1 : ℝ) := by
    have hden : (256 : ℝ) ≤ ‖(256 : ℂ) - (u : ℂ) * I‖ := by
      simpa using Complex.re_le_norm ((256 : ℂ) - (u : ℂ) * I)
    simp only [Complex.ofReal_zero, zero_add, F, norm_div, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_eq_abs, Real.rpow_one]
    calc
      _ ≤ |u| / 256 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ ≤ _ := by linarith
  have hright (u : ℝ) : ‖F ((128 : ℝ) + u * I)‖ ≤ 1 :=
    hnorm _ (by simp) (by simp)
  have hh := h F 0 128 1 (1 / 256) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hana hgr hleft hright 64 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hb : ‖F ((64 : ℝ) + (1 / 4 : ℝ) * I)‖ < 1 / 4 := by
    have hr : (1 / 256 : ℝ) ^ (1 / 2 : ℝ) = 1 / 16 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    have hw : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
      norm_num
    norm_num [abs_of_nonneg, hr] at hh
    push_cast
    exact hh.trans_lt (by linarith)
  let z : ℂ := (64 : ℝ) + (1 / 4 : ℝ) * I
  have hnum : 64 ≤ ‖z‖ := by simpa [z] using Complex.re_le_norm z
  have hden : ‖(256 : ℂ) - z‖ ≤ 193 := by
    have he : (256 : ℂ) - z = (192 : ℂ) - (1 / 4 : ℝ) * I := by
      dsimp [z]
      push_cast
      ring
    rw [he]
    calc
      _ ≤ ‖(192 : ℂ)‖ + ‖(1 / 4 : ℝ) * I‖ := norm_sub_le _ _
      _ ≤ _ := by norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz : (1 / 4 : ℝ) < ‖F z‖ := by
    change (1 / 4 : ℝ) < ‖z / (256 - z)‖
    rw [norm_div]
    apply (lt_div_iff₀ (norm_pos_iff.mpr (hne z (by norm_num [z])))).mpr
    linarith
  exact (not_lt_of_ge hb.le) hz

end LeanLab.BHP1997.StripWeightedInterpolationFalse
