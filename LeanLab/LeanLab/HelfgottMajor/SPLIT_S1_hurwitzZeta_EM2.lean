import LeanLab.HelfgottMajor.SPLIT_S1_LFunction_EM2
import Mathlib.MeasureTheory.Function.Floor

/-!
# Split of `LEAF_hurwitzZeta_EM2_bound`, burst 20261129 S1, step EM2-split-p2

The leaf `LEAF_hurwitzZeta_EM2_bound` of `SPLIT_S1_LFunction_EM2` is the two term Euler
Maclaurin formula for one Hurwitz zeta function `ζ(s, α)`, `0 < α ≤ 1`, with its remainder
bound. It splits into the identity and the bound.

* LEAF MEDIUM `LEAF_hurwitzZeta_EM2_eq`: the identity
  `ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
  - s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`, for `Re s > 0`, `s ≠ 1`, Edwards, Riemann's
  Zeta Function, Chapter 6, and Titchmarsh Section 2.1 display 2.1.5, written after the
  substitution `u ↦ u + α` in the remainder integral.
* PROVED `norm_EM2_shift_int_le`: from `|B₂| ≤ 1/6`, the remainder integral is at most
  `c^(-σ-1) / (6 (σ+1))`, the shifted analogue of `Feed1122ZetaLowBox.norm_EM2_int_le`.
* PROVED `LEAF_hurwitzZeta_EM2_bound_of`: the parent statement, character for character.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex HurwitzZeta Set MeasureTheory

/-- LEAF: the two term Euler Maclaurin identity for `ζ(s, α)`, `0 < α ≤ 1`, `Re s > 0`, `s ≠ 1`:
`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12
- s(s+1)/2 ∫_{N+α}^∞ B₂({u-α}) u^(-s-2) du`, `B₂(y) = y² - y + 1/6`. Edwards, Riemann's Zeta
Function, Chapter 6; Titchmarsh Section 2.1 display 2.1.5 shifted by `α`, first for `Re s > 1`
from `hasSum_hurwitzZeta_of_one_lt_re`, then by analytic continuation. The case `α = 1`,
`N = 0` is the proved `Feed1122ZetaLowBox.riemannZeta_eq_EM2`. Class MEDIUM. -/
theorem LEAF_hurwitzZeta_EM2_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  sorry

/-- The shifted remainder integral is at most `c^(-σ-1) / (6 (σ+1))`, from `|B₂| ≤ 1/6` and
`∫_c^∞ u^(-σ-2) du = c^(-σ-1)/(σ+1)`; the argument of `Feed1122ZetaLowBox.norm_EM2_int_le`
with `Ioi c` in place of `Ioi 1`. -/
theorem norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx

/-- Assembly, burst 20261129 S1 EM2-split-p2: the statement of `LEAF_hurwitzZeta_EM2_bound`
character for character, from the identity `LEAF_hurwitzZeta_EM2_eq` and the bound
`norm_EM2_shift_int_le` at `c = N + α`. -/
theorem LEAF_hurwitzZeta_EM2_bound_of {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) :
    ‖hurwitzZeta (α : UnitAddCircle) s -
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ * ((N : ℝ) + α) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [LEAF_hurwitzZeta_EM2_eq hα0 hα1 hs h1 N, sub_sub_cancel_left, norm_neg, norm_mul,
    norm_div, norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hc : (0 : ℝ) < (N : ℝ) + α := by positivity
  have hb := norm_EM2_shift_int_le (α := α) hc (s := s) (by linarith)
  have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
  refine (mul_le_mul_of_nonneg_left hb hnn).trans (le_of_eq ?_)
  have hp : s.re + 1 ≠ 0 := by linarith
  field_simp
  ring

example : type_of% @LEAF_hurwitzZeta_EM2_bound_of = type_of% @LEAF_hurwitzZeta_EM2_bound := rfl

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
