/-
The exact validity range of the optimized scale on P0029 page 27.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BhowmikGrimmelt2026

/-- With eta equal to R to minus one quarter, the scale condition has the printed range. -/
theorem optimized_scale_iff673 {X R : ℝ} (hX : 0 ≤ X) (hR : 0 < R) :
    10 * R ^ 2 ≤ R ^ (-(1 / 4) : ℝ) * X ↔ R ≤ (X / 10) ^ (4 / 9 : ℝ) := by
  have hp : 0 < R ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR _
  have he : R ^ 2 * R ^ (1 / 4 : ℝ) = R ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    norm_num
  have hbudget : (10 * R ^ 2 ≤ R ^ (-(1 / 4) : ℝ) * X) ↔
      R ^ (9 / 4 : ℝ) ≤ X / 10 := by
    rw [Real.rpow_neg hR.le, inv_mul_eq_div, le_div_iff₀ hp,
      mul_assoc, he, le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    constructor <;> intro h <;> nlinarith only [h]
  have hroot : (R ≤ (X / 10) ^ (4 / 9 : ℝ)) ↔ R ^ (9 / 4 : ℝ) ≤ X / 10 := by
    convert Real.le_rpow_inv_iff_of_pos hR.le
      (div_nonneg hX (by norm_num : (0 : ℝ) ≤ 10)) (by norm_num : (0 : ℝ) < 9 / 4) using 1 <;>
      norm_num
  exact hbudget.trans hroot.symm

open Filter Asymptotics
open scoped Topology

/-- The proposed main scale is little-o of the heuristic size of the other-arc energy.
This compares scales suggested by pages 26 and 27, displays 7.5 and 7.8. -/
theorem other_arcs_scale_gap405 {ϑ : ℝ} (hϑ : ϑ < 2 / 5) :
    (fun X : ℕ => (10 * ((X : ℝ) ^ ϑ) ^ 2 / X) ^ 4 *
      (X : ℝ) ^ 3 * Real.log X ^ 5)
      =o[atTop] (fun X : ℕ => (X : ℝ) ^ 3 / ((X : ℝ) ^ ϑ) ^ 2) := by
  suffices h :
      (fun x : ℝ => (10 * (x ^ ϑ) ^ 2 / x) ^ 4 * x ^ 3 * Real.log x ^ 5)
        =o[atTop] (fun x : ℝ => x ^ 3 / (x ^ ϑ) ^ 2) from
    h.comp_tendsto tendsto_natCast_atTop_atTop
  have hlog : (fun x : ℝ => Real.log x ^ 5) =o[atTop] (fun x : ℝ => x ^ (4 - 10 * ϑ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (↑(5 : ℕ)) (show 0 < 4 - 10 * ϑ by linarith)
  have hbase := hlog.mul_isBigO (isBigO_refl (fun x : ℝ => x ^ (8 * ϑ - 1)) atTop)
  have hscaled := hbase.const_mul_left (10 ^ 4 : ℝ)
  refine hscaled.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpow : x ^ (8 * ϑ - 1) = (x ^ ϑ) ^ 8 * x⁻¹ := by
      rw [show 8 * ϑ - 1 = ϑ * (8 : ℕ) + (-1) by push_cast; ring,
        Real.rpow_add hx, Real.rpow_mul hx.le, Real.rpow_natCast, Real.rpow_neg_one]
    rw [hpow]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx, show 4 - 10 * ϑ + (8 * ϑ - 1) = (3 : ℕ) - ϑ * (2 : ℕ) by
      push_cast; ring, Real.rpow_sub hx, Real.rpow_mul hx.le, Real.rpow_natCast,
      Real.rpow_natCast]


/-- The minimum smoothing scale in display 7.5 is admissible for all sufficiently
large natural cutoffs when theta is below one half. Page 26. -/
theorem minimum_scale_admissible405 {ϑ : ℝ} (hϑ : ϑ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop,
      2 ≤ X ∧
      let R := (X : ℝ) ^ ϑ
      let η := 10 * R ^ 2 / (X : ℝ)
      0 < η ∧ η ≤ 1 ∧ 10 * R ^ 2 = η * X := by
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - 2 * ϑ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1 - 2 * ϑ by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop (10 : ℝ)]
    with X hX hlarge
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hR : 0 < (X : ℝ) ^ ϑ := Real.rpow_pos_of_pos hXpos ϑ
  have hratio : (X : ℝ) ^ (1 - 2 * ϑ) = (X : ℝ) / ((X : ℝ) ^ ϑ) ^ 2 := by
    rw [show 2 * ϑ = ϑ * (2 : ℕ) by push_cast; ring, Real.rpow_sub hXpos,
      Real.rpow_one, Real.rpow_mul hXpos.le, Real.rpow_natCast]
  rw [hratio] at hlarge
  refine ⟨hX, by positivity, (div_le_one hXpos).mpr
    ((le_div_iff₀ (by positivity)).mp hlarge), ?_⟩
  field_simp

/-- At the minimum scale, the explicit remainder in display 7.5 divided by eta squared
tends to infinity for every fixed decay exponent. Page 26. -/
theorem farey_remainder_ratio_at_min_scale405 {ϑ : ℝ} (hϑ : ϑ < 1 / 2) (A : ℝ) :
    Tendsto (fun X : ℕ =>
      ((X : ℝ) ^ ϑ) ^ 2 * ((10 : ℝ) ^ (-A)) /
        (10 * ((X : ℝ) ^ ϑ) ^ 2 / X) ^ 2) atTop atTop := by
  suffices h : Tendsto (fun x : ℝ =>
      (x ^ ϑ) ^ 2 * ((10 : ℝ) ^ (-A)) / (10 * (x ^ ϑ) ^ 2 / x) ^ 2)
      atTop atTop from h.comp tendsto_natCast_atTop_atTop
  have hcoef : 0 < (10 : ℝ) ^ (-A) / 100 := by positivity
  have hpow := tendsto_rpow_atTop (show 0 < 2 - 2 * ϑ by linarith)
  apply ((tendsto_const_mul_atTop_of_pos hcoef).2 hpow).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : (x ^ ϑ) ^ 2 = x ^ (2 * ϑ) := by
    rw [mul_comm (2 : ℝ) ϑ, Real.rpow_mul hx.le, ← Real.rpow_two]
  rw [hpow, Real.rpow_sub hx, Real.rpow_two]
  have hxpow := Real.rpow_pos_of_pos hx (2 * ϑ)
  field_simp
  norm_num

#print axioms other_arcs_scale_gap405
#print axioms minimum_scale_admissible405
#print axioms farey_remainder_ratio_at_min_scale405

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.optimized_scale_iff673
