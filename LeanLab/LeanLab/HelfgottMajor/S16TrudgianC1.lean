import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The coefficient C1 of Trudgian's Table 1 from his display 4.11, ROUTE BURST S16, unit onesided

Source: Trudgian, Math. Comp. 84, 2015, 1439 to 1450, display 4.11 on journal page 1447 and the
choice `p = -η/12` made after display 4.12; Table 1 on journal page 1440. The coefficient of
`log kT` in display 4.11 is `(1/2 - p) / (π log ((1 + η - p) / (1/2 + η)))`.

PROVED here: at `η = 0.20`, `p = -1/60` the coefficient lies in `(0.297, 0.298]`, and at
`η = 0.25`, `p = -1/48` it lies in `(0.314, 0.315]`. So the journal entries `C1 = 0.298` and
`C1 = 0.315` of Table 1 are display 4.11 rounded up, and the value `0.300`, twice the `0.15` of
book display 3.95, is not what display 4.11 gives at `η = 0.20` with `p = -η/12`.
This checks the table against the paper's own formula; it does not touch the reported gap in the
proof of Theorem 1.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TrudgianC1

/-- `0.55278 ≤ log (73/42) ≤ 0.55280`, from `73/42 = 2 (1 - 11/84)`, the nine digit bounds for
`log 2` and six terms of the series of `log (1 - x)` with its remainder. Proved. -/
lemma log_73_42 : (0.55278 : ℝ) ≤ Real.log (2 * (1 - 11 / 84)) ∧
    Real.log (2 * (1 - 11 / 84)) ≤ 0.55280 := by
  have hx : |(11 / 84 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 6)
  generalize hL : Real.log (1 - 11 / 84) = L at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 84)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [Real.log_mul (by norm_num) (by norm_num), hL]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith [h.1, h.2]

/-- `0.52734 ≤ log (61/36) ≤ 0.52737`, from `61/36 = 2 (1 - 11/72)`. Proved. -/
lemma log_61_36 : (0.52734 : ℝ) ≤ Real.log (2 * (1 - 11 / 72)) ∧
    Real.log (2 * (1 - 11 / 72)) ≤ 0.52737 := by
  have hx : |(11 / 72 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx 6)
  generalize hL : Real.log (1 - 11 / 72) = L at h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 11 / 72)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [Real.log_mul (by norm_num) (by norm_num), hL]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith [h.1, h.2]

/-- Trudgian 2015, display 4.11 with `p = -η/12`, at `η = 0.20`: the coefficient of `log kT`,
`(1/2 - p) / (π log ((1 + η - p) / (1/2 + η)))` with `p = -1/60`, is above `0.297` and at most
`0.298`, the Table 1 entry. Proved. -/
theorem trudgian_C1_eta020 :
    (0.297 : ℝ) < (1 / 2 - (-(1 / 60))) / (Real.pi * Real.log ((1 + 1 / 5 - (-(1 / 60))) / (1 / 2 + 1 / 5))) ∧
    (1 / 2 - (-(1 / 60))) / (Real.pi * Real.log ((1 + 1 / 5 - (-(1 / 60))) / (1 / 2 + 1 / 5))) ≤
      (0.298 : ℝ) := by
  have e : ((1 : ℝ) + 1 / 5 - (-(1 / 60))) / (1 / 2 + 1 / 5) = 2 * (1 - 11 / 84) := by norm_num
  rw [e]
  obtain ⟨hl1, hl2⟩ := log_73_42
  generalize Real.log (2 * (1 - 11 / 84)) = L at hl1 hl2
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hL0 : (0 : ℝ) < L := by linarith
  have hpos : 0 < Real.pi * L := mul_pos Real.pi_pos hL0
  have hlo : (3.141592 : ℝ) * 0.55278 ≤ Real.pi * L :=
    mul_le_mul hp1.le hl1 (by norm_num) Real.pi_pos.le
  have hhi : Real.pi * L ≤ (3.141593 : ℝ) * 0.55280 :=
    mul_le_mul hp2.le hl2 hL0.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- Trudgian 2015, display 4.11 with `p = -η/12`, at `η = 0.25`: the coefficient of `log kT` with
`p = -1/48` is above `0.314` and at most `0.315`, the Table 1 entry. Proved. -/
theorem trudgian_C1_eta025 :
    (0.314 : ℝ) < (1 / 2 - (-(1 / 48))) / (Real.pi * Real.log ((1 + 1 / 4 - (-(1 / 48))) / (1 / 2 + 1 / 4))) ∧
    (1 / 2 - (-(1 / 48))) / (Real.pi * Real.log ((1 + 1 / 4 - (-(1 / 48))) / (1 / 2 + 1 / 4))) ≤
      (0.315 : ℝ) := by
  have e : ((1 : ℝ) + 1 / 4 - (-(1 / 48))) / (1 / 2 + 1 / 4) = 2 * (1 - 11 / 72) := by norm_num
  rw [e]
  obtain ⟨hl1, hl2⟩ := log_61_36
  generalize Real.log (2 * (1 - 11 / 72)) = L at hl1 hl2
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hL0 : (0 : ℝ) < L := by linarith
  have hpos : 0 < Real.pi * L := mul_pos Real.pi_pos hL0
  have hlo : (3.141592 : ℝ) * 0.52734 ≤ Real.pi * L :=
    mul_le_mul hp1.le hl1 (by norm_num) Real.pi_pos.le
  have hhi : Real.pi * L ≤ (3.141593 : ℝ) * 0.52737 :=
    mul_le_mul hp2.le hl2 hL0.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

end LeanLab.HelfgottMajor.S16TrudgianC1

#print axioms LeanLab.HelfgottMajor.S16TrudgianC1.log_73_42
#print axioms LeanLab.HelfgottMajor.S16TrudgianC1.log_61_36
#print axioms LeanLab.HelfgottMajor.S16TrudgianC1.trudgian_C1_eta020
#print axioms LeanLab.HelfgottMajor.S16TrudgianC1.trudgian_C1_eta025
