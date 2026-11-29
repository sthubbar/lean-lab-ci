import LeanLab.ExceptionalSet.SquareWaveSeries722

/-!
P0082 page 370 display 40. Direct integration of the parity square wave.
Endpoint changes have measure zero. Each interval inside one integer cell
therefore has the constant integral prescribed by that cell.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open MeasureTheory

/-- The parity square wave has the constant cell integral, including
both possible jump endpoints. This is the cell calculation for display 40. -/
theorem wave_cell_integral (k : ℤ) (a b : ℝ) (hka : (k : ℝ) ≤ a)
    (hab : a ≤ b) (hbk : b ≤ (k : ℝ) + 1) :
    (∫ t in a..b, (-1 : ℂ) ^ ⌊t⌋) = ((b - a : ℝ) : ℂ) * (-1 : ℂ) ^ k := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      (-1 : ℂ) ^ ⌊t⌋ = (fun _ : ℝ => (-1 : ℂ) ^ k) t := by
    filter_upwards [(Set.countable_singleton b).ae_notMem volume] with t hne ht
    rw [Set.uIoc_of_le hab] at ht
    have htb : t < b := lt_of_le_of_ne ht.2 (by simpa using hne)
    have hfloor : ⌊t⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [ht.1]
    simp only [hfloor]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
    Complex.real_smul]

/-- The box average of the parity wave has the explicit triangular plateau
profile in each integer cell. Source P0082 page 370 display 40. -/
theorem wave_average_formula (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (y : ℝ) :
    ((1 / (2 * Δ) : ℝ) : ℂ) * (∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋) =
      ((min 1 (min (Int.fract y / Δ) ((1 - Int.fract y) / Δ)) : ℝ) : ℂ) *
        (-1 : ℂ) ^ ⌊y⌋ := by
  set k := ⌊y⌋ with hk
  set f := Int.fract y with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hf1 : f < 1 := Int.fract_lt_one y
  have hy : y = (k : ℝ) + f := by rw [hk, hf, Int.floor_add_fract]
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hmeas : Measurable (fun t : ℝ => (-1 : ℂ) ^ ⌊t⌋) :=
    (measurable_of_countable (fun k : ℤ => (-1 : ℂ) ^ k)).comp Int.measurable_floor
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (-1 : ℂ) ^ ⌊t⌋) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    simp only [norm_zpow, norm_neg, norm_one, one_zpow, le_refl]
  have hprev : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ k) := by
    simp only [neg_one_zpow_eq_ite, Int.even_sub_one]
    split_ifs <;> norm_num
  have hnext : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    simp only [neg_one_zpow_eq_ite, Int.even_add_one]
    split_ifs <;> norm_num
  change ((1 / (2 * Δ) : ℝ) : ℂ) * (∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋) =
    ((min 1 (min (f / Δ) ((1 - f) / Δ)) : ℝ) : ℂ) * (-1 : ℂ) ^ k
  by_cases hleft : f ≤ Δ
  · have hmin : min 1 (min (f / Δ) ((1 - f) / Δ)) = f / Δ := by
      rw [min_eq_left (show f / Δ ≤ (1 - f) / Δ by gcongr; linarith),
        min_eq_right ((div_le_one hΔ).mpr hleft)]
    rw [hmin, ← intervalIntegral.integral_add_adjacent_intervals
      (hint (y - Δ) k) (hint k (y + Δ))]
    rw [wave_cell_integral (k - 1) (y - Δ) k
        (by push_cast; linarith) (by linarith) (by push_cast; linarith),
      wave_cell_integral k k (y + Δ) le_rfl (by linarith) (by linarith), hprev]
    rw [hy]
    push_cast
    field_simp [hΔc]
    ring
  · by_cases hright : 1 - Δ ≤ f
    · have hmin : min 1 (min (f / Δ) ((1 - f) / Δ)) = (1 - f) / Δ := by
        rw [min_eq_right (show (1 - f) / Δ ≤ f / Δ by gcongr; linarith),
          min_eq_right ((div_le_one hΔ).mpr (by linarith))]
      rw [hmin, ← intervalIntegral.integral_add_adjacent_intervals
        (hint (y - Δ) ((k : ℝ) + 1)) (hint ((k : ℝ) + 1) (y + Δ))]
      rw [wave_cell_integral k (y - Δ) ((k : ℝ) + 1) (by linarith) (by linarith) le_rfl,
        wave_cell_integral (k + 1) ((k : ℝ) + 1) (y + Δ)
          (by push_cast; exact le_rfl) (by linarith) (by push_cast; linarith), hnext]
      rw [hy]
      push_cast
      field_simp [hΔc]
      ring
    · have hmin : min 1 (min (f / Δ) ((1 - f) / Δ)) = 1 := by
        apply min_eq_left
        exact le_min ((le_div_iff₀ hΔ).mpr (by linarith))
          ((le_div_iff₀ hΔ).mpr (by linarith))
      rw [hmin, wave_cell_integral k (y - Δ) (y + Δ)
        (by linarith) (by linarith) (by linarith)]
      push_cast
      field_simp [hΔc]
      ring

open LeanLab.ExceptionalSet.DQLemma9 (trapL9 even_floor_iff_l9)
open LeanLab.ExceptionalSet.Prep1121Trapezoid

/-- The complete cell profile of the rescaled trapezoid, including its ramps.
Source P0082 page 370 display 40. -/
theorem trapezoid_cell_profile (Δ : ℝ) (hΔ : 0 < Δ) (y : ℝ) :
    trapL9 (2 * Δ) (y / 2) = if Even ⌊y⌋ then
      min 1 (min (Int.fract y / Δ) ((1 - Int.fract y) / Δ)) else 0 := by
  set t := Int.fract (y / 2) with ht
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have heven : Even ⌊y⌋ ↔ t < 1 / 2 := by
    simpa only [ht, div_eq_mul_inv, one_div, one_mul, mul_comm] using even_floor_iff_l9 y
  by_cases he : Even ⌊y⌋
  · have htlt := heven.mp he
    have hyfl : ⌊y⌋ = 2 * ⌊y / 2⌋ := by
      rw [Int.floor_eq_iff]
      push_cast
      have hy : y = 2 * (⌊y / 2⌋ : ℝ) + 2 * t := by rw [ht, Int.fract]; ring
      constructor <;> linarith
    have hfrac : Int.fract y = 2 * t := by
      unfold Int.fract
      rw [hyfl]
      push_cast
      rw [ht, Int.fract]
      ring
    rw [if_pos he, hfrac]
    change max 0 (min 1 (min (4 * t / (2 * Δ)) (4 * (1 / 2 - t) / (2 * Δ)))) = _
    rw [show 4 * t / (2 * Δ) = 2 * t / Δ by field_simp; ring,
      show 4 * (1 / 2 - t) / (2 * Δ) = (1 - 2 * t) / Δ by field_simp; ring]
    apply max_eq_right
    exact le_min zero_le_one (le_min (div_nonneg (by linarith) hΔ.le)
      (div_nonneg (by linarith) hΔ.le))
  · have htge : 1 / 2 ≤ t := le_of_not_gt (fun h => he (heven.mpr h))
    have hsame : trapL9 (2 * Δ) (y / 2) = trapL9 (2 * Δ) t := by
      simp only [trapL9, ht, Int.fract_fract]
    rw [if_neg he, hsame, trap_zero_upper (2 * Δ) (by positivity) t htge ht1.le]

/-- The box average is exactly the difference of adjacent trapezoids.
Source P0082 page 370 display 40. -/
theorem wave_average_eq_trapezoids (Δ : ℝ) (hΔ : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (y : ℝ) :
    ((1 / (2 * Δ) : ℝ) : ℂ) * (∫ t in (y - Δ)..(y + Δ), (-1 : ℂ) ^ ⌊t⌋) =
      (trapL9 (2 * Δ) (y / 2) : ℂ) - (trapL9 (2 * Δ) ((y - 1) / 2) : ℂ) := by
  rw [wave_average_formula Δ hΔ hΔ4 y,
    trapezoid_cell_profile Δ hΔ y, trapezoid_cell_profile Δ hΔ (y - 1)]
  simp only [Int.fract_sub_one, Int.floor_sub_one, Int.even_sub_one, neg_one_zpow_eq_ite]
  split_ifs <;> push_cast <;> ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.wave_cell_integral

#print axioms LeanLab.ExceptionalSet.Task722.wave_average_formula

#print axioms LeanLab.ExceptionalSet.Task722.trapezoid_cell_profile

#print axioms LeanLab.ExceptionalSet.Task722.wave_average_eq_trapezoids
