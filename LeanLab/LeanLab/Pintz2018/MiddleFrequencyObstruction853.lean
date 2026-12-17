import LeanLab.Pintz2018.MiddleFrequencyCorners853

/-!
# An obstruction to monotonicity at a middle frequency

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open Set MiddleFrequencyArithmetic847

/-- The normalized transform decreases at two left-side coordinates when the frequency is five. -/
theorem normalized_decrease_at_five :
    V (-(9/8 : ℝ)) 5 / GR (-(9/8 : ℝ)) < V (-(5/4 : ℝ)) 5 / GR (-(5/4 : ℝ)) := by
  let l : ℤ := -640
  let r : ℤ := -576
  let m : ℤ := 2560
  let x := gridPoint l
  let y := gridPoint r
  let t := gridPoint m
  have hl : l ∈ Icc (-640 : ℤ) 6656 := by norm_num [l]
  have hr : r ∈ Icc (-640 : ℤ) 6656 := by norm_num [r]
  have hm : m ∈ Icc (768 : ℤ) 4096 := by norm_num [m]
  have hgrid : grid ≠ 0 := by decide
  have hL := times_encloses _ _ _ _
    (times_encloses _ _ _ _ (enclose_fraction (R := ℝ) l grid hgrid)
      (cornerEnclosure_sound l m hl hm)) (realTerms_encloses r hr).2
  have hR := times_encloses _ _ _ _
    (times_encloses _ _ _ _ (enclose_fraction (R := ℝ) r grid hgrid)
      (cornerEnclosure_sound r m hr hm)) (realTerms_encloses l hl).2
  have hdiff := (plus_minus_encloses _ _ _ _ hL hR).2
  let bounds := minus
    (times (times (enclose l grid) (cornerEnclosure l m)) (realTerms r).2)
    (times (times (enclose r grid) (cornerEnclosure r m)) (realTerms l).2)
  have hlo : (0 : ℝ) < (bounds.1 : ℝ) := by
    exact_mod_cast (show 0 < bounds.1 from left_side_monotonicity_obstruction)
  have hpos : 0 < (x * deflatedTransform x t) * GR y - (y * deflatedTransform y t) * GR x :=
    (mul_pos_iff_of_pos_left (show (0 : ℝ) < (scale : ℝ) by norm_num [scale])).mp
      (hlo.trans_le hdiff.1)
  rw [mul_deflatedTransform, mul_deflatedTransform] at hpos
  have hcross : (8 / 9) * (V y t * GR x) < (8 / 9) * (V x t * GR y) :=
    by linarith only [hpos]
  have hratio : V y t / GR y < V x t / GR x :=
    (div_lt_div_iff₀ (GR_pos y) (GR_pos x)).mpr
      ((mul_lt_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 8 / 9)).mp hcross)
  simpa only [show x = -(5/4 : ℝ) by norm_num [x, l, gridPoint, grid],
    show y = -(9/8 : ℝ) by norm_num [y, r, gridPoint, grid],
    show t = 5 by norm_num [t, m, gridPoint, grid]] using hratio

end LeanLab.Pintz2018.MiddleFrequency853
