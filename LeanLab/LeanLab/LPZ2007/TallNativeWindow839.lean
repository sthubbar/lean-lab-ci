/-
Pintz 2018 page 33, displays 10.7 to 10.9.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.TallPair839

namespace LeanLab.LPZ2007

open Real

/-- Rounding the native half-width to an integer keeps a power saving
for every mode in the tall range. -/
theorem eq25_tall_native_window839 {X r : ℕ} (hX : 1 ≤ X) (hr : 1 ≤ r)
    {P κ t : ℝ} (hP : 0 < P) (hrP : (r : ℝ) ≤ P) (hPX : P ≤ (X : ℝ) / 4)
    (hκ : 4 ≤ (X : ℝ) ^ (κ / 2)) (ht : P / r * (X : ℝ) ^ κ ≤ |t|) :
    let L := ⌊(X : ℝ) * r / (2 * P)⌋₊
    0 < L ∧ L ≤ X ∧ (X : ℝ) ^ (1 + κ / 2) ≤ (L : ℝ) * |t| ∧
      P / ((X : ℝ) * r) ≤ 1 / (2 * (L : ℝ)) := by
  intro L
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast zero_lt_one.trans_le hX
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 := zero_lt_one.trans_le hr1
  let Y := (X : ℝ) * r / (2 * P)
  have hY : 2 ≤ Y := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hr1 hX0.le, hPX]
  have hfloor : (L : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hround : Y / 2 ≤ (L : ℝ) := by
    have hh : Y < (L : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith only [hh, hY]
  have hLpos : 0 < (L : ℝ) := by linarith
  have hYX : Y ≤ X := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hrP hX0.le
    linarith only [h, show 0 ≤ (X : ℝ) * P by positivity]
  refine ⟨by exact_mod_cast hLpos, by exact_mod_cast hfloor.trans hYX, ?_, ?_⟩
  · calc
      _ = (X : ℝ) * (X : ℝ) ^ (κ / 2) := by rw [rpow_add hX0, rpow_one]
      _ ≤ (X : ℝ) / 4 * (X : ℝ) ^ κ := by
        have hk : (X : ℝ) ^ κ = (X : ℝ) ^ (κ / 2) * (X : ℝ) ^ (κ / 2) := by
          rw [← rpow_add hX0]
          congr 1
          ring
        rw [hk]
        calc
          _ = 4 * ((X : ℝ) / 4 * (X : ℝ) ^ (κ / 2)) := by ring
          _ ≤ (X : ℝ) ^ (κ / 2) * ((X : ℝ) / 4 * (X : ℝ) ^ (κ / 2)) :=
            mul_le_mul_of_nonneg_right hκ (by positivity)
          _ = _ := by ring
      _ = Y / 2 * (P / r * (X : ℝ) ^ κ) := by
        dsimp [Y]
        field_simp [hP.ne', hr0.ne']
        ring
      _ ≤ (L : ℝ) * |t| := mul_le_mul hround ht (by positivity) hLpos.le
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h := (le_div_iff₀ (by positivity : 0 < 2 * P)).mp hfloor
    linarith only [h]

end LeanLab.LPZ2007
