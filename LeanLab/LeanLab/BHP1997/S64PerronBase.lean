/-
P0069 pages 3 and 43. Shared range estimates for the finite Perron formula.
Both declarations moved here with exactly their previous statements and proofs.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SieveConditionsC165

namespace LeanLab.BHP1997.S64LowExcCharNP
open Classical Complex DecompC165b
open scoped BigOperators
open MeasureTheory

/-- Page 3, the definition of Q: `Q ≤ Y^(1/16)` when `Y ≥ 1`. -/
theorem sieveQ_le_sixteenth {ε x : ℝ} (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := by linarith
  unfold sieveQ
  calc
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      div_le_self (by positivity) (by norm_num)
    _ = (x ^ (11 / 20 + ε)) ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) := by
      rw [← Real.rpow_mul hY0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)

/-- For `Y ≥ 6^16`, `6 Y^(1/8) ≤ Y`. -/
theorem six_mul_eighth_le {Y : ℝ} (hY : (6 : ℝ) ^ 16 ≤ Y) :
    6 * Y ^ (1 / 8 : ℝ) ≤ Y := by
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  have hY1 : 1 ≤ Y := le_trans (by norm_num) hY
  have e : (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ := by norm_num
  have h1 : (6 : ℝ) ≤ Y ^ (1 / 16 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hY (by norm_num : (0:ℝ) ≤ 1 / 16)
    rw [e, Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
    rw [e]; exact this
  have h2 : Y ^ (1 / 16 : ℝ) ≤ Y ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have h3 : Y = Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h4 : 0 ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_nonneg hY0 _
  calc 6 * Y ^ (1 / 8 : ℝ) ≤ Y ^ (7 / 8 : ℝ) * Y ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) h4
    _ = Y := h3.symm



section

open Real Filter Asymptotics

/-- P0069 page 3 defines Q as the integer part of half a positive power of Y.
Hence Q eventually dominates any constant times any fixed power of the logarithm. -/
theorem sieveQ_eventually_ge_log_power_mul {ε : ℝ} (hθ : 0 < 11 / 20 + ε) (A C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ^ A ≤ (sieveQ ε x : ℝ) := by
  let δ : ℝ := 1 / 16 - 1 / 10 ^ 5
  let s : ℝ := (11 / 20 + ε) * δ
  have hδ : 0 < δ := by norm_num [δ]
  have hs : 0 < s := mul_pos hθ hδ
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ x ^ s :=
    (tendsto_rpow_atTop hs).eventually (Filter.eventually_ge_atTop 4)
  have hsmall :=
    ((isLittleO_log_rpow_rpow_atTop A hs).const_mul_left C).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [hlarge, hsmall, Filter.eventually_ge_atTop (0 : ℝ)] with x hx4 hxsmall hx0
  have hpow : ((x ^ (11 / 20 + ε)) ^ (2 * δ)) ^ (1 / 2 : ℝ) = x ^ s := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0]
    congr 1
    dsimp [s]
    ring
  have hQ : sieveQ ε x = ⌊x ^ s / 2⌋₊ := by
    unfold sieveQ
    exact congrArg (fun v : ℝ => ⌊v / 2⌋₊) hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 s)] at hxsmall
  have hlo := Nat.lt_floor_add_one (x ^ s / 2)
  rw [hQ]
  linarith [le_abs_self (C * Real.log x ^ A)]

end

end LeanLab.BHP1997.S64LowExcCharNP
