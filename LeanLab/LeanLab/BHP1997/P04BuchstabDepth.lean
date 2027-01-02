/-
P0069 page 50. The depth and the product scale in the small-prime iteration.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.BHP1997.DecompC165d
open Filter Finset

/-- P0069 page 50. A prefix that stays below the stopping product
has length bounded by a constant times log x to the power one tenth. -/
theorem p04_buchstab_small_depth_bound {ε x : ℝ} (hx : 1 < x) {j : ℕ} (p : Fin j → ℕ)
    (hp : ∀ i, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p i : ℝ))
    (hprod : (∏ i, (p i : ℝ)) ≤ (x ^ (11 / 20 + ε)) ^ ε) :
    (j : ℝ) ≤ (11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ) := by
  let L := Real.log x
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL0 : 0 < L := Real.log_pos hx
  have hp0 (i : Fin j) : 0 < (p i : ℝ) := (Real.exp_pos _).trans_le (hp i)
  have hlo (i : Fin j) : L ^ (9 / 10 : ℝ) ≤ Real.log (p i : ℝ) := by
    simpa only [Real.log_exp, L] using Real.log_le_log (Real.exp_pos _) (hp i)
  have hlower : (j : ℝ) * L ^ (9 / 10 : ℝ) ≤ Real.log (∏ i, (p i : ℝ)) := by
    rw [Real.log_prod fun i _ => (hp0 i).ne']
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin j))) (fun i _ => hlo i)
  have hupper := Real.log_le_log (Finset.prod_pos fun i _ => hp0 i) hprod
  rw [Real.log_rpow (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0] at hupper
  have hLsplit : L ^ (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hscaled : (j : ℝ) * L ^ (9 / 10 : ℝ) ≤
      ((11 / 20 + ε) * ε * L ^ (1 / 10 : ℝ)) * L ^ (9 / 10 : ℝ) := calc
    _ ≤ ε * ((11 / 20 + ε) * L) := hlower.trans hupper
    _ = _ := by rw [mul_assoc ((11 / 20 + ε) * ε), hLsplit]; ring
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hL0 (9 / 10 : ℝ))).mp
    (by simpa only [mul_comm (L ^ (9 / 10 : ℝ))] using hscaled)

/-- P0069 page 50. A new prime factor can overshoot the stopping
product by at most one additional factor of Y to epsilon. A prefix
still below the stopping product keeps the outer length in the
range of display 5.5. -/
theorem p04_buchstab_small_product_bounds {ε Y P p n : ℝ}
    (hY : 0 < Y) (hP0 : 0 ≤ P) (hp0 : 0 ≤ p)
    (hP : P ≤ Y ^ ε) (hp : p ≤ Y ^ ε)
    (hn : n ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) :
    P * p ≤ Y ^ (2 * ε) ∧
      n * P ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) := by
  constructor
  · calc
      _ ≤ Y ^ ε * Y ^ ε := mul_le_mul hP hp hp0 (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [← Real.rpow_add hY, ← two_mul]
  · calc
      _ ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) * Y ^ ε :=
        mul_le_mul hn hP hP0 (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring

/-- Auxiliary to P0069 page 50. Losing one factor of log x at
each of a number of steps equal to a positive constant times
log x to the power one tenth exceeds every fixed power of log x. -/
theorem p04_buchstab_naive_depth_loss {c : ℝ} (hc : 0 < c) (C A : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      C * Real.log x ^ A < Real.log x ^ ⌊c * Real.log x ^ (1 / 10 : ℝ)⌋₊ := by
  have hgrow := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop ((A + 2) / c)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (C + 1)), hgrow]
    with x hL hdepth
  let L := Real.log x
  let J := ⌊c * L ^ (1 / 10 : ℝ)⌋₊
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hCL : C < L := by linarith [(le_max_right (1 : ℝ) (C + 1)).trans hL]
  have hA : A + 2 ≤ c * L ^ (1 / 10 : ℝ) := by
    have h := (div_le_iff₀ hc).mp hdepth
    simpa only [Function.comp_apply, L, mul_comm c] using h
  have hJ : A + 1 ≤ (J : ℝ) := by
    have h := Nat.lt_floor_add_one (c * L ^ (1 / 10 : ℝ))
    change c * L ^ (1 / 10 : ℝ) < (J : ℝ) + 1 at h
    linarith
  change C * L ^ A < L ^ J
  calc
    _ < L * L ^ A := mul_lt_mul_of_pos_right hCL (Real.rpow_pos_of_pos hL0 A)
    _ = L ^ (A + 1) := by
      rw [show L * L ^ A = L ^ A * L ^ (1 : ℝ) by rw [Real.rpow_one, mul_comm],
        ← Real.rpow_add hL0]
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 hJ

end LeanLab.BHP1997.DecompC165d
