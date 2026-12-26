import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-!
Kumchev and Liu 2007, P0088. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Filter
open scoped Topology
/-- P0088 page 5 hypothesis A2.2 and page 15. Recut893 uses a prime factor
polynomial of length M and high cutoff T. The mean-value envelope for its
square with the prime-count scale M over log X exceeds the fourth-moment
budget for B at least three quarters. -/
theorem factorMeanValueEnvelope_exceeds_budget {B C : ℝ} (hB : 3 / 4 ≤ B) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      ∀ Y : ℝ, 0 < Y →
        let L := Real.log X
        let P := L ^ B
        let T := Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ)
        let M := Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
        Y * P ^ (-12 : ℤ) < C * (T + M ^ 2) * (M / L) ^ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (max (2 : ℝ) (1 / C)))] with X hlarge
  intro Y hY
  dsimp only
  let L := Real.log X
  let P := L ^ B
  let T := Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ)
  let M := Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
  change Y * P ^ (-12 : ℤ) < C * (T + M ^ 2) * (M / L) ^ 2
  have hL : 1 < L := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hlarge)
  have hL0 : 0 < L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hroot : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hY _
  have hCL : 1 < C * L := by
    have h := (div_lt_iff₀ hC).mp ((le_max_right (2 : ℝ) (1 / C)).trans_lt hlarge)
    simpa [L, mul_comm] using h
  have hPow : L ^ 3 ≤ P ^ 20 := by
    rw [← Real.rpow_natCast, show P ^ 20 = L ^ (B * 20) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num [P]]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)
  have hscale : L ^ 2 < C * P ^ 20 := calc
    L ^ 2 < C * L ^ 3 := by
      nlinarith only [mul_lt_mul_of_pos_left hCL (sq_pos_of_pos hL0)]
    _ ≤ C * P ^ 20 := mul_le_mul_of_nonneg_left hPow hC.le
  have hM : M = Y ^ (1 / 4 : ℝ) * P ^ 2 := by
    dsimp [M]
    rw [Real.sqrt_eq_rpow, show Y ^ (1 / 2 : ℝ) = (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]
      norm_num, zpow_neg, zpow_ofNat]
    field_simp
  have hM4 : M ^ 4 = Y * P ^ 8 := by
    rw [hM, mul_pow, ← Real.rpow_mul_natCast hY.le]
    rw [show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    ring
  have hT : 0 ≤ T := by dsimp [T]; positivity
  calc
    Y * P ^ (-12 : ℤ) < C * (Y * P ^ 8) / L ^ 2 := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_lt_div_iff₀ (pow_pos hP _) (sq_pos_of_pos hL0)]
      have h := mul_lt_mul_of_pos_left hscale hY
      nlinarith only [h]
    _ = C * M ^ 2 * (M / L) ^ 2 := by rw [← hM4]; ring
    _ ≤ C * (T + M ^ 2) * (M / L) ^ 2 := by gcongr; linarith

/-- Montgomery, Theorem 12.2, page 99, displays 12.13 and 12.14.
At the Recut893 cutoff the density height to the power five halves
fits below the fourth power of the lower prime cutoff with a power
margin. P0088 page 15 uses the semiprime term of the model. -/
theorem montgomeryHeight_fits_fourth_power (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (7 / 12 + ε / 2 : ℝ)
      let P := Real.log X ^ B
      let T := Y ^ (3 / 8 : ℝ) * P ^ 2
      let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      ∀ Q U : ℝ, 0 ≤ Q → Q ≤ P → 0 ≤ U → U ≤ 2 * T →
        (Q ^ 2 * U) ^ (5 / 2 : ℝ) ≤ z ^ 4 * Y ^ (-(1 / 20) : ℝ) := by
  let θ := (7 / 12 + ε / 2 : ℝ)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (18 * B)
    (show 0 < θ / 80 by positivity)).bound (by positivity : 0 < (2 : ℝ) ^ (-(5 / 2) : ℝ))
  filter_upwards [hgrowth, eventually_gt_atTop (Real.exp 1)] with X hlog hX
  intro Y P T z Q U hQ hQP hU hUT
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hL : 0 < Real.log X := by
    have := Real.log_lt_log (Real.exp_pos _) hX
    rw [Real.log_exp] at this
    linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hcomm : P ^ (18 : ℕ) = Real.log X ^ (18 * B : ℝ) := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hlim : (2 : ℝ) ^ (5 / 2 : ℝ) * P ^ (18 : ℕ) ≤ Y ^ (1 / 80 : ℝ) := by
    rw [hcomm, show Y ^ (1 / 80 : ℝ) = X ^ (θ / 80) by
      change (X ^ θ) ^ (1 / 80 : ℝ) = _
      rw [← Real.rpow_mul hX0.le]
      ring_nf]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hlog
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hlog
    exact (le_inv_mul_iff₀ (by positivity : 0 < (2 : ℝ) ^ (5 / 2 : ℝ))).mp hlog
  have hbase : 0 ≤ Q ^ 2 * U := by positivity
  have hbase' : Q ^ 2 * U ≤ 2 * Y ^ (3 / 8 : ℝ) * P ^ 4 := calc
    _ ≤ P ^ 2 * (2 * T) := mul_le_mul (pow_le_pow_left₀ hQ hQP 2) hUT hU (sq_nonneg _)
    _ = _ := by dsimp [T]; ring
  have hsz : z ^ 4 = Y / P ^ (8 : ℕ) := by
    dsimp [z]
    rw [mul_pow, ← Real.rpow_mul_natCast hY.le, zpow_neg, zpow_ofNat]
    rw [show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    simp only [inv_pow, ← pow_mul, div_eq_mul_inv]
  calc
    _ ≤ (2 * Y ^ (3 / 8 : ℝ) * P ^ 4) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow hbase hbase' (by norm_num)
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) * Y ^ (15 / 16 : ℝ) * P ^ 10 := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hY.le, ← Real.rpow_natCast_mul hP.le]
      rw [show (3 / 8 : ℝ) * (5 / 2) = 15 / 16 by norm_num,
        show ((4 : ℕ) : ℝ) * (5 / 2) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ z ^ 4 * Y ^ (-(1 / 20) : ℝ) := by
      rw [hsz, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hP _)]
      calc
        _ = Y ^ (15 / 16 : ℝ) * ((2 : ℝ) ^ (5 / 2 : ℝ) * P ^ 18) := by ring
        _ ≤ Y ^ (15 / 16 : ℝ) * Y ^ (1 / 80 : ℝ) :=
          mul_le_mul_of_nonneg_left hlim (by positivity)
        _ = _ := by
          rw [← Real.rpow_add hY,
            show (15 / 16 + 1 / 80 : ℝ) = 1 + (-(1 / 20) : ℝ) by norm_num,
            Real.rpow_add hY, Real.rpow_one]

end LeanLab.KumchevLiu2007.Task913
