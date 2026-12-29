/-
Split of Decomp119LeavesII.caseA_large into five leaves:
the raw display 5.34 estimate, the bound on its W-independent factor,
the algebraic normalization at V x and x / U x, and the two numerical
cells of the resulting bracket. No new definitions are introduced.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Decomp119LeavesII

namespace LeanLab.HelfgottArcs.Decomp119LeavesII
open LeanLab.HelfgottArcs.Decomp119

/-- LEAF: page 72 display 5.34, the raw Type II bound from the integral
representation and the pointwise Cauchy-Schwarz majorant, before the
normalization by x^{5/6} and the numerical comparison. -/
theorem caseA_large_bound534 (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    ‖II α x‖ ≤
      4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)) +
            Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x) +
            (Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x)) * (2 / 3) *
              (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
                Real.log (V x) * Real.sqrt (Real.log (V x)))) +
        8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)) := by
  sorry

/-- LEAF: page 72, the W-independent factor sqrt 2 x / (4 sqrt q') + sqrt (q' x)
is bounded by x^{2/3} sqrt (e^2 * 500 sqrt 6) / 2 + x^{5/6} / sqrt (500 sqrt 6)
from the two bounds on q'. -/
theorem caseA_large_B_le (x : ℝ) (q' : ℕ) (hx : 2.16e20 ≤ x)
    (hlo : x / (2 * Real.exp 2 * U x) < q')
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x) ≤
      x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
        x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by
  have hx0 : 0 < x := by linarith
  have hx0' : 0 ≤ x := hx0.le
  have hUpos : 0 < U x := by
    unfold U
    positivity
  have hqlo_pos : 0 < x / (2 * Real.exp 2 * U x) := by positivity
  have hqpos : 0 < (q' : ℝ) := lt_trans hqlo_pos hlo
  have hcc_pos : 0 < (500 : ℝ) * Real.sqrt 6 := by positivity
  have hcc_nonneg : 0 ≤ (500 : ℝ) * Real.sqrt 6 := hcc_pos.le
  have hterm1 : Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) ≤
      x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 := by
    apply le_of_sq_le_sq ?_ (by positivity)
    have hL : (Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ))) ^ 2 =
        2 * x ^ 2 / (16 * (q' : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt hqpos.le]
      norm_num
    have hR : (x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2) ^ 2 =
        x ^ ((4 : ℝ) / 3) * (Real.exp 2 * (500 * Real.sqrt 6)) / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity :
        0 ≤ Real.exp 2 * (500 * Real.sqrt 6))]
      have hxe : (x ^ ((2 : ℝ) / 3)) ^ 2 = x ^ ((4 : ℝ) / 3) := by
        calc
          (x ^ ((2 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) := by rw [pow_two]
          _ = x ^ ((2 : ℝ) / 3 + (2 : ℝ) / 3) := by rw [← Real.rpow_add hx0]
          _ = x ^ ((4 : ℝ) / 3) := by norm_num
      rw [hxe]
      norm_num
    rw [hL, hR]
    have hinv : 1 / (q' : ℝ) < 1 / (x / (2 * Real.exp 2 * U x)) :=
      one_div_lt_one_div_of_lt hqlo_pos hlo
    have hinv' : 1 / (q' : ℝ) < (2 * Real.exp 2 * U x) / x := by
      rwa [one_div_div] at hinv
    have hstep : 2 * x ^ 2 / (16 * (q' : ℝ)) ≤ x * Real.exp 2 * U x / 4 := by
      have h1 : 2 * x ^ 2 / (16 * (q' : ℝ)) = (x ^ 2 / 8) * (1 / (q' : ℝ)) := by
        field_simp [hqpos.ne']
        ring
      rw [h1]
      have h2 : (x ^ 2 / 8) * ((2 * Real.exp 2 * U x) / x) = x * Real.exp 2 * U x / 4 := by
        field_simp [hx0.ne']
        ring
      have hpos8 : 0 ≤ x ^ 2 / 8 := by positivity
      calc
        (x ^ 2 / 8) * (1 / (q' : ℝ)) ≤ (x ^ 2 / 8) * ((2 * Real.exp 2 * U x) / x) :=
          mul_le_mul_of_nonneg_left hinv'.le hpos8
        _ = x * Real.exp 2 * U x / 4 := h2
    have hUx : x * Real.exp 2 * U x / 4 =
        x ^ ((4 : ℝ) / 3) * (Real.exp 2 * (500 * Real.sqrt 6)) / 4 := by
      unfold U
      have hxx : x * x ^ ((1 : ℝ) / 3) = x ^ ((4 : ℝ) / 3) := by
        calc
          x * x ^ ((1 : ℝ) / 3) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + (1 : ℝ) / 3) := by rw [Real.rpow_add hx0]
          _ = x ^ ((4 : ℝ) / 3) := by norm_num
      calc
        x * Real.exp 2 * (500 * Real.sqrt 6 * x ^ ((1 : ℝ) / 3)) / 4 =
            (Real.exp 2 * (500 * Real.sqrt 6)) * (x * x ^ ((1 : ℝ) / 3)) / 4 := by ring
        _ = (Real.exp 2 * (500 * Real.sqrt 6)) * x ^ ((4 : ℝ) / 3) / 4 := by rw [hxx]
        _ = x ^ ((4 : ℝ) / 3) * (Real.exp 2 * (500 * Real.sqrt 6)) / 4 := by ring
    rw [hUx] at hstep
    exact hstep
  have hterm2 : Real.sqrt ((q' : ℝ) * x) ≤
      x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by
    apply le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (mul_nonneg hqpos.le hx0'), div_pow,
      Real.sq_sqrt hcc_nonneg]
    have hxe : (x ^ ((5 : ℝ) / 6)) ^ 2 = x ^ ((5 : ℝ) / 3) := by
      calc
        (x ^ ((5 : ℝ) / 6)) ^ 2 = x ^ ((5 : ℝ) / 6) * x ^ ((5 : ℝ) / 6) := by rw [pow_two]
        _ = x ^ ((5 : ℝ) / 6 + (5 : ℝ) / 6) := by rw [← Real.rpow_add hx0]
        _ = x ^ ((5 : ℝ) / 3) := by norm_num
    rw [hxe]
    have hqx : (q' : ℝ) * x ≤ (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) * x :=
      mul_le_mul_of_nonneg_right hhi hx0'
    have hxx : (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) * x =
        x ^ ((5 : ℝ) / 3) / (500 * Real.sqrt 6) := by
      have hxx' : x ^ ((2 : ℝ) / 3) * x = x ^ ((5 : ℝ) / 3) := by
        calc
          x ^ ((2 : ℝ) / 3) * x = x ^ ((2 : ℝ) / 3) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((2 : ℝ) / 3 + (1 : ℝ)) := by rw [Real.rpow_add hx0]
          _ = x ^ ((5 : ℝ) / 3) := by norm_num
      calc
        (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) * x =
            (x ^ ((2 : ℝ) / 3) * x) / (500 * Real.sqrt 6) := by ring
        _ = x ^ ((5 : ℝ) / 3) / (500 * Real.sqrt 6) := by rw [hxx']
    rw [hxx] at hqx
    exact hqx
  linarith

/-! ### Normalization helpers for `caseA_large_Ebound_le_bracket`, chat tag k9w3z -/

private lemma logV_eq_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.log (V x) = Real.log x / 3 - Real.log 3 := by
  unfold V
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_rpow hx ((1 : ℝ) / 3)]
  ring

private lemma x_div_U_eq_k9w3z {x : ℝ} (hx : 0 < x) :
    x / U x = x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) := by
  unfold U
  have hxx : x / x ^ ((1 : ℝ) / 3) = x ^ ((2 : ℝ) / 3) := by
    calc
      x / x ^ ((1 : ℝ) / 3) = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - (1 : ℝ) / 3) := by rw [Real.rpow_sub hx]
      _ = x ^ ((2 : ℝ) / 3) := by norm_num
  have hcc : (500 : ℝ) * Real.sqrt 6 ≠ 0 := by positivity
  have hy : x ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc
    x / (500 * Real.sqrt 6 * x ^ ((1 : ℝ) / 3)) =
        (x / x ^ ((1 : ℝ) / 3)) / (500 * Real.sqrt 6) := by
      field_simp [hcc, hy] <;> ring
    _ = x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6) := by rw [hxx]

private lemma logxU_eq_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.log (x / U x) = 2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6) := by
  rw [x_div_U_eq_k9w3z hx]
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne'
    (by positivity : (500 : ℝ) * Real.sqrt 6 ≠ 0), Real.log_rpow hx ((2 : ℝ) / 3)]
  ring

private lemma sqrt_rpow_third_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.sqrt (x ^ ((1 : ℝ) / 3)) = x ^ ((1 : ℝ) / 6) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  norm_num

private lemma sqrtV_eq_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.sqrt (V x) = x ^ ((1 : ℝ) / 6) / Real.sqrt 3 := by
  unfold V
  rw [Real.sqrt_div (Real.rpow_nonneg hx.le _) 3, sqrt_rpow_third_k9w3z hx]

private lemma x_div_x16_k9w3z {x : ℝ} (hx : 0 < x) :
    x / x ^ ((1 : ℝ) / 6) = x ^ ((5 : ℝ) / 6) := by
  calc
    x / x ^ ((1 : ℝ) / 6) = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 6) := by rw [Real.rpow_one]
    _ = x ^ ((1 : ℝ) - (1 : ℝ) / 6) := by rw [Real.rpow_sub hx]
    _ = x ^ ((5 : ℝ) / 6) := by norm_num

private lemma x56_div_x16_k9w3z {x : ℝ} (hx : 0 < x) :
    x ^ ((5 : ℝ) / 6) / x ^ ((1 : ℝ) / 6) = x ^ ((2 : ℝ) / 3) := by
  calc
    x ^ ((5 : ℝ) / 6) / x ^ ((1 : ℝ) / 6) = x ^ ((5 : ℝ) / 6 - (1 : ℝ) / 6) := by
      rw [Real.rpow_sub hx]
    _ = x ^ ((2 : ℝ) / 3) := by norm_num

private lemma x_div_sqrtV_k9w3z {x : ℝ} (hx : 0 < x) :
    x / Real.sqrt (V x) = Real.sqrt 3 * x ^ ((5 : ℝ) / 6) := by
  rw [sqrtV_eq_k9w3z hx]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hy : x ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc
    x / (x ^ ((1 : ℝ) / 6) / Real.sqrt 3) = (x / x ^ ((1 : ℝ) / 6)) * Real.sqrt 3 := by
      field_simp [hs3, hy] <;> ring
    _ = x ^ ((5 : ℝ) / 6) * Real.sqrt 3 := by rw [x_div_x16_k9w3z hx]
    _ = Real.sqrt 3 * x ^ ((5 : ℝ) / 6) := by ring

private lemma sqrtU_eq_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.sqrt (U x) = Real.sqrt (500 * Real.sqrt 6) * x ^ ((1 : ℝ) / 6) := by
  unfold U
  rw [Real.sqrt_mul (by positivity : 0 ≤ (500 : ℝ) * Real.sqrt 6), sqrt_rpow_third_k9w3z hx]

private lemma sqrtx_mul_sqrtxU_k9w3z {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * Real.sqrt (x / U x) = x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by
  rw [Real.sqrt_div hx.le (U x)]
  calc
    Real.sqrt x * (Real.sqrt x / Real.sqrt (U x)) =
        (Real.sqrt x * Real.sqrt x) / Real.sqrt (U x) := by rw [mul_div_assoc]
    _ = x / Real.sqrt (U x) := by rw [Real.mul_self_sqrt hx.le]
    _ = x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by
      rw [sqrtU_eq_k9w3z hx]
      have hcc : Real.sqrt (500 * Real.sqrt 6) ≠ 0 := by positivity
      have hy : x ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      calc
        x / (Real.sqrt (500 * Real.sqrt 6) * x ^ ((1 : ℝ) / 6)) =
            (x / x ^ ((1 : ℝ) / 6)) / Real.sqrt (500 * Real.sqrt 6) := by
          field_simp [hcc, hy] <;> ring
        _ = x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by rw [x_div_x16_k9w3z hx]

private lemma x13_ge_k9w3z {x : ℝ} (hx : 2.16e20 ≤ x) : (6000000 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (6000000 : ℝ) ^ (3 : ℕ))
    (by linarith : (6000000 : ℝ) ^ (3 : ℕ) ≤ x) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (6000000 : ℝ))] at h
  norm_num at h
  exact h

private lemma logx_ge_k9w3z {x : ℝ} (hx : 2.16e20 ≤ x) : 46.8 ≤ Real.log x := by
  have hlog : Real.log (2.16e20) ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hval : Real.log (2.16e20) = 3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) := by
    rw [show (2.16e20 : ℝ) = (6000000 : ℝ) ^ 3 by norm_num, Real.log_pow]
    have h6 : (6000000 : ℝ) = 2 ^ 7 * 3 * 5 ^ 6 := by norm_num
    rw [h6, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlow : (15.6 : ℝ) < 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  linarith

private lemma log3_bounds_k9w3z : 1 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.1 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma logcc_bounds_k9w3z : 7.1 ≤ Real.log (500 * Real.sqrt 6) ∧
    Real.log (500 * Real.sqrt 6) ≤ 8 := by
  have h500 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsqrt6 : Real.log (Real.sqrt 6) = (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hval : Real.log (500 * Real.sqrt 6) =
      (2 * Real.log 2 + 3 * Real.log 5) + (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 (by norm_num)).ne', h500, hsqrt6]
  constructor <;> linarith [hval, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma logV_pos_k9w3z {x : ℝ} (hx : 2.16e20 ≤ x) : 0 < Real.log (V x) := by
  rw [logV_eq_k9w3z (by linarith : 0 < x)]
  have hlogx := logx_ge_k9w3z hx
  obtain ⟨_, hl3b⟩ := log3_bounds_k9w3z
  linarith

private lemma logxU_pos_k9w3z {x : ℝ} (hx : 2.16e20 ≤ x) : 0 < Real.log (x / U x) := by
  rw [logxU_eq_k9w3z (by linarith : 0 < x)]
  have hlogx := logx_ge_k9w3z hx
  obtain ⟨_, hlcb⟩ := logcc_bounds_k9w3z
  linarith

private lemma t_sqrt_t_monotone_k9w3z {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.sqrt a ≤ b * Real.sqrt b :=
  mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (ha.trans hab)

private lemma T3_nonneg_k9w3z {x : ℝ} (hx : 2.16e20 ≤ x) :
    0 ≤ Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
      Real.log (V x) * Real.sqrt (Real.log (V x)) := by
  have hlv := logV_pos_k9w3z hx
  have hle : Real.log (V x) ≤ Real.log (x / U x) := by
    rw [logV_eq_k9w3z (by linarith : 0 < x), logxU_eq_k9w3z (by linarith : 0 < x)]
    have hlogx := logx_ge_k9w3z hx
    obtain ⟨hl3a, _⟩ := log3_bounds_k9w3z
    obtain ⟨_, hlcb⟩ := logcc_bounds_k9w3z
    linarith
  have h := t_sqrt_t_monotone_k9w3z hlv.le hle
  linarith

/-- LEAF: page 72, the algebraic normalization of display 5.34 at the
endpoints V x and x / U x, with x^{1/6} and the bracket written in
sigma = log x / 3. -/
theorem caseA_large_Ebound_le_bracket (x B : ℝ) (hx : 2.16e20 ≤ x)
    (hB : B ≤ x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
        x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) :
    (4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)) +
            Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x) +
            B * (2 / 3) *
              (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
                Real.log (V x) * Real.sqrt (Real.log (V x)))) +
        8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)))
      ≤
      x ^ ((5 : ℝ) / 6) *
        ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
              (Real.sqrt (Real.log x / 3 - Real.log 3) +
                1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
            8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
          4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6)) +
          2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := by
  have hx0 : 0 < x := by linarith
  have hlogV : Real.log (V x) = Real.log x / 3 - Real.log 3 := logV_eq_k9w3z hx0
  have hlogU : Real.log (x / U x) = 2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6) :=
    logxU_eq_k9w3z hx0
  have hlv_pos : 0 < Real.log (V x) := logV_pos_k9w3z hx
  have hxsqrtV : x / Real.sqrt (V x) = Real.sqrt 3 * x ^ ((5 : ℝ) / 6) := x_div_sqrtV_k9w3z hx0
  have hlv_sqrt_ne : Real.sqrt (Real.log (V x)) ≠ 0 := by positivity
  have hsqrtV_ne : Real.sqrt (V x) ≠ 0 := by
    rw [sqrtV_eq_k9w3z hx0]
    positivity
  have hx16_ne : x ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hcc_sqrt_ne : Real.sqrt (500 * Real.sqrt 6) ≠ 0 := by positivity
  have hdiv : (Real.log (V x) + 1) / Real.sqrt (Real.log (V x)) =
      Real.sqrt (Real.log (V x)) + 1 / Real.sqrt (Real.log (V x)) := by
    field_simp [hlv_sqrt_ne]
    rw [Real.sq_sqrt hlv_pos.le]
  have h1 : 4 * Real.sqrt 0.2347 *
      (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x))) =
      x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
        (Real.sqrt (Real.log x / 3 - Real.log 3) + 1 / Real.sqrt (Real.log x / 3 - Real.log 3)) *
        Real.sqrt 3) := by
    calc
      4 * Real.sqrt 0.2347 * (Real.sqrt 2 * x * (Real.log (V x) + 1) /
          (Real.sqrt (Real.log (V x)) * Real.sqrt (V x))) =
          4 * Real.sqrt 0.2347 * (Real.sqrt 2 * ((x / Real.sqrt (V x)) *
            ((Real.log (V x) + 1) / Real.sqrt (Real.log (V x))))) := by
        field_simp [hlv_sqrt_ne, hsqrtV_ne] <;> ring
      _ = 4 * Real.sqrt 0.2347 * (Real.sqrt 2 * ((Real.sqrt 3 * x ^ ((5 : ℝ) / 6)) *
            (Real.sqrt (Real.log (V x)) + 1 / Real.sqrt (Real.log (V x))))) := by
        rw [hxsqrtV, hdiv]
      _ = 4 * Real.sqrt 0.2347 * (Real.sqrt 2 * ((Real.sqrt 3 * x ^ ((5 : ℝ) / 6)) *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)))) := by rw [hlogV]
      _ = x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) * Real.sqrt 3) := by ring
  have h2 : 4 * Real.sqrt 0.2347 *
      (Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x)) =
      x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 *
        Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
        (1 / Real.sqrt (500 * Real.sqrt 6))) := by
    calc
      4 * Real.sqrt 0.2347 * (Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x)) =
          4 * Real.sqrt 0.2347 * (Real.sqrt (Real.log (x / U x)) *
            (Real.sqrt x * Real.sqrt (x / U x))) := by ring
      _ = 4 * Real.sqrt 0.2347 * (Real.sqrt (Real.log (x / U x)) *
            (x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6))) := by
        rw [sqrtx_mul_sqrtxU_k9w3z hx0]
      _ = 4 * Real.sqrt 0.2347 * (Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6))) := by rw [hlogU]
      _ = x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 *
            Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6))) := by ring
  have h3 : 8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)) =
      x ^ ((5 : ℝ) / 6) * (8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3) := by
    rw [hxsqrtV]
    ring
  have hT3_nonneg : 0 ≤ Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
      Real.log (V x) * Real.sqrt (Real.log (V x)) := T3_nonneg_k9w3z hx
  have hfactor : 0 ≤ (2 / 3 : ℝ) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
      Real.log (V x) * Real.sqrt (Real.log (V x))) :=
    mul_nonneg (by norm_num) hT3_nonneg
  have hbound_factor : x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
      x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) =
      x ^ ((5 : ℝ) / 6) * (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
        1 / Real.sqrt (500 * Real.sqrt 6)) := by
    rw [show x ^ ((2 : ℝ) / 3) = x ^ ((5 : ℝ) / 6) / x ^ ((1 : ℝ) / 6) from
      (x56_div_x16_k9w3z hx0).symm]
    field_simp [hx16_ne, hcc_sqrt_ne] <;> ring
  have h4 : 4 * Real.sqrt 0.2347 * (B * (2 / 3) *
      (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
        Real.log (V x) * Real.sqrt (Real.log (V x)))) ≤
      x ^ ((5 : ℝ) / 6) * (2 * (4 * Real.sqrt 0.2347) / 3 *
        ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
          (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
        (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
          1 / Real.sqrt (500 * Real.sqrt 6))) := by
    have hstep1 : B * (2 / 3) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
        Real.log (V x) * Real.sqrt (Real.log (V x))) ≤
        (x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
          x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) * (2 / 3) *
          (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
            Real.log (V x) * Real.sqrt (Real.log (V x))) := by
      calc
        B * (2 / 3) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
            Real.log (V x) * Real.sqrt (Real.log (V x))) =
            B * ((2 / 3 : ℝ) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
              Real.log (V x) * Real.sqrt (Real.log (V x)))) := by ring
        _ ≤ (x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
              x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) *
            ((2 / 3 : ℝ) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
              Real.log (V x) * Real.sqrt (Real.log (V x)))) :=
          mul_le_mul_of_nonneg_right hB hfactor
        _ = (x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
              x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) * (2 / 3) *
            (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
              Real.log (V x) * Real.sqrt (Real.log (V x))) := by ring
    have hstep2 : (x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
        x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) * (2 / 3) *
        (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
          Real.log (V x) * Real.sqrt (Real.log (V x))) =
        (x ^ ((5 : ℝ) / 6) * (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
          1 / Real.sqrt (500 * Real.sqrt 6))) * (2 / 3) *
        (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
          Real.log (V x) * Real.sqrt (Real.log (V x))) := by rw [hbound_factor]
    have hstep3 : (x ^ ((5 : ℝ) / 6) * (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 /
          x ^ ((1 : ℝ) / 6) + 1 / Real.sqrt (500 * Real.sqrt 6))) * (2 / 3) *
        (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
          Real.log (V x) * Real.sqrt (Real.log (V x))) =
        (x ^ ((5 : ℝ) / 6) * (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
          1 / Real.sqrt (500 * Real.sqrt 6))) * (2 / 3) *
        ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
          (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) := by
      rw [hlogU, hlogV]
    have hcomb : B * (2 / 3) * (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
        Real.log (V x) * Real.sqrt (Real.log (V x))) ≤
        (x ^ ((5 : ℝ) / 6) * (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
          1 / Real.sqrt (500 * Real.sqrt 6))) * (2 / 3) *
        ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
          (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) :=
      le_trans (le_trans hstep1 hstep2.le) hstep3.le
    have hc : 0 ≤ 4 * Real.sqrt 0.2347 := by positivity
    have hfinal := mul_le_mul_of_nonneg_left hcomb hc
    calc
      4 * Real.sqrt 0.2347 * (B * (2 / 3) *
          (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
            Real.log (V x) * Real.sqrt (Real.log (V x)))) ≤
          4 * Real.sqrt 0.2347 * ((x ^ ((5 : ℝ) / 6) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) * (2 / 3) *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3))) := hfinal
      _ = x ^ ((5 : ℝ) / 6) * (2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := by ring
  calc
    4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)) +
            Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x) +
            B * (2 / 3) *
              (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
                Real.log (V x) * Real.sqrt (Real.log (V x)))) +
        8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)) =
        (4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)))) +
        (4 * Real.sqrt 0.2347 *
          (Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x))) +
        (4 * Real.sqrt 0.2347 * (B * (2 / 3) *
          (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
            Real.log (V x) * Real.sqrt (Real.log (V x))))) +
        (8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x))) := by ring
    _ ≤ (x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (Real.log x / 3 - Real.log 3) + 1 / Real.sqrt (Real.log x / 3 - Real.log 3)) *
          Real.sqrt 3)) +
        (x ^ ((5 : ℝ) / 6) * (4 * Real.sqrt 0.2347 *
          Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)))) +
        (x ^ ((5 : ℝ) / 6) * (2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6)))) +
        (x ^ ((5 : ℝ) / 6) * (8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3)) :=
      add_le_add (add_le_add (add_le_add h1.le h2.le) h4) h3.le
    _ = x ^ ((5 : ℝ) / 6) *
        ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
              (Real.sqrt (Real.log x / 3 - Real.log 3) +
                1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
            8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
          4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6)) +
          2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := by ring

/-! ### Bracket-cell helpers, chat tag k9w3z -/

private lemma sqrt_le_of_le_sq_k9w3z (t b : ℝ) (hb : 0 ≤ b) (h : t ≤ b ^ 2) : Real.sqrt t ≤ b := by
  calc Real.sqrt t ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

private lemma le_sqrt_of_sq_le_k9w3z (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ t) : a ≤ Real.sqrt t := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

private lemma sq_02347_ub_k9w3z : Real.sqrt 0.2347 ≤ 0.484459 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_2_ub_k9w3z : Real.sqrt 2 ≤ 1.414214 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_3_ub_k9w3z : Real.sqrt 3 ≤ 1.732051 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_10172_ub_k9w3z : Real.sqrt (1.0172 * 0.2347) ≤ 0.488608 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_156_ub_k9w3z : Real.sqrt 15.6 ≤ 3.949684 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_145_lb_k9w3z : 3.807886 ≤ Real.sqrt 14.5 := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

private lemma sq_261_ub_k9w3z : Real.sqrt 26.1 ≤ 5.108816 := by
  apply sqrt_le_of_le_sq_k9w3z <;> norm_num

private lemma sq_468_lb_k9w3z : 6.841052 ≤ Real.sqrt 46.8 := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

private lemma sq_155_lb_k9w3z : 3.937003 ≤ Real.sqrt 15.5 := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

private lemma sq_166_lb_k9w3z : 4.074309 ≤ Real.sqrt 16.6 := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

private lemma sq_155166_lb_k9w3z : 0.966299 ≤ Real.sqrt (155 / 166) := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

private lemma sq_3_lb_k9w3z : 1.732050 ≤ Real.sqrt 3 := by
  apply le_sqrt_of_sq_le_k9w3z <;> norm_num

/-- LEAF: page 72, the bracket cell 15.6 <= sigma <= 16.6, bounded by
0.10198 (3 sigma)^{3/2}; the cellwise value is at most 0.09962 times that scale. -/
theorem caseA_large_bracket_cell1 (σ lc l3 tK isc : ℝ)
    (hσ1 : 15.6 ≤ σ) (hσ2 : σ ≤ 16.6)
    (hlc1 : 7.1 ≤ lc) (hlc2 : lc ≤ 8)
    (hl31 : 1 ≤ l3) (hl32 : l3 ≤ 1.1)
    (htK0 : 0 ≤ tK) (htK : tK ≤ 0.019419)
    (hi0 : 0 ≤ isc) (hi : isc ≤ 0.028575) :
    (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
      4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc +
      2 * (4 * Real.sqrt 0.2347) / 3 *
        ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
          (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
  have hσl3_lo : 14.5 ≤ σ - l3 := by linarith
  have hσl3_hi : σ - l3 ≤ 15.6 := by linarith
  have hσl3_pos : 0 < σ - l3 := by linarith
  have h2σlc_hi : 2 * σ - lc ≤ 26.1 := by linarith
  have h2σlc_pos : 0 < 2 * σ - lc := by linarith
  have hsqrt_σl3_lo : 3.807886 ≤ Real.sqrt (σ - l3) :=
    le_trans sq_145_lb_k9w3z (Real.sqrt_le_sqrt hσl3_lo)
  have hsqrt_σl3_hi : Real.sqrt (σ - l3) ≤ 3.949684 :=
    le_trans (Real.sqrt_le_sqrt hσl3_hi) sq_156_ub_k9w3z
  have hsqrt_2σlc_hi : Real.sqrt (2 * σ - lc) ≤ 5.108816 :=
    le_trans (Real.sqrt_le_sqrt h2σlc_hi) sq_261_ub_k9w3z
  have hsqrt_σl3_pos : 0 < Real.sqrt (σ - l3) := Real.sqrt_pos.mpr hσl3_pos
  have hinv : 1 / Real.sqrt (σ - l3) ≤ 1 / 3.807886 := by
    have hpos : 0 < (3.807886 : ℝ) := by norm_num
    exact (one_div_le_one_div hsqrt_σl3_pos hpos).mpr hsqrt_σl3_lo
  have hA : (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
        (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
      8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 ≤ 26.76491 := by
    have hbracket : Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3) ≤ 3.949684 + 1 / 3.807886 :=
      add_le_add hsqrt_σl3_hi hinv
    have hcoefA : 4 * Real.sqrt 0.2347 * Real.sqrt 2 ≤ 4 * 0.484459 * 1.414214 := by
      gcongr
      · exact sq_02347_ub_k9w3z
      · exact sq_2_ub_k9w3z
    have hP : 4 * Real.sqrt 0.2347 * Real.sqrt 2 * (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) ≤
        4 * 0.484459 * 1.414214 * (3.949684 + 1 / 3.807886) :=
      mul_le_mul hcoefA hbracket (by positivity) (by norm_num)
    have hQ : 8 * Real.sqrt (1.0172 * 0.2347) ≤ 8 * 0.488608 := by
      gcongr
      exact sq_10172_ub_k9w3z
    have hsum : (4 * Real.sqrt 0.2347 * Real.sqrt 2 * (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) ≤
        (4 * 0.484459 * 1.414214 * (3.949684 + 1 / 3.807886) + 8 * 0.488608) :=
      add_le_add hP hQ
    have hfinal := mul_le_mul hsum sq_3_ub_k9w3z (Real.sqrt_nonneg 3) (by norm_num)
    refine le_trans hfinal ?_
    norm_num
  have hB : 4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc ≤ 0.282894 := by
    have hcoefB : 4 * Real.sqrt 0.2347 ≤ 4 * 0.484459 := by
      gcongr
      exact sq_02347_ub_k9w3z
    have hB1 : 4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) ≤ 4 * 0.484459 * 5.108816 :=
      mul_le_mul hcoefB hsqrt_2σlc_hi (Real.sqrt_nonneg _) (by norm_num)
    have hB2 : 4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc ≤
        (4 * 0.484459 * 5.108816) * 0.028575 :=
      mul_le_mul hB1 hi hi0 (by norm_num)
    refine le_trans hB2 ?_
    norm_num
  have hC : 2 * (4 * Real.sqrt 0.2347) / 3 *
      ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
        (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤ 4.844031 := by
    have hg_hi : (2 * σ - lc) * Real.sqrt (2 * σ - lc) ≤ 26.1 * 5.108816 := by
      have hg1 : (2 * σ - lc) * Real.sqrt (2 * σ - lc) ≤ 26.1 * Real.sqrt 26.1 :=
        t_sqrt_t_monotone_k9w3z (by linarith) h2σlc_hi
      have hg2 : 26.1 * Real.sqrt 26.1 ≤ 26.1 * 5.108816 := by
        gcongr
        exact sq_261_ub_k9w3z
      exact le_trans hg1 hg2
    have hg_lo : 14.5 * 3.807886 ≤ (σ - l3) * Real.sqrt (σ - l3) := by
      have hg1 : 14.5 * Real.sqrt 14.5 ≤ (σ - l3) * Real.sqrt (σ - l3) :=
        t_sqrt_t_monotone_k9w3z (by norm_num) hσl3_lo
      have hg2 : 14.5 * 3.807886 ≤ 14.5 * Real.sqrt 14.5 := by
        gcongr
        exact sq_145_lb_k9w3z
      exact le_trans hg2 hg1
    set D := (2 * σ - lc) * Real.sqrt (2 * σ - lc) - (σ - l3) * Real.sqrt (σ - l3) with hDdef
    have hD : D ≤ 26.1 * 5.108816 - 14.5 * 3.807886 := by
      rw [hDdef]
      linarith
    have hD_nonneg : 0 ≤ D := by
      rw [hDdef]
      have hge : σ - l3 ≤ 2 * σ - lc := by linarith
      have h := t_sqrt_t_monotone_k9w3z (by linarith : 0 ≤ σ - l3) hge
      linarith
    have hS : tK + isc ≤ 0.047994 := by linarith
    have hS_nonneg : 0 ≤ tK + isc := by linarith
    have hcoefC_ub : 2 * (4 * Real.sqrt 0.2347) / 3 ≤ 2 * (4 * 0.484459) / 3 := by
      gcongr
      exact sq_02347_ub_k9w3z
    have hCD : 2 * (4 * Real.sqrt 0.2347) / 3 * D ≤ (2 * (4 * 0.484459) / 3) * (26.1 * 5.108816 - 14.5 * 3.807886) :=
      mul_le_mul hcoefC_ub hD hD_nonneg (by norm_num)
    have hCs : (2 * (4 * Real.sqrt 0.2347) / 3 * D) * (tK + isc) ≤
        ((2 * (4 * 0.484459) / 3) * (26.1 * 5.108816 - 14.5 * 3.807886)) * 0.047994 :=
      mul_le_mul hCD hS hS_nonneg (by norm_num)
    rw [hDdef]
    refine le_trans hCs ?_
    norm_num
  have hRHS : 32.650042 ≤ 0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
    have h3σ : 46.8 ≤ 3 * σ := by linarith
    have hg : 46.8 * Real.sqrt 46.8 ≤ (3 * σ) * Real.sqrt (3 * σ) :=
      t_sqrt_t_monotone_k9w3z (by norm_num) h3σ
    have hg2 : 46.8 * 6.841052 ≤ 46.8 * Real.sqrt 46.8 := by
      gcongr
      exact sq_468_lb_k9w3z
    have hinner : 46.8 * 6.841052 ≤ 3 * σ * Real.sqrt (3 * σ) := le_trans hg2 hg
    have h1 : 0.10198 * (46.8 * 6.841052) ≤ 0.10198 * (3 * σ * Real.sqrt (3 * σ)) :=
      mul_le_mul_of_nonneg_left hinner (by norm_num)
    refine le_trans ?_ h1
    norm_num
  have hsum := add_le_add (add_le_add hA hB) hC
  have hnum : (26.76491 : ℝ) + 0.282894 + 4.844031 ≤ 32.650042 := by norm_num
  linarith
/-! ### Coefficient bounds for `caseA_large_bracket_cell2`, chat tag k9w3z -/

private lemma cell2_coefA1_k9w3z : (4 * Real.sqrt 0.2347 * Real.sqrt 2 * Real.sqrt 3) / 16.6 ≤ 0.286 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16.6)).mpr
  have h : 4 * Real.sqrt 0.2347 * Real.sqrt 2 * Real.sqrt 3 ≤
      4 * 0.484459 * 1.414214 * 1.732051 := by
    gcongr
    · exact sq_02347_ub_k9w3z
    · exact sq_2_ub_k9w3z
    · exact sq_3_ub_k9w3z
  refine le_trans h ?_
  norm_num

private lemma cell2_coefA2_k9w3z : (4 * Real.sqrt 0.2347 * Real.sqrt 2 * Real.sqrt 3) / Real.sqrt 15.5 ≤
    0.0179 * (16.6 * Real.sqrt 16.6) := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15.5))).mpr
  have hnum : 4 * Real.sqrt 0.2347 * Real.sqrt 2 * Real.sqrt 3 ≤
      4 * 0.484459 * 1.414214 * 1.732051 := by
    gcongr
    · exact sq_02347_ub_k9w3z
    · exact sq_2_ub_k9w3z
    · exact sq_3_ub_k9w3z
  have hmid : (4 * 0.484459 * 1.414214 * 1.732051 : ℝ) ≤
      0.0179 * (16.6 * 4.074309) * 3.937003 := by norm_num
  have hden : 0.0179 * (16.6 * 4.074309) * 3.937003 ≤
      0.0179 * (16.6 * Real.sqrt 16.6) * Real.sqrt 15.5 := by
    gcongr
    · exact sq_166_lb_k9w3z
    · exact sq_155_lb_k9w3z
  exact le_trans hnum (le_trans hmid hden)

private lemma cell2_coefA3_k9w3z : 8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3 ≤
    0.1002 * (16.6 * Real.sqrt 16.6) := by
  have hnum : 8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3 ≤
      8 * 0.488608 * 1.732051 := by
    gcongr
    · exact sq_10172_ub_k9w3z
    · exact sq_3_ub_k9w3z
  have hmid : (8 * 0.488608 * 1.732051 : ℝ) ≤ 0.1002 * (16.6 * 4.074309) := by norm_num
  have hden : 0.1002 * (16.6 * 4.074309) ≤ 0.1002 * (16.6 * Real.sqrt 16.6) := by
    gcongr
    exact sq_166_lb_k9w3z
  exact le_trans hnum (le_trans hmid hden)

private lemma cell2_coefB_k9w3z : (4 * Real.sqrt 0.2347 * Real.sqrt 2 * 0.028575) / 16.6 ≤ 0.0048 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16.6)).mpr
  have h : 4 * Real.sqrt 0.2347 * Real.sqrt 2 * 0.028575 ≤
      4 * 0.484459 * 1.414214 * 0.028575 := by
    gcongr
    · exact sq_02347_ub_k9w3z
    · exact sq_2_ub_k9w3z
  refine le_trans h ?_
  norm_num

private lemma cell2_coefC_k9w3z : 2 * (4 * Real.sqrt 0.2347) / 3 * (0.047994 : ℝ) *
    (2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) ≤ 0.12 := by
  have h1 : 2 * (4 * Real.sqrt 0.2347) / 3 * (0.047994 : ℝ) ≤
      2 * (4 * 0.484459) / 3 * (0.047994 : ℝ) := by
    gcongr
    exact sq_02347_ub_k9w3z
  have h2 : 2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166) ≤
      2 * 1.414214 - (155 / 166 : ℝ) * 0.966299 := by
    have h2a : 2 * Real.sqrt 2 ≤ 2 * 1.414214 :=
      mul_le_mul_of_nonneg_left sq_2_ub_k9w3z (by norm_num)
    have h2b : (155 / 166 : ℝ) * 0.966299 ≤ (155 / 166 : ℝ) * Real.sqrt (155 / 166) :=
      mul_le_mul_of_nonneg_left sq_155166_lb_k9w3z (by norm_num)
    linarith
  have hnonneg : 0 ≤ 2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166) := by
    have hsq : Real.sqrt (155 / 166) ≤ 1 := by
      apply sqrt_le_of_le_sq_k9w3z <;> norm_num
    have h155 : (155 / 166 : ℝ) * Real.sqrt (155 / 166) ≤ 1 := by
      nlinarith [sq_155166_lb_k9w3z]
    have h2ge : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
        apply le_sqrt_of_sq_le_k9w3z <;> norm_num
      nlinarith
    nlinarith
  refine le_trans (mul_le_mul h1 h2 hnonneg (by positivity)) ?_
  norm_num

private lemma cell2_diff_nonneg_k9w3z : 0 ≤ 2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166) := by
  have hsq : Real.sqrt (155 / 166) ≤ 1 := by
    apply sqrt_le_of_le_sq_k9w3z <;> norm_num
  have h155 : (155 / 166 : ℝ) * Real.sqrt (155 / 166) ≤ 1 := by
    nlinarith [sq_155166_lb_k9w3z]
  have h2ge : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      apply le_sqrt_of_sq_le_k9w3z <;> norm_num
    nlinarith
  nlinarith

/-- LEAF: page 72, the bracket cell sigma >= 16.6, bounded by
0.10198 (3 sigma)^{3/2}; the cellwise value is at most 0.10047 times that scale. -/
theorem caseA_large_bracket_cell2 (σ lc l3 tK isc : ℝ)
    (hσ : 16.6 ≤ σ)
    (hlc1 : 7.1 ≤ lc) (hlc2 : lc ≤ 8)
    (hl31 : 1 ≤ l3) (hl32 : l3 ≤ 1.1)
    (htK0 : 0 ≤ tK) (htK : tK ≤ 0.019419)
    (hi0 : 0 ≤ isc) (hi : isc ≤ 0.028575) :
    (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
      4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc +
      2 * (4 * Real.sqrt 0.2347) / 3 *
        ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
          (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
  have hσpos : 0 < σ := by linarith
  have hs_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσpos
  set R := σ * Real.sqrt σ with hRdef
  have hR_pos : 0 < R := by rw [hRdef]; positivity
  have hR_lo : 16.6 * Real.sqrt 16.6 ≤ R := by
    rw [hRdef]
    exact t_sqrt_t_monotone_k9w3z (by norm_num) hσ
  have hσl3_lo : 15.5 ≤ σ - l3 := by linarith
  have hσl3_nonneg : 0 ≤ σ - l3 := by linarith
  have h2σlc_nonneg : 0 ≤ 2 * σ - lc := by linarith
  have hsqrt_le : Real.sqrt σ ≤ R / 16.6 := by
    rw [hRdef]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16.6)).mpr
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg σ)
  have hsqrt_σl3_lo : Real.sqrt 15.5 ≤ Real.sqrt (σ - l3) := Real.sqrt_le_sqrt hσl3_lo
  have hsqrt_σl3_hi : Real.sqrt (σ - l3) ≤ Real.sqrt σ :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_2σ : Real.sqrt (2 * σ - lc) ≤ Real.sqrt (2 * σ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt2σ_eq : Real.sqrt (2 * σ) = Real.sqrt 2 * Real.sqrt σ :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) σ
  set c1 := 4 * Real.sqrt 0.2347 * Real.sqrt 2 * Real.sqrt 3 with hc1def
  have hc1_nonneg : 0 ≤ c1 := by rw [hc1def]; positivity
  have hA1 : c1 * Real.sqrt (σ - l3) ≤ 0.286 * R := by
    calc
      c1 * Real.sqrt (σ - l3) ≤ c1 * Real.sqrt σ :=
        mul_le_mul_of_nonneg_left hsqrt_σl3_hi hc1_nonneg
      _ ≤ c1 * (R / 16.6) := mul_le_mul_of_nonneg_left hsqrt_le hc1_nonneg
      _ = (c1 / 16.6) * R := by ring
      _ ≤ 0.286 * R := by
        rw [hc1def]
        exact mul_le_mul_of_nonneg_right cell2_coefA1_k9w3z hR_pos.le
  have hA2 : c1 * (1 / Real.sqrt (σ - l3)) ≤ 0.0179 * R := by
    calc
      c1 * (1 / Real.sqrt (σ - l3)) = c1 / Real.sqrt (σ - l3) := by ring
      _ ≤ c1 / Real.sqrt 15.5 :=
        div_le_div_of_nonneg_left hc1_nonneg (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 15.5))
          hsqrt_σl3_lo
      _ ≤ 0.0179 * (16.6 * Real.sqrt 16.6) := by
        rw [hc1def]
        exact cell2_coefA2_k9w3z
      _ ≤ 0.0179 * R := mul_le_mul_of_nonneg_left hR_lo (by norm_num)
  have hA3 : 8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3 ≤ 0.1002 * R :=
    le_trans cell2_coefA3_k9w3z (mul_le_mul_of_nonneg_left hR_lo (by norm_num))
  have hBig : (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
        (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
      8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 ≤ (0.286 + 0.0179 + 0.1002) * R := by
    have hdistrib : (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 =
        c1 * Real.sqrt (σ - l3) + c1 * (1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347) * Real.sqrt 3 := by
      rw [hc1def]
      ring
    rw [hdistrib]
    have hsum := add_le_add (add_le_add hA1 hA2) hA3
    have hcoef : 0.286 * R + 0.0179 * R + 0.1002 * R = (0.286 + 0.0179 + 0.1002 : ℝ) * R := by ring
    rw [hcoef] at hsum
    exact hsum
  have hB : 4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc ≤ 0.0048 * R := by
    have h1 : 4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc ≤
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ) * 0.028575 := by
      have hA : 0 ≤ 4 * Real.sqrt 0.2347 := by positivity
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsqrt_2σ hA
      · exact hi
      · exact hi0
      · positivity
    refine le_trans h1 ?_
    calc
      4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ) * 0.028575 =
          (4 * Real.sqrt 0.2347 * Real.sqrt 2 * 0.028575) * Real.sqrt σ := by
        rw [hsqrt2σ_eq]
        ring
      _ ≤ (4 * Real.sqrt 0.2347 * Real.sqrt 2 * 0.028575) * (R / 16.6) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ((4 * Real.sqrt 0.2347 * Real.sqrt 2 * 0.028575) / 16.6) * R := by ring
      _ ≤ 0.0048 * R := mul_le_mul_of_nonneg_right cell2_coefB_k9w3z hR_pos.le
  have hC : 2 * (4 * Real.sqrt 0.2347) / 3 *
      ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
        (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤ 0.12 * R := by
    have hg_hi : (2 * σ - lc) * Real.sqrt (2 * σ - lc) ≤ 2 * Real.sqrt 2 * R := by
      calc
        (2 * σ - lc) * Real.sqrt (2 * σ - lc) ≤ (2 * σ) * Real.sqrt (2 * σ) :=
          t_sqrt_t_monotone_k9w3z h2σlc_nonneg (by linarith)
        _ = 2 * Real.sqrt 2 * R := by
          rw [hRdef, hsqrt2σ_eq]
          ring
    have hg_lo : ((155 : ℝ) / 166) * Real.sqrt (155 / 166) * R ≤
        (σ - l3) * Real.sqrt (σ - l3) := by
      have h1 : ((155 : ℝ) / 166) * σ ≤ σ - l3 := by
        have hσ166 : (166 : ℝ) / 10 ≤ σ := by linarith
        nlinarith
      calc
        ((155 : ℝ) / 166) * Real.sqrt (155 / 166) * R =
            ((155 : ℝ) / 166) * σ * (Real.sqrt (155 / 166) * Real.sqrt σ) := by
          rw [hRdef]
          ring
        _ = ((155 : ℝ) / 166) * σ * Real.sqrt ((155 : ℝ) / 166 * σ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 155 / 166) σ]
        _ ≤ (σ - l3) * Real.sqrt (σ - l3) := by
          apply mul_le_mul
          · exact h1
          · exact Real.sqrt_le_sqrt h1
          · exact Real.sqrt_nonneg _
          · exact hσl3_nonneg
    have hD_nonneg : 0 ≤ (2 * σ - lc) * Real.sqrt (2 * σ - lc) -
        (σ - l3) * Real.sqrt (σ - l3) := by
      have hge : σ - l3 ≤ 2 * σ - lc := by linarith
      have h := t_sqrt_t_monotone_k9w3z hσl3_nonneg hge
      linarith
    have hS : tK + isc ≤ (0.047994 : ℝ) := by linarith
    have hS_nonneg : 0 ≤ tK + isc := by linarith
    set D := (2 * σ - lc) * Real.sqrt (2 * σ - lc) - (σ - l3) * Real.sqrt (σ - l3) with hDdef
    have hD : D ≤ (2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) * R := by
      rw [hDdef]
      linarith
    have hcoefCnonneg : 0 ≤ 2 * (4 * Real.sqrt 0.2347) / 3 := by positivity
    have hDR_nonneg : 0 ≤ (2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) * R :=
      mul_nonneg cell2_diff_nonneg_k9w3z hR_pos.le
    have hcoefDR_nonneg : 0 ≤ (2 * (4 * Real.sqrt 0.2347) / 3) *
        ((2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) * R) :=
      mul_nonneg hcoefCnonneg hDR_nonneg
    calc
      2 * (4 * Real.sqrt 0.2347) / 3 * D * (tK + isc) ≤
          (2 * (4 * Real.sqrt 0.2347) / 3) *
            ((2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) * R) * (tK + isc) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hD hcoefCnonneg
        · rfl
        · exact hS_nonneg
        · exact hcoefDR_nonneg
      _ ≤ (2 * (4 * Real.sqrt 0.2347) / 3) *
            ((2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166)) * R) * (0.047994 : ℝ) := by
        apply mul_le_mul
        · rfl
        · exact hS
        · exact hS_nonneg
        · exact hcoefDR_nonneg
      _ = (2 * (4 * Real.sqrt 0.2347) / 3 * (0.047994 : ℝ) *
            (2 * Real.sqrt 2 - (155 / 166 : ℝ) * Real.sqrt (155 / 166))) * R := by ring
      _ ≤ 0.12 * R := mul_le_mul_of_nonneg_right cell2_coefC_k9w3z hR_pos.le
  have hRHS : 0.529903 * R ≤ 0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
    have hcoef : (0.529903 : ℝ) ≤ 0.10198 * (3 * Real.sqrt 3) := by
      have h : 0.10198 * (3 * 1.732050) ≤ 0.10198 * (3 * Real.sqrt 3) := by
        gcongr
        exact sq_3_lb_k9w3z
      refine le_trans ?_ h
      norm_num
    have h1 : 0.529903 * R ≤ (0.10198 * (3 * Real.sqrt 3)) * R :=
      mul_le_mul_of_nonneg_right hcoef hR_pos.le
    refine le_trans h1 ?_
    rw [hRdef]
    have hsqrt3σ : Real.sqrt (3 * σ) = Real.sqrt 3 * Real.sqrt σ :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) σ
    rw [hsqrt3σ]
    apply le_of_eq
    ring
  have hsum := add_le_add (add_le_add hBig hB) hC
  have hcoefsum : ((0.286 + 0.0179 + 0.1002) * R + 0.0048 * R) + 0.12 * R ≤ 0.529903 * R := by
    have heq : ((0.286 + 0.0179 + 0.1002) * R + 0.0048 * R) + 0.12 * R =
        (0.286 + 0.0179 + 0.1002 + 0.0048 + 0.12 : ℝ) * R := by ring
    rw [heq]
    have hnum : (0.286 + 0.0179 + 0.1002 + 0.0048 + 0.12 : ℝ) ≤ 0.529903 := by norm_num
    exact mul_le_mul_of_nonneg_right hnum hR_pos.le
  exact le_trans hsum (le_trans hcoefsum hRHS)

private lemma sqrt_le_of_le_sq_s (t b : ℝ) (hb : 0 ≤ b) (h : t ≤ b ^ 2) : Real.sqrt t ≤ b := by
  calc Real.sqrt t ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

private lemma le_sqrt_of_sq_le_s (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ t) : a ≤ Real.sqrt t := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

private lemma log3_bounds_s : 1 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.1 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma logcc_bounds_s : 7.1 ≤ Real.log (500 * Real.sqrt 6) ∧
    Real.log (500 * Real.sqrt 6) ≤ 8 := by
  have h500 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsqrt6 : Real.log (Real.sqrt 6) = (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hval : Real.log (500 * Real.sqrt 6) =
      (2 * Real.log 2 + 3 * Real.log 5) + (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 (by norm_num)).ne', h500, hsqrt6]
  constructor <;> linarith [hval, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma exp2_le_s : Real.exp 2 ≤ 7.38906 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  calc Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    _ ≤ 7.38906 := by norm_num

private lemma sqrt_e2cc_le_s : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) ≤ 95.132 := by
  have h6 : Real.sqrt 6 ≤ 2.44949 := sqrt_le_of_le_sq_s 6 2.44949 (by norm_num) (by norm_num)
  have hcc : 500 * Real.sqrt 6 ≤ 1224.745 := by nlinarith [h6, Real.sqrt_nonneg 6]
  have hprod : Real.exp 2 * (500 * Real.sqrt 6) ≤ 7.38906 * 1224.745 :=
    mul_le_mul (exp2_le_s) hcc (by positivity) (by norm_num)
  exact sqrt_le_of_le_sq_s _ _ (by norm_num)
    (le_trans hprod (by norm_num : (7.38906 * 1224.745 : ℝ) ≤ 95.132 ^ 2))

private lemma sqrt_cc_ge_s : (34.996 : ℝ) ≤ Real.sqrt (500 * Real.sqrt 6) := by
  have h6 : (2.449489 : ℝ) ≤ Real.sqrt 6 :=
    le_sqrt_of_sq_le_s 2.449489 6 (by norm_num) (by norm_num)
  have hcc : (1224.7445 : ℝ) ≤ 500 * Real.sqrt 6 := by
    nlinarith [h6, Real.sqrt_nonneg 6]
  exact le_sqrt_of_sq_le_s 34.996 (500 * Real.sqrt 6) (by norm_num)
    (le_trans (by norm_num : (34.996 : ℝ) ^ 2 ≤ 1224.7445) hcc)

private lemma isc_le_s : 1 / Real.sqrt (500 * Real.sqrt 6) ≤ 0.028575 := by
  have h := sqrt_cc_ge_s
  have hpos : 0 < Real.sqrt (500 * Real.sqrt 6) := lt_of_lt_of_le (by norm_num) h
  rw [div_le_iff₀ hpos]
  nlinarith [h]

private lemma log_x_ge_s (x : ℝ) (hx : 2.16e20 ≤ x) : 46.8 ≤ Real.log x := by
  have hlog : Real.log (2.16e20) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hval : Real.log (2.16e20) =
      3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) := by
    rw [show (2.16e20 : ℝ) = (6000000 : ℝ) ^ 3 by norm_num, Real.log_pow]
    have h6 : (6000000 : ℝ) = 2 ^ 7 * 3 * 5 ^ 6 := by norm_num
    rw [h6, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlow : (15.6 : ℝ) < 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  linarith [hlog, hval, hlow]

private lemma x16_ge_s (x : ℝ) (hx : 2.16e20 ≤ x) : (2449.48 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
  have hx0 : 0 < x := by linarith
  have hx13 : (6000000 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (6000000 : ℝ) ^ (3 : ℕ))
      (by linarith : (6000000 : ℝ) ^ (3 : ℕ) ≤ x) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsq : (2449.48 : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 3) := by nlinarith [hx13]
  have hsqrt : (2449.48 : ℝ) ≤ Real.sqrt (x ^ ((1 : ℝ) / 3)) :=
    le_sqrt_of_sq_le_s 2449.48 _ (by norm_num) hsq
  have heq : x ^ ((1 : ℝ) / 6) = Real.sqrt (x ^ ((1 : ℝ) / 3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  rw [heq]
  exact hsqrt

private lemma tK_upper_s (x : ℝ) (hx : 2.16e20 ≤ x) :
    Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) ≤ 0.019419 := by
  have hnum := sqrt_e2cc_le_s
  have hr := x16_ge_s x hx
  have h1 : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 ≤ 95.132 / 2 :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have h2 : (95.132 / 2 : ℝ) / 2449.48 ≤ 0.019419 := by
    have hmul : (95.132 / 2 : ℝ) ≤ (0.019419 : ℝ) * 2449.48 := by norm_num
    exact (div_le_iff₀ (a := (0.019419 : ℝ)) (b := (95.132 / 2 : ℝ)) (c := (2449.48 : ℝ))
      (by norm_num : (0 : ℝ) < 2449.48)).mpr hmul
  have hstep : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) ≤
      (95.132 / 2) / 2449.48 :=
    div_le_div₀ (by positivity) h1 (by norm_num) hr
  linarith

/-- Assembly of Decomp119LeavesII.caseA_large from the five leaves, exact parent statement. -/
theorem caseA_large_split (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1)
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hlo : x / (2 * Real.exp 2 * U x) < q')
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    ‖II α x‖ ≤ 0.10198 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
  have hx0 : 0 < x := by linarith
  have hq0 : (0 : ℝ) < q' := by
    have hpos : 0 < x / (2 * Real.exp 2 * U x) := by
      apply div_pos hx0
      have hU : 0 < U x := by
        unfold U
        positivity
      positivity
    exact lt_trans hpos hlo
  have hq1 : 1 ≤ q' := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hq0))
  have h1 := caseA_large_bound534 x α hx a' q' δ' h2α hg hq1 hδ hhi
  have h2 := caseA_large_B_le x q' hx hlo hhi
  have h3 := caseA_large_Ebound_le_bracket x
    (Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x)) hx h2
  have h12 : ‖II α x‖ ≤ x ^ ((5 : ℝ) / 6) *
      ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) := le_trans h1 h3
  set σ : ℝ := Real.log x / 3 with hσdef
  set lc : ℝ := Real.log (500 * Real.sqrt 6) with hlcdef
  set l3 : ℝ := Real.log 3 with hl3def
  set tK : ℝ := Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) with htKdef
  set isc : ℝ := 1 / Real.sqrt (500 * Real.sqrt 6) with hiscdef
  have hσge : 15.6 ≤ σ := by
    rw [hσdef]
    have h := log_x_ge_s x hx
    linarith
  obtain ⟨hlc1, hlc2⟩ := logcc_bounds_s
  obtain ⟨hl31, hl32⟩ := log3_bounds_s
  have htK0 : 0 ≤ tK := by
    rw [htKdef]
    have hx16pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
    have hnum0 : 0 ≤ Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) := Real.sqrt_nonneg _
    positivity
  have htK : tK ≤ 0.019419 := by
    rw [htKdef]
    exact tK_upper_s x hx
  have hisc0 : 0 ≤ isc := by
    rw [hiscdef]
    positivity
  have hisc : isc ≤ 0.028575 := by
    rw [hiscdef]
    exact isc_le_s
  have hcell : ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
    rcases le_or_gt σ 16.6 with hle | hgt
    · exact caseA_large_bracket_cell1 σ lc l3 tK isc hσge hle hlc1 hlc2 hl31 hl32
        htK0 htK hisc0 hisc
    · exact caseA_large_bracket_cell2 σ lc l3 tK isc hgt.le hlc1 hlc2 hl31 hl32
        htK0 htK hisc0 hisc
  have hx56 : 0 ≤ x ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hx0.le _
  have hstep : x ^ ((5 : ℝ) / 6) *
      ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) ≤
      x ^ ((5 : ℝ) / 6) * (0.10198 * (3 * σ * Real.sqrt (3 * σ))) :=
    mul_le_mul_of_nonneg_left hcell hx56
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have h32 : Real.log x ^ ((3 : ℝ) / 2) = Real.log x * Real.sqrt (Real.log x) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlogpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc ‖II α x‖ ≤ x ^ ((5 : ℝ) / 6) *
        ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
              (Real.sqrt (Real.log x / 3 - Real.log 3) +
                1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
            8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
          4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6)) +
          2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := h12
    _ ≤ x ^ ((5 : ℝ) / 6) * (0.10198 * (3 * σ * Real.sqrt (3 * σ))) := hstep
    _ = 0.10198 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
        rw [hσdef, h32]
        have h3 : 3 * (Real.log x / 3) = Real.log x := by ring
        rw [h3]
        ring

end LeanLab.HelfgottArcs.Decomp119LeavesII
