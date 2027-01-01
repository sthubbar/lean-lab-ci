import LeanLab.RieselVaughan1983.DecompJ246

/-!
Split of the k = 1 threshold bound for theta above 908994923 into smaller leaves.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev MeasureTheory Set

namespace LeanLab.RieselVaughan1983

namespace Task202

/-- Reduction of the gap leaf to Dusart Lemma 3.3 and Proposition 5.1. -/
private theorem dusart2010_k1_gap_of_paper_inputs_q7m2x (x : ℝ) (hx : 0 < x)
    (h33 : ψ x - θ x - θ (sqrt x) < 1.777745 * x ^ (1 / 3 : ℝ))
    (h51 : θ (sqrt x) - sqrt x < sqrt x / 36260) :
    ψ x - θ x < 1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) := by
  have hS : 0 < sqrt x := sqrt_pos.mpr hx
  have hC : 0 < x ^ (1 / 3 : ℝ) := rpow_pos_of_pos hx _
  have h1 : sqrt x + sqrt x / 36260 < 1.00007 * sqrt x := by
    have h := mul_lt_mul_of_pos_right
      (show (1 : ℝ) + 1 / 36260 < 1.00007 by norm_num) hS
    calc
      sqrt x + sqrt x / 36260 = ((1 : ℝ) + 1 / 36260) * sqrt x := by ring
      _ < 1.00007 * sqrt x := h
  have h2 : 1.777745 * x ^ (1 / 3 : ℝ) < 1.78 * x ^ (1 / 3 : ℝ) :=
    mul_lt_mul_of_pos_right (by norm_num) hC
  linarith

/-- LEAF. The gap step: psi minus theta is at most the explicit square-root and
cube-root envelope. This is the step that bounds the prime-power contribution to
psi by direct elementary means, separating it from the main theta sum. -/
theorem dusart2010_k1_psi_theta_gap (x : ℝ) (hx : 0 < x) :
    ψ x - θ x < 1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF. The scalar budget step: on the analytic range above exp 22, the
square-root and cube-root envelope fits under the remaining share of the error
budget, namely one two-thousandth of x divided by log x. Pure real inequality,
no primes involved. -/
theorem dusart2010_k1_gap_budget (x : ℝ) (hx : exp 22 ≤ x) :
    1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) ≤ 1 / 2000 * x / log x := by
  have hx0 : 0 < x := (exp_pos (22 : ℝ)).trans_le hx
  have hL : 22 ≤ log x := by
    rw [← log_exp (22 : ℝ)]
    exact log_le_log (exp_pos _) hx
  have h := Task163.rs_gap_budget x hx0 hL
  have hsqrt : 0 ≤ sqrt x := sqrt_nonneg _
  have hcbrt : 0 ≤ x ^ (1 / 3 : ℝ) := rpow_nonneg hx0.le _
  have hleft : 1.00007 * sqrt x + 1.78 * x ^ (1 / 3 : ℝ) ≤
      1.001102 * sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
    nlinarith
  have hright : 3961 / 10000000 * x / log x ≤ 1 / 2000 * x / log x := by
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ log x)
    exact mul_le_mul_of_nonneg_right (by norm_num) hx0.le
  linarith

/-- Normalized endpoint arithmetic for the `k = 4` theta and explicit gap reduction. -/
private theorem dusart2010_k1_k4_gap_endpoint_q7m2x :
    0.78 / (22 : ℝ) ^ 3 +
      1.1062 * (22 / exp 11 + 22 / exp (44 / 3) + 22 / exp (88 / 5)) +
      361 / 450 * (22 ^ 3 / exp 22) + 480 * (22 / exp 22) ≤ 1 / 2000 := by
  have h11 : (59874 : ℝ) ≤ exp 11 := by
    have h := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 11
    norm_num at h ⊢
    linarith
  have h14 : (1202604 : ℝ) ≤ exp 14 := by
    have h := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 14
    norm_num at h ⊢
    linarith
  have h23 : (473 / 243 : ℝ) ≤ exp (2 / 3) := by
    have h := sum_le_exp_of_nonneg (x := (2 / 3 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  have h443 : (2340000 : ℝ) ≤ exp (44 / 3) := by
    rw [show (44 / 3 : ℝ) = 14 + 2 / 3 by ring, exp_add]
    have h := mul_le_mul h14 h23 (by norm_num) (exp_pos (14 : ℝ)).le
    norm_num at h ⊢
    linarith
  have h17 : (24000000 : ℝ) ≤ exp 17 := by
    have h := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 17
    norm_num at h ⊢
    linarith
  have h176 : (24000000 : ℝ) ≤ exp (88 / 5) :=
    h17.trans (exp_le_exp.mpr (by norm_num))
  have h22 : (3000000000 : ℝ) ≤ exp 22 := by
    have h := LeanLab.RieselVaughan1983.Lemma6Theta.exp_nat_ge 22
    norm_num at h ⊢
    linarith
  have h11' : 22 / exp 11 ≤ 22 / (59874 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h11
  have h443' : 22 / exp (44 / 3) ≤ 22 / (2340000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h443
  have h176' : 22 / exp (88 / 5) ≤ 22 / (24000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h176
  have h22' : 22 ^ 3 / exp 22 ≤ 22 ^ 3 / (3000000000 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h22
  have h22'' : 22 / exp 22 ≤ 22 / (3000000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h22
  calc
    _ ≤ 0.78 / (22 : ℝ) ^ 3 +
        1.1062 * (22 / 59874 + 22 / 2340000 + 22 / 24000000) +
        361 / 450 * (22 ^ 3 / 3000000000) + 480 * (22 / 3000000000) := by
      gcongr
    _ ≤ _ := by norm_num

private theorem dusart2010_k1_psi_upper_of_k4_gap_q7m2x (x : ℝ) (hx : exp 22 ≤ x)
    (hθ : |θ x - x| ≤ 0.78 * x / log x ^ 4)
    (hgap : ψ x - θ x ≤ 1.1062 * (sqrt x + x ^ (1 / 3 : ℝ) + x ^ (1 / 5 : ℝ)) +
      361 / 450 * log x ^ 2 + 480) :
    ψ x - x ≤ 1 / 2000 * x / log x := by
  have hx0 : 0 < x := (exp_pos (22 : ℝ)).trans_le hx
  have hL : 22 ≤ log x := by
    rw [← log_exp (22 : ℝ)]
    exact log_le_log (exp_pos _) hx
  have hL0 : 0 < log x := by linarith
  have hB : 0 < x / log x := div_pos hx0 hL0
  have hθ' : θ x - x ≤ 0.78 * x / log x ^ 4 := (abs_le.mp hθ).2
  have hmain : ψ x - x ≤ 0.78 * x / log x ^ 4 +
      (1.1062 * (sqrt x + x ^ (1 / 3 : ℝ) + x ^ (1 / 5 : ℝ)) +
        361 / 450 * log x ^ 2 + 480) := by
    linarith
  refine hmain.trans ?_
  have hL3 : (22 : ℝ) ^ 3 ≤ (log x) ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hthetaCoef : 0.78 / (log x) ^ 3 ≤ 0.78 / (22 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL3
  have hthetaId : 0.78 * x / (log x) ^ 4 = (0.78 / (log x) ^ 3) * (x / log x) := by
    field_simp [hL0.ne']
  have htheta : 0.78 * x / (log x) ^ 4 ≤ (0.78 / (22 : ℝ) ^ 3) * (x / log x) := by
    rw [hthetaId]
    exact mul_le_mul_of_nonneg_right hthetaCoef hB.le
  have hhalf : log x / sqrt x ≤ 22 / exp 11 := by
    have h := log_div_sqrt_antitoneOn
      (show exp 22 ∈ Ici (exp 2) from exp_le_exp.mpr (by norm_num))
      (show x ∈ Ici (exp 2) from (exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 22)).trans hx) hx
    have hs : sqrt (exp (22 : ℝ)) = exp 11 := by
      rw [sqrt_eq_rpow, ← exp_mul]
      norm_num
    dsimp only at h
    rw [log_exp, hs] at h
    exact h
  have hsqrtId : sqrt x = (log x / sqrt x) * (x / log x) := by
    field_simp [hL0.ne', (sqrt_pos.mpr hx0).ne']
    nlinarith [Real.sq_sqrt hx0.le]
  have hsqrt : 1.1062 * sqrt x ≤ (1.1062 * (22 / exp 11)) * (x / log x) := by
    calc
      1.1062 * sqrt x = 1.1062 * ((log x / sqrt x) * (x / log x)) :=
        congrArg (fun t : ℝ => 1.1062 * t) hsqrtId
      _ ≤ 1.1062 * ((22 / exp 11) * (x / log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hB.le) (by norm_num)
      _ = _ := by ring
  have htwo : log x / x ^ (2 / 3 : ℝ) ≤ 22 / exp (44 / 3) := by
    have h := log_div_self_rpow_antitoneOn (a := (2 / 3 : ℝ)) (by norm_num)
      (show exp 22 ∈ Ici (exp (2 / 3 : ℝ)⁻¹) from exp_le_exp.mpr (by norm_num))
      (show x ∈ Ici (exp (2 / 3 : ℝ)⁻¹) from
        (exp_le_exp.mpr (by norm_num : (2 / 3 : ℝ)⁻¹ ≤ 22)).trans hx) hx
    dsimp only at h
    rw [log_exp, ← exp_mul] at h
    norm_num only [show (22 : ℝ) * (2 / 3) = 44 / 3 by ring] at h
    exact h
  have hcbrtId : x ^ (1 / 3 : ℝ) = (log x / x ^ (2 / 3 : ℝ)) * (x / log x) := by
    rw [show (1 / 3 : ℝ) = 1 - 2 / 3 by ring, rpow_sub hx0, rpow_one]
    field_simp [hL0.ne', (rpow_pos_of_pos hx0 (2 / 3 : ℝ)).ne']
  have hcbrt : 1.1062 * x ^ (1 / 3 : ℝ) ≤
      (1.1062 * (22 / exp (44 / 3))) * (x / log x) := by
    calc
      1.1062 * x ^ (1 / 3 : ℝ) =
          1.1062 * ((log x / x ^ (2 / 3 : ℝ)) * (x / log x)) := by rw [hcbrtId]
      _ ≤ 1.1062 * ((22 / exp (44 / 3)) * (x / log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo hB.le) (by norm_num)
      _ = _ := by ring
  have hfifthMono : log x / x ^ (4 / 5 : ℝ) ≤ 22 / exp (88 / 5) := by
    have h := log_div_self_rpow_antitoneOn (a := (4 / 5 : ℝ)) (by norm_num)
      (show exp 22 ∈ Ici (exp (4 / 5 : ℝ)⁻¹) from exp_le_exp.mpr (by norm_num))
      (show x ∈ Ici (exp (4 / 5 : ℝ)⁻¹) from
        (exp_le_exp.mpr (by norm_num : (4 / 5 : ℝ)⁻¹ ≤ 22)).trans hx) hx
    dsimp only at h
    rw [log_exp, ← exp_mul] at h
    norm_num only [show (22 : ℝ) * (4 / 5) = 88 / 5 by ring] at h
    exact h
  have hfifthId : x ^ (1 / 5 : ℝ) = (log x / x ^ (4 / 5 : ℝ)) * (x / log x) := by
    rw [show (1 / 5 : ℝ) = 1 - 4 / 5 by ring, rpow_sub hx0, rpow_one]
    field_simp [hL0.ne', (rpow_pos_of_pos hx0 (4 / 5 : ℝ)).ne']
  have hfifth : 1.1062 * x ^ (1 / 5 : ℝ) ≤
      (1.1062 * (22 / exp (88 / 5))) * (x / log x) := by
    calc
      1.1062 * x ^ (1 / 5 : ℝ) =
          1.1062 * ((log x / x ^ (4 / 5 : ℝ)) * (x / log x)) := by rw [hfifthId]
      _ ≤ 1.1062 * ((22 / exp (88 / 5)) * (x / log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfifthMono hB.le) (by norm_num)
      _ = _ := by ring
  have hcube : log x / x ^ (1 / 3 : ℝ) ≤ 22 / (exp 22) ^ (1 / 3 : ℝ) := by
    have h := log_div_self_rpow_antitoneOn (a := (1 / 3 : ℝ)) (by norm_num)
      (show exp 22 ∈ Ici (exp (1 / 3 : ℝ)⁻¹) from exp_le_exp.mpr (by norm_num))
      (show x ∈ Ici (exp (1 / 3 : ℝ)⁻¹) from
        (exp_le_exp.mpr (by norm_num : (1 / 3 : ℝ)⁻¹ ≤ 22)).trans hx) hx
    dsimp only at h
    rw [log_exp] at h
    exact h
  have hcubePow := pow_le_pow_left₀ (by positivity : 0 ≤ log x / x ^ (1 / 3 : ℝ)) hcube 3
  have hleftCube : (log x / x ^ (1 / 3 : ℝ)) ^ 3 = (log x) ^ 3 / x := by
    rw [div_pow]
    have hden : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rw [hden]
  have hrightCube : (22 / (exp 22) ^ (1 / 3 : ℝ)) ^ 3 = 22 ^ 3 / exp 22 := by
    rw [div_pow]
    have hden : ((exp 22) ^ (1 / 3 : ℝ)) ^ 3 = exp 22 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (exp_pos _).le]
      norm_num
    rw [hden]
  rw [hleftCube, hrightCube] at hcubePow
  have hlog2Id : (log x) ^ 2 = ((log x) ^ 3 / x) * (x / log x) := by
    field_simp [hL0.ne', hx0.ne']
  have hlog2 : 361 / 450 * (log x) ^ 2 ≤
      (361 / 450 * (22 ^ 3 / exp 22)) * (x / log x) := by
    calc
      361 / 450 * (log x) ^ 2 =
          361 / 450 * (((log x) ^ 3 / x) * (x / log x)) := by rw [hlog2Id]
      _ ≤ 361 / 450 * ((22 ^ 3 / exp 22) * (x / log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcubePow hB.le) (by norm_num)
      _ = _ := by ring
  have hone : log x / x ≤ 22 / exp 22 := by
    have h := log_div_self_rpow_antitoneOn (a := (1 : ℝ)) (by norm_num)
      (show exp 22 ∈ Ici (exp (1 : ℝ)⁻¹) from exp_le_exp.mpr (by norm_num))
      (show x ∈ Ici (exp (1 : ℝ)⁻¹) from
        (exp_le_exp.mpr (by norm_num : (1 : ℝ)⁻¹ ≤ 22)).trans hx) hx
    dsimp only at h
    rw [log_exp] at h
    simpa using h
  have hconst : 480 ≤ (480 * (22 / exp 22)) * (x / log x) := by
    calc
      480 = 480 * ((log x / x) * (x / log x)) := by
        field_simp [hL0.ne', hx0.ne']
      _ ≤ 480 * ((22 / exp 22) * (x / log x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hone hB.le) (by norm_num)
      _ = _ := by ring
  have hsum : 0.78 * x / (log x) ^ 4 +
      (1.1062 * (sqrt x + x ^ (1 / 3 : ℝ) + x ^ (1 / 5 : ℝ)) +
        361 / 450 * (log x) ^ 2 + 480) ≤
      (0.78 / (22 : ℝ) ^ 3 +
        1.1062 * (22 / exp 11 + 22 / exp (44 / 3) + 22 / exp (88 / 5)) +
        361 / 450 * (22 ^ 3 / exp 22) + 480 * (22 / exp 22)) * (x / log x) := by
    nlinarith [htheta, hsqrt, hcbrt, hfifth, hlog2, hconst]
  have hend := dusart2010_k1_k4_gap_endpoint_q7m2x
  have hend' := mul_le_mul_of_nonneg_right hend hB.le
  simpa only [mul_div_assoc] using hsum.trans hend'

/-- LEAF. The analytic upper estimate: above exp 22, psi does not overshoot x
by more than one two-thousandth of x divided by log x. This is the upper half
of the pointwise prime-power error estimate on which the threshold rests. -/
theorem dusart2010_k1_psi_upper (x : ℝ) (hx : exp 22 ≤ x) :
    ψ x - x ≤ 1 / 2000 * x / log x := by
  sorry

private theorem dusart2010_k1_psi_lower_of_k4_q7m2x (x : ℝ) (hx : exp 22 ≤ x)
    (hθ : |θ x - x| ≤ 0.78 * x / log x ^ 4) :
    x - ψ x ≤ 1 / 2000 * x / log x := by
  have hx0 : 0 < x := (exp_pos (22 : ℝ)).trans_le hx
  have hL : 22 ≤ log x := by
    rw [← log_exp (22 : ℝ)]
    exact log_le_log (exp_pos _) hx
  have hL0 : 0 < log x := by linarith
  have hB : 0 < x / log x := div_pos hx0 hL0
  have hθ' : x - θ x ≤ 0.78 * x / log x ^ 4 := by
    have h := (abs_le.mp hθ).1
    linarith
  have hgap : 0 ≤ ψ x - θ x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hmain : x - ψ x ≤ 0.78 * x / log x ^ 4 := by
    linarith
  refine hmain.trans ?_
  have hL3 : (22 : ℝ) ^ 3 ≤ (log x) ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hcoef0 : 0.78 / (log x) ^ 3 ≤ 0.78 / (22 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL3
  have hcoef : 0.78 / (log x) ^ 3 ≤ 1 / 2000 :=
    hcoef0.trans (by norm_num)
  have hid : 0.78 * x / (log x) ^ 4 = (0.78 / (log x) ^ 3) * (x / log x) := by
    field_simp [hL0.ne']
  calc
    0.78 * x / (log x) ^ 4 = (0.78 / (log x) ^ 3) * (x / log x) := hid
    _ ≤ (1 / 2000) * (x / log x) := mul_le_mul_of_nonneg_right hcoef hB.le
    _ = _ := by ring

/-- LEAF. The analytic lower estimate: above exp 22, psi does not fall short of
x by more than one two-thousandth of x divided by log x. This is the lower half
of the pointwise prime-power error estimate on which the threshold rests. -/
theorem dusart2010_k1_psi_lower (x : ℝ) (hx : exp 22 ≤ x) :
    x - ψ x ≤ 1 / 2000 * x / log x := by
  sorry

private theorem dusart2010_k1_theta_abs_of_k4_q7m2x (x : ℝ) (hx : 908994923 ≤ x)
    (hθ : |θ x - x| ≤ 0.78 * x / log x ^ 4) :
    |θ x - x| < 1 / 1000 * x / log x := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := log_pos (by linarith)
  have hB : 0 < x / log x := div_pos hx0 hL0
  have h20 : exp 20 ≤ x := by
    have he : exp 20 ≤ (908994923 : ℝ) := by
      have h := pow_le_pow_left₀ (exp_pos (1 : ℝ)).le exp_one_lt_d9.le 20
      rw [exp_one_pow] at h
      exact h.trans (by norm_num)
    exact he.trans hx
  have hL : 20 ≤ log x := by
    rw [← log_exp (20 : ℝ)]
    exact log_le_log (exp_pos _) h20
  have hL3 : (20 : ℝ) ^ 3 ≤ (log x) ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hcoef0 : 0.78 / (log x) ^ 3 ≤ 0.78 / (20 : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hL3
  have hcoef : 0.78 / (log x) ^ 3 < 1 / 1000 :=
    hcoef0.trans_lt (by norm_num)
  have hid : 0.78 * x / (log x) ^ 4 = (0.78 / (log x) ^ 3) * (x / log x) := by
    field_simp [hL0.ne']
  have hstrict : 0.78 * x / (log x) ^ 4 < 1 / 1000 * x / log x := by
    rw [hid]
    have h := mul_lt_mul_of_pos_right hcoef hB
    simpa only [mul_div_assoc] using h
  exact lt_of_le_of_lt hθ hstrict

private theorem dusart2010_k1_band_upper_of_k4_q7m2x (x : ℝ) (hx : 908994923 ≤ x) (_hB : x ≤ exp 22)
    (hθ : |θ x - x| ≤ 0.78 * x / log x ^ 4) :
    θ x - x < 1 / 1000 * x / log x := by
  exact (abs_lt.mp (dusart2010_k1_theta_abs_of_k4_q7m2x x hx hθ)).2


/-- LEAF. The initial band, upper sign: on the closed band from the domain floor
908994923 up to exp 22, theta stays below x plus the allowed error. This is the
step where the budget is checked directly on the starting range, where the
analytic estimates on psi are not yet available. -/
theorem dusart2010_k1_band_upper (x : ℝ) (hx : 908994923 ≤ x) (hB : x ≤ exp 22) :
    θ x - x < 1 / 1000 * x / log x := by
  sorry

private theorem dusart2010_k1_band_lower_of_k4_q7m2x (x : ℝ) (hx : 908994923 ≤ x) (_hB : x ≤ exp 22)
    (hθ : |θ x - x| ≤ 0.78 * x / log x ^ 4) :
    x - θ x < 1 / 1000 * x / log x := by
  have h := (abs_lt.mp (dusart2010_k1_theta_abs_of_k4_q7m2x x hx hθ)).1
  linarith


/-- LEAF. The initial band, lower sign: on the closed band from the domain floor
908994923 up to exp 22, theta stays above x minus the allowed error. This is the
step where the budget is checked directly on the starting range, where the
analytic estimates on psi are not yet available. -/
theorem dusart2010_k1_band_lower (x : ℝ) (hx : 908994923 ≤ x) (hB : x ≤ exp 22) :
    x - θ x < 1 / 1000 * x / log x := by
  sorry

/-- Assembly: the k = 1 threshold bound for theta follows from the leaves above,
split at exp 22 between the directly checked initial band and the analytic range,
where the psi estimates and the gap envelope combine. -/
theorem dusart2010_theta_k1_split (x : ℝ) (hx : 908994923 ≤ x) : |θ x - x| < 1 / 1000 * x / log x := by
  have hx0 : 0 < x := by linarith
  by_cases hB : x ≤ exp 22
  · refine abs_lt.mpr ⟨?_, dusart2010_k1_band_upper x hx hB⟩
    linarith [dusart2010_k1_band_lower x hx hB]
  · have hE : exp 22 ≤ x := le_of_not_ge hB
    have hx1 : (1 : ℝ) < x :=
      (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 22)).trans_le hE
    have hL0 : 0 < log x := log_pos hx1
    have hp : 0 < x / log x := div_pos hx0 hL0
    have hmul : (1 : ℝ) / 2000 * x < 1 / 1000 * x :=
      mul_lt_mul_of_pos_right (by norm_num) hx0
    have hlt : 1 / 2000 * x / log x < 1 / 1000 * x / log x :=
      (div_lt_div_iff_of_pos_right hL0).mpr hmul
    have hup : θ x - x < 1 / 1000 * x / log x := by
      linarith [dusart2010_k1_psi_upper x hE, Chebyshev.theta_le_psi x, hlt]
    have hsum : 1 / 2000 * x / log x + 1 / 2000 * x / log x = 1 / 1000 * x / log x := by ring
    have hlow : x - θ x < 1 / 1000 * x / log x := by
      linarith [dusart2010_k1_psi_lower x hE, dusart2010_k1_psi_theta_gap x hx0,
        dusart2010_k1_gap_budget x hE, hsum]
    refine abs_lt.mpr ⟨?_, hup⟩
    linarith [hlow]

end Task202

end LeanLab.RieselVaughan1983
