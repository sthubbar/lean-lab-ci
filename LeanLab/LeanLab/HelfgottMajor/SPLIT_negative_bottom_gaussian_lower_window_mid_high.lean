import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid

/-!
Split of `negative_bottom_gaussian_lower_window_mid_high` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid` into two leaves, by
mechanism and not by further window shrinking.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43, where the Gaussian Mellin transform F_delta on the critical line is compared at the
ordinates of the low zeros with its value at ordinate minus one.

The sealed statement compares the norm of F_delta at real part one half and ordinate between minus
sixty seven forty eighths and minus eleven eighths, a window of width one forty eighth, with twice
its norm at ordinate minus one. The split is a value comparison at the midpoint minus one hundred
thirty three ninety sixths with factor three halves, and a Lipschitz bound in the ordinate for the
norm of F_delta on the window, with constant twenty four times the reference norm. The midpoint is
at distance at most one ninety sixth from every ordinate of the window, so the assembly gives three
halves plus one quarter, that is seven quarters, which is at most two.

Why the norm and not the value: for large smoothing parameter F_delta at real part one half behaves
like Gamma of s times a power of minus two pi i delta, whose ordinate derivative carries the factor
log of two pi delta. That factor only rotates the value, so a derivative bound for F_delta itself
relative to the reference norm is false for large delta, while the derivative of the norm stays
bounded. Both leaves are therefore stated relative to the reference norm, which decays like the
inverse square root of the parameter on both sides.

Numerics, mpmath at forty digits with the closed form through the parabolic cylinder function,
checked against direct quadrature, over delta in steps of one twentieth up to ten in modulus and at
plus and minus 15, 20, 30, 50, 100, 300, 1000 and 10000: the midpoint ratio is at most 1.00086, and
the difference quotients of the norm on a grid of thirteen ordinates are at most 0.99 times the
reference norm. Both leaves have a wide margin.

Both leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real Complex MeasureTheory Set LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

open Lean Elab Tactic Meta

private theorem wrap_norm_J_inf_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖ =
      Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) := by
  run_tac do
    let env ← getEnv
    let some (n, _) := env.constants.map₁.toList.find?
      (fun (n, _) => (toString n).endsWith ".norm_J_inf_eq") | throwError "missing norm_J_inf_eq"
    let c ← mkConstWithFreshMVarLevels n
    let g ← getMainGoal
    let gs ← g.apply c
    for h in gs do
      try h.assumption
      catch _ =>
        let (gs2, _) ← Lean.Elab.runTactic h (← `(tactic| first | assumption | linarith | norm_num))
        unless gs2.isEmpty do throwError "unresolved"

private theorem wrap_norm_J_sub_J_inf_le {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 2 * Real.pi ≤ W)
    {s : ℂ} (hre : s.re = 1 / 2) :
    ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) -
      (∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖ ≤
      3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  run_tac do
    let env ← getEnv
    let some (n, _) := env.constants.map₁.toList.find?
      (fun (n, _) => (toString n).endsWith ".norm_J_sub_J_inf_le") | throwError "missing norm_J_sub_J_inf_le"
    let c ← mkConstWithFreshMVarLevels n
    let g ← getMainGoal
    let gs ← g.apply c
    for h in gs do
      try h.assumption
      catch _ =>
        let (gs2, _) ← Lean.Elab.runTactic h (← `(tactic| first | assumption | linarith | norm_num))
        unless gs2.isEmpty do throwError "unresolved"

private theorem wrap_rayWeight_norm (t : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖(1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^
        ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
      2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
  run_tac do
    let env ← getEnv
    let some (n, _) := env.constants.map₁.toList.find?
      (fun (n, _) => (toString n).endsWith ".norm_rayWeight_one_cpow") | throwError "missing norm_rayWeight_one_cpow"
    let c ← mkConstWithFreshMVarLevels n
    let g ← getMainGoal
    let gs ← g.apply c
    for h in gs do
      try h.assumption
      catch _ =>
        let (gs2, _) ← Lean.Elab.runTactic h (← `(tactic| first | assumption | linarith | norm_num))
        unless gs2.isEmpty do throwError "unresolved"

private theorem wrap_mellin_norm_eq {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) :
    ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
      let σ : ℝ := if 0 ≤ δ then 1 else -1
      let W : ℝ := 2 * Real.pi * |δ|
      let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
      W ^ (-(1 / 2 : ℝ)) * ‖(1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s‖ *
        ‖(∫ v : ℝ in Set.Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))‖ := by
  run_tac do
    let env ← getEnv
    let some (n, _) := env.constants.map₁.toList.find?
      (fun (n, _) => (toString n).endsWith ".norm_mellin_gauss_eq") | throwError "missing norm_mellin_gauss_eq"
    let c ← mkConstWithFreshMVarLevels n
    let g ← getMainGoal
    let gs ← g.apply c
    for h in gs do
      try h.assumption
      catch _ =>
        let (gs2, _) ← Lean.Elab.runTactic h (← `(tactic| first | assumption | linarith | norm_num))
        unless gs2.isEmpty do throwError "unresolved"



private lemma d431_sqrt_pi_gt : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
  apply Real.le_sqrt_of_sq_le
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  norm_num at hpi ⊢
  linarith

private lemma d431_sqrt_pi_lt : Real.sqrt Real.pi ≤ 9 / 5 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  norm_num
  linarith

private lemma d431_exp3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]

private lemma d431_exp_pi_lt_234 : Real.exp Real.pi < (234 / 10 : ℝ) := by
  have hpi : Real.pi ≤ (315 / 100 : ℝ) := by
    have := Real.pi_lt_d2
    norm_num at this ⊢; linarith
  have he1 : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcube : (2719 / 1000 : ℝ) ^ 3 < 202 / 10 := by norm_num
  have h15 : Real.exp (15 / 100 : ℝ) ≤ 1162 / 1000 := by
    have hb := Real.exp_bound' (x := (15 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  calc Real.exp Real.pi ≤ Real.exp (315 / 100 : ℝ) := Real.exp_le_exp.mpr hpi
    _ = Real.exp 3 * Real.exp (15 / 100 : ℝ) := by
        rw [show (315 / 100 : ℝ) = 3 + 15 / 100 by norm_num, Real.exp_add]
    _ = (Real.exp 1) ^ 3 * Real.exp (15 / 100 : ℝ) := by rw [d431_exp3_eq]
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * Real.exp (15 / 100 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt he1) 3)
          (Real.exp_pos _).le
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * (1162 / 1000) :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ < (234 / 10 : ℝ) := by
        linarith

private lemma d431_exp_neg_pi_div_four_ge : (9 / 20 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
  have hpi : Real.pi / 4 < (63 / 80 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have h1 : Real.exp (-Real.pi / 4) = (Real.exp (Real.pi / 4))⁻¹ := by
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, ← Real.exp_neg]
  rw [h1]
  have hupper : Real.exp (Real.pi / 4) ≤ 20 / 9 := by
    calc Real.exp (Real.pi / 4) ≤ Real.exp (63 / 80 : ℝ) := Real.exp_le_exp.mpr hpi.le
      _ ≤ 20 / 9 := by
        have hb := Real.exp_bound' (x := (63 / 80 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
        norm_num [Nat.factorial] at hb
        linarith
  have hpos2 : 0 < Real.exp (Real.pi / 4) := Real.exp_pos _
  rw [inv_eq_one_div]
  rw [le_div_iff₀ hpos2]
  nlinarith

private lemma d431_exp_neg_3pi_32_le_3_4 : Real.exp (-(3 * Real.pi / 32)) ≤ (3 / 4 : ℝ) := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith
  have hxpos : 0 ≤ 3 * Real.pi / 32 := by positivity
  have hlow : 1 + (3 * Real.pi / 32) + (3 * Real.pi / 32)^2 / 2 ≥ 4 / 3 := by
    nlinarith
  have hexp : (4 / 3 : ℝ) ≤ Real.exp (3 * Real.pi / 32) := by
    have hq := Real.quadratic_le_exp_of_nonneg hxpos
    linarith
  have hinv : Real.exp (-(3 * Real.pi / 32)) = (Real.exp (3 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  linarith

private lemma d431_exp_3pi_32_le_7_5 : Real.exp (3 * Real.pi / 32) ≤ (7 / 5 : ℝ) := by
  have hx0 : 0 ≤ 3 * Real.pi / 32 := by positivity
  have hx1 : 3 * Real.pi / 32 ≤ (3 / 10 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hb := Real.exp_bound' (x := 3 * Real.pi / 32) hx0 (by linarith) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial] at hb
  have hsq : (3 * Real.pi / 32) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hcu : (3 * Real.pi / 32) ^ 3 ≤ (3 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
  nlinarith

private lemma d431_exp_19pi_192_le_7_5 : Real.exp (19 * Real.pi / 192) ≤ (7 / 5 : ℝ) := by
  have hx1 : 19 * Real.pi / 192 ≤ (8 / 25 : ℝ) := by
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hb := Real.exp_bound' (x := (8 / 25 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num [Nat.factorial] at hb
  calc Real.exp (19 * Real.pi / 192) ≤ Real.exp (8 / 25 : ℝ) := Real.exp_le_exp.mpr hx1
    _ ≤ (7 / 5 : ℝ) := by linarith

private lemma d431_exp_neg_33pi_32_le : Real.exp (-(33 * Real.pi / 32)) ≤ (1 / 25 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (2007 / 100 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2007 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
    calc (2007 / 100 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := hpow
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by positivity) (le_of_lt he1) 3
      _ = Real.exp 3 := d431_exp3_eq.symm
  have he02 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    have := Real.add_one_le_exp (1 / 5 : ℝ); norm_num at this ⊢; linarith
  have he039 : (1039 / 1000 : ℝ) ≤ Real.exp (39 / 1000 : ℝ) := by
    have := Real.add_one_le_exp (39 / 1000 : ℝ); norm_num at this ⊢; linarith
  have hprod : (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) ≥ 25 := by norm_num
  have hprod_le : (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) ≤
      Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) := by
    have h1 : (2007 / 100 : ℝ) * (6 / 5) ≤ Real.exp 3 * Real.exp (1 / 5 : ℝ) :=
      mul_le_mul he3 he02 (by norm_num) (Real.exp_pos _).le
    have h2 := mul_le_mul h1 he039 (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simpa [mul_assoc] using h2
  have hsplit : Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) =
      Real.exp (3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ)) := by
    rw [Real.exp_add, Real.exp_add]
  have hx : (33 * Real.pi / 32 : ℝ) ≥ 3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ) := by
    nlinarith
  have hexplow : 25 ≤ Real.exp (33 * Real.pi / 32) := by
    calc (25 : ℝ) ≤ (2007 / 100 : ℝ) * (6 / 5) * (1039 / 1000) := hprod
      _ ≤ Real.exp 3 * Real.exp (1 / 5 : ℝ) * Real.exp (39 / 1000 : ℝ) := hprod_le
      _ = Real.exp (3 + (1 / 5 : ℝ) + (39 / 1000 : ℝ)) := hsplit
      _ ≤ Real.exp (33 * Real.pi / 32) := Real.exp_le_exp.mpr hx
  have hpos : 0 < Real.exp (33 * Real.pi / 32) := Real.exp_pos _
  have hinv : Real.exp (-(33 * Real.pi / 32)) = (Real.exp (33 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num
  linarith

private lemma d431_two_rpow_neg_quarter_ge : (21 / 25 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hxpos : (0 : ℝ) ≤ 21 / 25 := by norm_num
  have hai : (4 : ℝ) * (1 / 4) = 1 := by norm_num
  have hsq : ((21 / 25 : ℝ) ^ (4 : ℝ)) ≤ (2 : ℝ) ^ ((-1 : ℝ)) := by
    have h2 : (2 : ℝ) ^ ((-1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg_one]; norm_num
    rw [h2]
    have h4 : ((21 / 25 : ℝ) ^ (4 : ℝ)) = (21 / 25 : ℝ) ^ 4 := Real.rpow_natCast _ _
    rw [h4]; norm_num
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hxpos _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hL : ((21 / 25 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 21 / 25 := by
    rw [← Real.rpow_mul hxpos]; norm_num
  have hR : ((2 : ℝ) ^ (-1 : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rwa [hL, hR] at h

private lemma d431_two_rpow_quarter_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 5 := by
  have hsq : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ (4 : ℝ) := by
    have h4 : ((6 / 5 : ℝ) ^ (4 : ℝ)) = (6 / 5 : ℝ) ^ 4 := Real.rpow_natCast _ _
    rw [h4]; norm_num
  have hxpos : (0 : ℝ) ≤ 6 / 5 := by norm_num
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hR : ((6 / 5 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 6 / 5 := by
    rw [← Real.rpow_mul hxpos]; norm_num
  rwa [hR] at h

private lemma d431_exp_pi_lt_232 : Real.exp Real.pi < (232 / 10 : ℝ) := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4
    norm_num at this ⊢; linarith
  have he1 : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h15 : Real.exp (177 / 1250 : ℝ) ≤ 11522 / 10000 := by
    have hb := Real.exp_bound' (x := (177 / 1250 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  calc Real.exp Real.pi ≤ Real.exp (31416 / 10000 : ℝ) := Real.exp_le_exp.mpr hpi
    _ = Real.exp 3 * Real.exp (177 / 1250 : ℝ) := by
        rw [show (31416 / 10000 : ℝ) = 3 + 177 / 1250 by norm_num, Real.exp_add]
    _ = (Real.exp 1) ^ 3 * Real.exp (177 / 1250 : ℝ) := by rw [d431_exp3_eq]
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * Real.exp (177 / 1250 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt he1) 3)
          (Real.exp_pos _).le
    _ ≤ (2719 / 1000 : ℝ) ^ 3 * (11522 / 10000) :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ < (232 / 10 : ℝ) := by norm_num

private lemma d431_exp_neg_11pi_32_le_3_8 : Real.exp (-(11 * Real.pi / 32)) ≤ (3 / 8 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hx : (1079 / 1000 : ℝ) ≤ 11 * Real.pi / 32 := by
    nlinarith
  have hx0 : 0 ≤ (1079 / 1000 : ℝ) := by norm_num
  have hlow : (8 / 3 : ℝ) ≤ Real.exp (1079 / 1000 : ℝ) := by
    have hb := Real.sum_le_exp_of_nonneg hx0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
    norm_num [Nat.factorial] at hb
    linarith
  have hlow2 : (8 / 3 : ℝ) ≤ Real.exp (11 * Real.pi / 32) :=
    le_trans hlow (Real.exp_le_exp.mpr hx)
  have hinv : Real.exp (-(11 * Real.pi / 32)) = (Real.exp (11 * Real.pi / 32))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hinv]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num
  linarith

private lemma d431_pi_bounds : (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) :=
  ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩

private lemma d431_log_le_half {v : ℝ} (hv : 1 ≤ v) : Real.log v ≤ v / 2 := by
  rw [Real.log_le_iff_le_exp (by linarith : 0 < v)]
  have hq := Real.quadratic_le_exp_of_nonneg (by nlinarith : 0 ≤ v / 2)
  nlinarith

private lemma d431_norm_J_integrand (σ W : ℝ) (t v : ℝ) (hv : 0 < v) :
    ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))‖ =
      v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv,
    Complex.norm_exp, Complex.norm_exp]
  have hre1 : ((((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1)).re = (1 / 2 : ℝ) - 1 := by simp
  have hre2 : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre3 : (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre1, hre2, hre3, Real.exp_zero, mul_one]
  ring

private lemma d431_integrableOn_J_integrand (σ W : ℝ) (t : ℝ) :
    IntegrableOn (fun v : ℝ =>
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) (Ioi (0 : ℝ)) := by
    simpa [mul_comm] using Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hm : AEStronglyMeasurable (fun v : ℝ =>
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
        Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1)) (Ioi (0 : ℝ)) := by
      intro x hx
      exact (continuousAt_ofReal_cpow_const x _ (Or.inr hx.ne')).continuousWithinAt
    have h2 : ContinuousOn (fun v : ℝ => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) (Ioi (0 : ℝ)) := by
      exact Continuous.continuousOn (by fun_prop)
    have h3 : ContinuousOn (fun v : ℝ => Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) (Ioi (0 : ℝ)) := by
      exact Continuous.continuousOn (by fun_prop)
    exact (h1.mul h2).mul h3
  refine hdom.mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with v hv
  have hv0 : 0 < v := hv
  rw [d431_norm_J_integrand σ W t v hv0]
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hpow]
  exact le_of_eq (mul_comm _ _)

private lemma d431_integrableOn_abs_log_exp_Ioc :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioc (0 : ℝ) 1) := by
  obtain ⟨⟨_, _⟩, ⟨hI1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (1 / 2 : ℝ)) (by norm_num)
  have h01 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    have hexp : (2⁻¹ : ℝ) - 1 = -(2⁻¹) := by norm_num
    have hexp2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
    simpa [hexp, hexp2] using hI1
  refine h01.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro x hx
    have hx0 : 0 < x := hx.1
    have ha : ContinuousAt (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have hb : ContinuousAt (fun v : ℝ => |Real.log v|) x := (Real.continuousAt_log hx0.ne').abs
    have hc : ContinuousAt (fun v : ℝ => Real.exp (-v)) x := by fun_prop
    exact ((ha.mul hb).mul hc).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hlog : |Real.log v| = -Real.log v := abs_of_nonpos (Real.log_nonpos hv0.le hv1)
    have hexp : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv0.le _),
      abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _), hlog]
    have hA : 0 ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) :=
      mul_nonneg (Real.rpow_nonneg hv0.le _) (neg_nonneg.mpr (Real.log_nonpos hv0.le hv1))
    calc v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * Real.exp (-v)
        ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * 1 := mul_le_mul_of_nonneg_left hexp hA
      _ = v ^ (-(1 / 2 : ℝ)) * (-Real.log v) := by ring

private lemma d431_integrableOn_abs_log_exp_Ioi :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioi (1 : ℝ)) := by
  have hgam := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
  have hdom : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (1 : ℝ)) := by
    have hsub : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) (Ioi (1 : ℝ)) :=
      hgam.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    simpa only [IntegrableOn, smul_eq_mul] using hsub.const_mul (1 / 2 : ℝ)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := by have hx' : (1 : ℝ) < x := hx; linarith
    have ha : ContinuousAt (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
    have hb : ContinuousAt (fun v : ℝ => |Real.log v|) x := (Real.continuousAt_log hx0.ne').abs
    have hc : ContinuousAt (fun v : ℝ => Real.exp (-v)) x := by fun_prop
    exact ((ha.mul hb).mul hc).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv1 : 1 ≤ v := le_of_lt hv
    have hv0 : 0 < v := by have hv' : (1 : ℝ) < v := hv; linarith
    have hlogpos : 0 ≤ Real.log v := Real.log_nonneg hv1
    have hlog : |Real.log v| = Real.log v := abs_of_nonneg hlogpos
    have hlog_le := d431_log_le_half hv1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv0.le _),
      abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _), hlog]
    have hbound : v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by
      have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((3 / 2 : ℝ) - 1) := by
        rw [show (3 / 2 : ℝ) - 1 = (-(1 / 2 : ℝ)) + 1 by norm_num,
          Real.rpow_add hv0, Real.rpow_one]
      have hvpow : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv0.le _
      calc v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ v ^ (-(1 / 2 : ℝ)) * (v / 2) :=
            mul_le_mul_of_nonneg_left hlog_le hvpow
        _ = (1 / 2 : ℝ) * (v ^ (-(1 / 2 : ℝ)) * v) := by ring
        _ = (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by rw [hpow]
    calc v ^ (-(1 / 2 : ℝ)) * Real.log v * Real.exp (-v)
        ≤ ((1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1)) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by ring

private lemma d431_integrableOn_abs_log_exp :
    IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) (Ioi (0 : ℝ)) := by
  have hIoc := d431_integrableOn_abs_log_exp_Ioc
  have hIoi := d431_integrableOn_abs_log_exp_Ioi
  have hIoi_eq : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)
  rw [← hIoi_eq]
  exact hIoc.union hIoi

private lemma d431_integral_abs_log_exp_le :
    ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ (43 / 10 : ℝ) := by
  have hIoc := d431_integrableOn_abs_log_exp_Ioc
  have hIoi := d431_integrableOn_abs_log_exp_Ioi
  have hIoi_eq : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)
  have hsplit : ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) =
      (∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) +
      (∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
    rw [← hIoi_eq]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc hIoi
  obtain ⟨⟨_, _⟩, ⟨hI1a, hV1a⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨⟨_, _⟩, ⟨hI1b, hV1b⟩, ⟨_, _⟩, ⟨_, _⟩⟩ :=
    P2MP1.GaussSmallBridge.real_integral_rpow_neg_log_pow_Ioc
      (a := (3 / 2 : ℝ)) (by norm_num)
  have hexp_a : (2⁻¹ : ℝ) - 1 = -(2⁻¹) := by norm_num
  have hexp_a2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  have hexp_b : (3 / 2 : ℝ) - 1 = (2⁻¹ : ℝ) := by norm_num
  have h01 : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    simpa [hexp_a, hexp_a2] using hI1a
  have h3 : IntegrableOn (fun v : ℝ => v ^ ((1 / 2 : ℝ)) * (-Real.log v)) (Ioc (0 : ℝ) 1) := by
    simpa [hexp_b, hexp_a2] using hI1b
  have hval1 : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) = 4 := by
    have h1 : (1 : ℝ) / (2⁻¹ : ℝ) ^ 2 = 4 := by norm_num
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    simpa [hexp_a, hexp_a2, h1, h2] using hV1a
  have hval3 : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ ((1 / 2 : ℝ)) * (-Real.log v) = 4 / 9 := by
    have h1 : (1 : ℝ) / (3 / 2 : ℝ) ^ 2 = 4 / 9 := by norm_num
    simpa [hexp_b, hexp_a2, h1] using hV1b
  have h3c : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (v ^ ((1 / 2 : ℝ)) * (-Real.log v))) (Ioc (0 : ℝ) 1) :=
    h3.const_mul (1 / 2 : ℝ)
  have hg1_int : IntegrableOn (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2)) (Ioc (0 : ℝ) 1) := by
    have hsub := h01.sub h3c
    refine hsub.congr_fun ?_ measurableSet_Ioc
    intro v hv
    have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((1 / 2 : ℝ)) := by
      calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv.1]
        _ = v ^ ((1 / 2 : ℝ)) := by norm_num
    simp only [Pi.sub_apply]
    rw [← hpow]
    ring
  have hleft : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ 34 / 9 := by
    have hmono : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤
        ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) := by
      apply integral_mono_ae hIoc hg1_int
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      have hv0 : 0 < v := hv.1
      have hv1 : v ≤ 1 := hv.2
      have hlog : |Real.log v| = -Real.log v := abs_of_nonpos (Real.log_nonpos hv0.le hv1)
      rw [hlog]
      have hexp_le : Real.exp (-v) ≤ 1 - v / 2 := by
        have hposv : 0 < Real.exp v := Real.exp_pos v
        have hge : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
        have h1 : Real.exp (-v) = (Real.exp v)⁻¹ := by
          rw [show -v = -(v) by ring, ← Real.exp_neg]
        rw [h1, inv_eq_one_div]
        have hle1 : 1 / Real.exp v ≤ 1 / (1 + v) := by
          exact one_div_le_one_div_of_le (by positivity) hge
        have hle2 : 1 / (1 + v) ≤ 1 - v / 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + v)]
          nlinarith [hv0, hv1]
        linarith
      have hA : 0 ≤ v ^ (-(1 / 2 : ℝ)) * (-Real.log v) :=
        mul_nonneg (Real.rpow_nonneg hv0.le _) (neg_nonneg.mpr (Real.log_nonpos hv0.le hv1))
      exact mul_le_mul_of_nonneg_left hexp_le hA
    have hval : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) = 34 / 9 := by
      have heq : ∫ v : ℝ in Ioc (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) * (-Real.log v) * (1 - v / 2) =
          ∫ v : ℝ in Ioc (0 : ℝ) 1, (v ^ (-(1 / 2 : ℝ)) * (-Real.log v) -
            (1 / 2 : ℝ) * (v ^ ((1 / 2 : ℝ)) * (-Real.log v))) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro v hv
        have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((1 / 2 : ℝ)) := by
          calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv.1]
            _ = v ^ ((1 / 2 : ℝ)) := by norm_num
        simp only [Pi.sub_apply]
        rw [← hpow]
        ring
      rw [heq, integral_sub h01 h3c, integral_const_mul, hval1, hval3]
      norm_num
    linarith
  have hright : ∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤ 1 / 2 := by
    have hgam := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3 / 2)
    have hg0 : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (0 : ℝ)) :=
      hgam.const_mul (1 / 2 : ℝ)
    have hg1 : IntegrableOn (fun v : ℝ => (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1))) (Ioi (1 : ℝ)) :=
      hg0.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    have hmono : ∫ v : ℝ in Ioi (1 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) ≤
        ∫ v : ℝ in Ioi (1 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by
      apply integral_mono_ae hIoi hg1
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      have hv0 : 0 < v := by have hv' : (1 : ℝ) < v := hv; linarith
      have hlogpos : 0 ≤ Real.log v := Real.log_nonneg hv1
      have hlog : |Real.log v| = Real.log v := abs_of_nonneg hlogpos
      have hlog_le := d431_log_le_half hv1
      rw [hlog]
      have hbound : v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by
        have hpow : v ^ (-(1 / 2 : ℝ)) * v = v ^ ((3 / 2 : ℝ) - 1) := by
          calc v ^ (-(1 / 2 : ℝ)) * v = v ^ (-(1 / 2 : ℝ)) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = v ^ (-(1 / 2 : ℝ) + 1) := by rw [← Real.rpow_add hv0]
            _ = v ^ ((3 / 2 : ℝ) - 1) := by norm_num
        have hvpow : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv0.le _
        calc v ^ (-(1 / 2 : ℝ)) * Real.log v ≤ v ^ (-(1 / 2 : ℝ)) * (v / 2) :=
              mul_le_mul_of_nonneg_left hlog_le hvpow
          _ = (1 / 2 : ℝ) * (v ^ (-(1 / 2 : ℝ)) * v) := by ring
          _ = (1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1) := by rw [hpow]
      calc v ^ (-(1 / 2 : ℝ)) * Real.log v * Real.exp (-v)
          ≤ ((1 / 2 : ℝ) * v ^ ((3 / 2 : ℝ) - 1)) * Real.exp (-v) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by ring
    have hsubset : ∫ v : ℝ in Ioi (1 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) ≤
        ∫ v : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) := by
      apply setIntegral_mono_set hg0 ?_ (Filter.Eventually.of_forall fun v hv => by
        simp only [mem_Ioi] at hv ⊢; linarith)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _))
    have htotal : ∫ v : ℝ in Ioi (0 : ℝ), (1 / 2 : ℝ) * (Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1)) ≤ 1 / 2 := by
      rw [integral_const_mul]
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 / 2 : ℝ)) (r := 1) (by norm_num) (by norm_num)
      have hgamma' : ∫ v : ℝ in Ioi (0 : ℝ), Real.exp (-v) * v ^ ((3 / 2 : ℝ) - 1) = Real.Gamma (3 / 2 : ℝ) := by
        simpa [mul_comm] using hgamma
      rw [hgamma']
      have hgamma_le : Real.Gamma (3 / 2 : ℝ) ≤ 1 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have hpi := d431_sqrt_pi_lt
        nlinarith
      nlinarith
    linarith
  rw [hsplit]
  linarith

private lemma d431_cpow_split (σ W : ℝ) {v : ℝ} (hv : 0 < v) (t1 t2 : ℝ) :
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) =
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
        Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  rw [Complex.cpow_def_of_ne_zero hvC, Complex.cpow_def_of_ne_zero hvC,
    ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (v : ℂ) = ((Real.log v : ℝ) : ℂ) := (Complex.ofReal_log hv.le).symm
  rw [hlog]
  push_cast
  ring

private lemma d431_J_integrand_diff_le (σ W : ℝ) {t1 t2 v : ℝ} (hv : 0 < v) :
    ‖((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
        ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)))‖ ≤
      |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
  let E1 : ℂ := Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
    Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  have hfac : ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) * E1) -
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) =
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) *
        (Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1) := by
    rw [d431_cpow_split σ W hv t1 t2]
    ring
  have hEq : ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
        ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) =
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1) *
        (Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1) := by
    simpa [E1, mul_assoc] using hfac
  rw [hEq, norm_mul]
  have hn2 : ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) * E1‖ =
      v ^ (-(1 / 2 : ℝ)) * Real.exp (-v) := by
    have := d431_norm_J_integrand σ W t2 v hv
    simpa [E1, mul_assoc] using this
  rw [hn2]
  have hexp_le : ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖ ≤
      |t1 - t2| * |Real.log v| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t1 - t2) * Real.log v)
    have habs : ‖((t1 - t2) * Real.log v : ℝ)‖ = |t1 - t2| * |Real.log v| := by
      rw [Real.norm_eq_abs, abs_mul]
    simpa [habs] using h
  calc (v ^ (-(1 / 2 : ℝ)) * Real.exp (-v)) *
        ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖
      ≤ (v ^ (-(1 / 2 : ℝ)) * Real.exp (-v)) * (|t1 - t2| * |Real.log v|) := by
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by ring

private lemma d431_J_int_diff_le (σ W : ℝ) (t1 t2 : ℝ) :
    ‖(∫ v : ℝ in Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))) -
      (∫ v : ℝ in Ioi (0 : ℝ),
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ)))‖ ≤
      (43 / 10 : ℝ) * |t1 - t2| := by
  let f1 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  let f2 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  have hf1 : IntegrableOn f1 (Ioi (0 : ℝ)) := d431_integrableOn_J_integrand σ W t1
  have hf2 : IntegrableOn f2 (Ioi (0 : ℝ)) := d431_integrableOn_J_integrand σ W t2
  have hsub : (∫ v : ℝ in Ioi (0 : ℝ), f1 v) - (∫ v : ℝ in Ioi (0 : ℝ), f2 v) =
      ∫ v : ℝ in Ioi (0 : ℝ), (f1 v - f2 v) := (integral_sub hf1 hf2).symm
  show ‖(∫ v : ℝ in Ioi (0 : ℝ), f1 v) - (∫ v : ℝ in Ioi (0 : ℝ), f2 v)‖ ≤ _
  rw [hsub]
  have hdiff : IntegrableOn (fun v : ℝ => f1 v - f2 v) (Ioi (0 : ℝ)) := hf1.sub hf2
  have hmaj : IntegrableOn (fun v : ℝ => |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v))) (Ioi (0 : ℝ)) :=
    d431_integrableOn_abs_log_exp.const_mul |t1 - t2|
  calc ‖∫ v : ℝ in Ioi (0 : ℝ), (f1 v - f2 v)‖
      ≤ ∫ v : ℝ in Ioi (0 : ℝ), ‖f1 v - f2 v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ in Ioi (0 : ℝ), |t1 - t2| * (v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v)) := by
        apply integral_mono_ae hdiff.norm hmaj
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
        exact d431_J_integrand_diff_le σ W hv
    _ = |t1 - t2| * ∫ v : ℝ in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * |Real.log v| * Real.exp (-v) := by
        rw [integral_const_mul]
    _ ≤ |t1 - t2| * (43 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left d431_integral_abs_log_exp_le (abs_nonneg _)
    _ = (43 / 10 : ℝ) * |t1 - t2| := by ring
private lemma d431_X_neg_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
        Real.sqrt (Real.cosh (Real.pi * t)) ≤ (1 / 20 : ℝ) := by
  have htn : t ≤ 0 := by linarith
  let u : ℝ := -t
  have hu : (11 / 8 : ℝ) ≤ u := by dsimp [u]; linarith
  have hden : Real.exp (Real.pi * u / 2) / Real.sqrt 2 ≤ Real.sqrt (Real.cosh (Real.pi * t)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (Real.exp (Real.pi * u / 2) / Real.sqrt 2) ^ 2 = Real.exp (Real.pi * u) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
      norm_num
      ring
    rw [hsq]
    have hcosh : Real.cosh (Real.pi * t) = (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 :=
      Real.cosh_eq _
    rw [hcosh]
    have hexp_eq : Real.exp (-(Real.pi * t)) = Real.exp (Real.pi * u) := by dsimp [u]; congr 1; ring
    rw [hexp_eq]
    have hpos := Real.exp_pos (Real.pi * t)
    nlinarith
  have hdenpos : 0 < Real.sqrt (Real.cosh (Real.pi * t)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hinv : 1 / Real.sqrt (Real.cosh (Real.pi * t)) ≤
      Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (Real.pi * u / 2) / Real.sqrt 2) hden
    have h' : 1 / (Real.exp (Real.pi * u / 2) / Real.sqrt 2) =
        Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
    simpa [h'] using h
  have hnum : Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) = Real.exp (-(Real.pi * u / 4)) := by
    dsimp [u]; congr 1; ring
  have hXeq : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) =
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t))) := by
    rw [hnum]; ring
  rw [hXeq]
  calc 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t)))
      ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(Real.pi * u / 4)) *
          (Real.sqrt 2 * Real.exp (-(Real.pi * u / 2))) := by
        gcongr
    _ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(3 * Real.pi * u / 4)) := by
        have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 = 2 ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hexp : Real.exp (-(Real.pi * u / 4)) * Real.exp (-(Real.pi * u / 2)) =
            Real.exp (-(3 * Real.pi * u / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h2, ← hexp]
        ring
    _ ≤ (6 / 5 : ℝ) * (1 / 25 : ℝ) := by
        have h2q := d431_two_rpow_quarter_le
        have hexp_le : Real.exp (-(3 * Real.pi * u / 4)) ≤ Real.exp (-(33 * Real.pi / 32)) := by
          apply Real.exp_le_exp.mpr
          have : 3 * Real.pi * u / 4 ≥ 33 * Real.pi / 32 := by nlinarith [Real.pi_pos]
          nlinarith
        have hexp_le2 := le_trans hexp_le d431_exp_neg_33pi_32_le
        exact mul_le_mul h2q hexp_le2 (Real.exp_nonneg _) (by norm_num)
    _ ≤ 1 / 20 := by norm_num

private lemma d431_X_pos_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
        Real.sqrt (Real.cosh (Real.pi * t)) ≤ (9 / 20 : ℝ) := by
  have htn : t ≤ 0 := by linarith
  let u : ℝ := -t
  have hu : (11 / 8 : ℝ) ≤ u := by dsimp [u]; linarith
  have hden : Real.exp (Real.pi * u / 2) / Real.sqrt 2 ≤ Real.sqrt (Real.cosh (Real.pi * t)) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : (Real.exp (Real.pi * u / 2) / Real.sqrt 2) ^ 2 = Real.exp (Real.pi * u) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
      norm_num
      ring
    rw [hsq]
    have hcosh : Real.cosh (Real.pi * t) = (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 :=
      Real.cosh_eq _
    rw [hcosh]
    have hexp_eq : Real.exp (-(Real.pi * t)) = Real.exp (Real.pi * u) := by dsimp [u]; congr 1; ring
    rw [hexp_eq]
    have hpos := Real.exp_pos (Real.pi * t)
    nlinarith
  have hdenpos : 0 < Real.sqrt (Real.cosh (Real.pi * t)) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hinv : 1 / Real.sqrt (Real.cosh (Real.pi * t)) ≤
      Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Real.exp (Real.pi * u / 2) / Real.sqrt 2) hden
    have h' : 1 / (Real.exp (Real.pi * u / 2) / Real.sqrt 2) =
        Real.sqrt 2 * Real.exp (-(Real.pi * u / 2)) := by
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
    simpa [h'] using h
  have hnum : Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) = Real.exp (Real.pi * u / 4) := by
    dsimp [u]; congr 1; ring
  have hXeq : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) =
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t))) := by
    rw [hnum]; ring
  rw [hXeq]
  calc 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
        (1 / Real.sqrt (Real.cosh (Real.pi * t)))
      ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * u / 4) *
          (Real.sqrt 2 * Real.exp (-(Real.pi * u / 2))) := by gcongr
    _ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(Real.pi * u / 4)) := by
        have h2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt 2 = 2 ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hexp : Real.exp (Real.pi * u / 4) * Real.exp (-(Real.pi * u / 2)) =
            Real.exp (-(Real.pi * u / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h2, ← hexp]
        ring
    _ ≤ (6 / 5 : ℝ) * (3 / 8 : ℝ) := by
        have h2q := d431_two_rpow_quarter_le
        have hexp_le : Real.exp (-(Real.pi * u / 4)) ≤ Real.exp (-(11 * Real.pi / 32)) := by
          apply Real.exp_le_exp.mpr
          have : Real.pi * u / 4 ≥ 11 * Real.pi / 32 := by nlinarith [Real.pi_pos]
          nlinarith
        exact mul_le_mul h2q (le_trans hexp_le d431_exp_neg_11pi_32_le_3_8) (Real.exp_nonneg _) (by norm_num)
    _ ≤ 9 / 20 := by norm_num

private lemma d431_sqrt_cosh_pi_le : Real.sqrt (Real.cosh Real.pi) ≤ 341 / 100 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
  have hpi := d431_exp_pi_lt_232
  have hpi_gt : (20 : ℝ) < Real.exp Real.pi := by
    have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : (20 : ℝ) < Real.exp 3 := by
      have hcube : (2718 / 1000 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt he1) 3
      calc (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := hcube
        _ = Real.exp 3 := d431_exp3_eq.symm
    calc (20 : ℝ) < Real.exp 3 := h3
      _ < Real.exp Real.pi := Real.exp_lt_exp.mpr Real.pi_gt_three
  have hneg : Real.exp (-Real.pi) ≤ 1 / 20 := by
    rw [show -Real.pi = -(Real.pi) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) (le_of_lt hpi_gt)
  have hcosh : Real.cosh Real.pi = (Real.exp Real.pi + Real.exp (-Real.pi)) / 2 := Real.cosh_eq _
  rw [hcosh]
  have hsq : (341 / 100 : ℝ) ^ 2 = 116281 / 10000 := by norm_num
  rw [← hsq]
  nlinarith [hpi, hneg]

private lemma d431_X_neg_ref_ge :
    (11 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1))) := by
  have hcosh_eq : Real.cosh (Real.pi * (-1)) = Real.cosh Real.pi := by
    rw [mul_neg, mul_one, Real.cosh_neg]
  have hexp_eq : Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) = Real.exp (-Real.pi / 4) := by
    congr 1; ring
  rw [hcosh_eq, hexp_eq]
  have hden := d431_sqrt_cosh_pi_le
  have hdenpos : 0 < Real.sqrt (Real.cosh Real.pi) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hnum : (21 / 25 : ℝ) * (9 / 20) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi / 4) := by
    exact mul_le_mul d431_two_rpow_neg_quarter_ge d431_exp_neg_pi_div_four_ge
      (by positivity) (Real.rpow_nonneg (by norm_num) _)
  have hfrac : (11 / 100 : ℝ) ≤ (21 / 25 : ℝ) * (9 / 20) / (341 / 100) := by norm_num
  have hdiv : (21 / 25 : ℝ) * (9 / 20) / (341 / 100) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (-Real.pi / 4) / Real.sqrt (Real.cosh Real.pi) := by
    exact div_le_div₀ (by positivity) hnum hdenpos hden
  exact le_trans hfrac hdiv

private lemma d431_X_pos_ref_ge :
    (49 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1))) := by
  have hcosh_eq : Real.cosh (Real.pi * (-1)) = Real.cosh Real.pi := by
    rw [mul_neg, mul_one, Real.cosh_neg]
  have hexp_eq : Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) = Real.exp (Real.pi / 4) := by
    congr 1; ring
  rw [hcosh_eq, hexp_eq]
  have hden := d431_sqrt_cosh_pi_le
  have hdenpos : 0 < Real.sqrt (Real.cosh Real.pi) := Real.sqrt_pos.mpr (Real.cosh_pos _)
  have hexpge : (2 : ℝ) ≤ Real.exp (Real.pi / 4) := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi / 4)
    nlinarith
  have hnum : (42 / 25 : ℝ) ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) := by
    have h1 := d431_two_rpow_neg_quarter_ge
    have hmul : (21 / 25 : ℝ) * 2 ≤ 2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) :=
      mul_le_mul h1 hexpge (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    norm_num at hmul ⊢
    exact hmul
  have hfrac : (49 / 100 : ℝ) ≤ (42 / 25 : ℝ) / (341 / 100) := by norm_num
  have hdiv : (42 / 25 : ℝ) / (341 / 100) ≤
      2 ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi / 4) / Real.sqrt (Real.cosh Real.pi) := by
    exact div_le_div₀ (by positivity) hnum hdenpos hden
  exact le_trans hfrac hdiv

private lemma d431_eps_le : 3 / (16 * Real.pi ^ 2) ≤ (19 / 1000 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)]
  rw [div_mul_eq_mul_div] at *
  nlinarith

private lemma d431_Jinf_plus_E_neg_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤
      (1 / 8 : ℝ) := by
  have hX := d431_X_neg_le hlo hhi
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) := by positivity
  have hpi_lt := d431_sqrt_pi_lt
  have hpi_non : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have h1 : Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t))) ≤ (9 / 5 : ℝ) * (1 / 20) :=
    mul_le_mul hpi_lt hX hXnon (by norm_num)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul hpi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

private lemma d431_Jinf_plus_E_pos_le {t : ℝ} (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
          Real.sqrt (Real.cosh (Real.pi * t))) + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤
      (17 / 20 : ℝ) := by
  have hX := d431_X_pos_le hlo hhi
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t)) := by positivity
  have hpi_lt := d431_sqrt_pi_lt
  have h1 : Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t)) /
      Real.sqrt (Real.cosh (Real.pi * t))) ≤ (9 / 5 : ℝ) * (9 / 20) :=
    mul_le_mul hpi_lt hX hXnon (by norm_num)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul hpi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

private lemma d431_Jinf_neg_gap :
    (4 / 25 : ℝ) ≤ Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
          Real.sqrt (Real.cosh (Real.pi * (-1)))) - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  have hX := d431_X_neg_ref_ge
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
      Real.sqrt (Real.cosh (Real.pi * (-1))) := by positivity
  have hpi_gt := d431_sqrt_pi_gt
  have h1 : (177 / 100 : ℝ) * (11 / 100) ≤
      Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) :=
    mul_le_mul hpi_gt hX (by norm_num) (Real.sqrt_nonneg _)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul d431_sqrt_pi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

private lemma d431_Jinf_pos_gap :
    (39 / 100 : ℝ) ≤ Real.sqrt Real.pi *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
          Real.sqrt (Real.cosh (Real.pi * (-1)))) - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
  have hX := d431_X_pos_ref_ge
  have hXnon : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
      Real.sqrt (Real.cosh (Real.pi * (-1))) := by positivity
  have hpi_gt := d431_sqrt_pi_gt
  have h1 : (177 / 100 : ℝ) * (49 / 100) ≤
      Real.sqrt Real.pi * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) :=
    mul_le_mul hpi_gt hX (by norm_num) (Real.sqrt_nonneg _)
  have hEeq : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) =
      Real.sqrt Real.pi * (3 / (16 * Real.pi ^ 2)) := by ring
  have hE : 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ (9 / 5 : ℝ) * (19 / 1000) := by
    rw [hEeq]
    exact mul_le_mul d431_sqrt_pi_lt d431_eps_le (by positivity) (by norm_num)
  linarith

private lemma d431_exp_diff_le {x y : ℝ} (h : |x - y| ≤ 1 / 48) :
    |Real.exp x - Real.exp y| ≤ 2 * Real.exp y * |x - y| := by
  have hle1 : |x - y| ≤ 1 := by linarith [abs_nonneg (x - y)]
  have hsq := Real.abs_exp_sub_one_sub_id_le (x := x - y) hle1
  have habs_small : |Real.exp (x - y) - 1| ≤ (49 / 48 : ℝ) * |x - y| := by
    have h1 : |Real.exp (x - y) - 1| ≤ |x - y| + |x - y| ^ 2 := by
      have hsq_abs : |Real.exp (x - y) - 1 - (x - y)| ≤ |x - y| ^ 2 := by
        simpa [sq_abs] using hsq
      have htri : |Real.exp (x - y) - 1| ≤ |Real.exp (x - y) - 1 - (x - y)| + |x - y| := by
        have heq : (Real.exp (x - y) - 1 - (x - y)) + (x - y) = Real.exp (x - y) - 1 := by ring
        have h := abs_add_le (Real.exp (x - y) - 1 - (x - y)) (x - y)
        rwa [heq] at h
      linarith [htri, hsq_abs]
    have h2 : |x - y| + |x - y| ^ 2 ≤ (49 / 48 : ℝ) * |x - y| := by
      have : |x - y| ^ 2 ≤ (1 / 48 : ℝ) * |x - y| := by
        have := mul_le_mul_of_nonneg_left h (abs_nonneg (x - y))
        nlinarith [abs_nonneg (x - y)]
      nlinarith [abs_nonneg (x - y)]
    linarith
  have hrewrite : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hrewrite, abs_mul, abs_of_pos (Real.exp_pos y)]
  calc Real.exp y * |Real.exp (x - y) - 1|
      ≤ Real.exp y * ((49 / 48 : ℝ) * |x - y|) := mul_le_mul_of_nonneg_left habs_small (Real.exp_pos y).le
    _ ≤ 2 * Real.exp y * |x - y| := by
        have hpos := Real.exp_pos y
        nlinarith [abs_nonneg (x - y)]

private theorem d431_large_delta_step {δ : ℝ} (hδ : 1 ≤ |δ|) {t1 t2 : ℝ}
    (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
        ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
        ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖| ≤
      24 * |t1 - t2| *
        ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ)))
          ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)‖ := by
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let s : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
  let J : ℝ → ℂ := fun t => ∫ v : ℝ in Ioi (0 : ℝ),
    (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ((σ * (v / W) ^ 2 : ℝ) : ℂ))
  let Jinf : ℝ → ℂ := fun t => ∫ v : ℝ in Ioi (0 : ℝ),
    (v : ℂ) ^ (s t - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hW : 2 * Real.pi ≤ W := by
    dsimp [W]; nlinarith [Real.pi_pos]
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hrep : ∀ t : ℝ,
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t)‖ =
        W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t)‖ * ‖J t‖ := by
    intro t
    have h := wrap_mellin_norm_eq hδ t
    dsimp [σ, W, s, J, r] at h ⊢
    simpa [r] using h
  have hJdiff : ‖J t1 - J t2‖ ≤ (43 / 10 : ℝ) * |t1 - t2| := by
    have h := d431_J_int_diff_le σ W t1 t2
    dsimp only [J, s] at h ⊢
    exact h
  have hErr1 : ‖J t1 - Jinf t1‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s t1) (by simp [s])
    simpa [J, Jinf, s, r] using h
  have hErr0 : ‖J (-1) - Jinf (-1)‖ ≤ 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have h := wrap_norm_J_sub_J_inf_le hσ hW (s := s (-1)) (by simp [s])
    simpa [J, Jinf, s, r] using h
  have hJinf1 : ‖Jinf t1‖ = Real.sqrt Real.pi *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * t1)) /
        Real.sqrt (Real.cosh (Real.pi * t1))) := by
    have h := wrap_norm_J_inf_eq hσ t1
    simpa [Jinf, s] using h
  have hJinf0 : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
      ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(σ * (Real.pi / 4) * (-1))) /
        Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
    have h := wrap_norm_J_inf_eq hσ (-1)
    simpa [Jinf, s] using h
  have hR (t : ℝ) : ‖r ^ (s t)‖ = 2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t)) := by
    have h := wrap_rayWeight_norm t hσ
    simpa [r, s] using h
  have hP (t : ℝ) : ‖r ^ (s t)‖ =
      ‖r ^ (s (-1))‖ * Real.exp (-(σ * (Real.pi / 4) * (t + 1))) := by
    rw [hR, hR]
    have hsum : Real.exp (-(σ * (Real.pi / 4) * (-1))) *
        Real.exp (-(σ * (Real.pi / 4) * (t + 1))) =
        Real.exp (-(σ * (Real.pi / 4) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    conv_rhs => rw [mul_assoc, hsum]
  have hdt_le : |t1 - t2| ≤ 1 / 48 := by
    rw [abs_le]; constructor <;> linarith
  have hQle : ‖J t1‖ ≤ ‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := by
    have := norm_sub_norm_le (J t1) (Jinf t1)
    linarith
  have hQge : ‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) ≤ ‖J (-1)‖ := by
    have := norm_sub_norm_le (Jinf (-1)) (J (-1))
    rw [norm_sub_rev] at this
    linarith
  have hRdiff : |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| ≤ 2 * |t1 - t2| * ‖r ^ (s t2)‖ := by
    rw [hR, hR]
    have hx : |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))| ≤ 1 / 48 := by
      have : (-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2)) =
          -(σ * (Real.pi / 4)) * (t1 - t2) := by ring
      rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      have hpi4 : Real.pi / 4 ≤ 1 := by nlinarith [Real.pi_lt_four]
      have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hσabs, one_mul]
      nlinarith [abs_nonneg (t1 - t2), hdt_le, hpi4]
    have hE := d431_exp_diff_le (x := -(σ * (Real.pi / 4) * t1))
      (y := -(σ * (Real.pi / 4) * t2)) hx
    have h2 : |2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t1)) -
        2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t2))| =
        2 ^ (1 / 4 : ℝ) * |Real.exp (-(σ * (Real.pi / 4) * t1)) -
          Real.exp (-(σ * (Real.pi / 4) * t2))| := by
      rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    rw [h2]
    have hdist : |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))| ≤
        |t1 - t2| := by
      have : (-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2)) =
          -(σ * (Real.pi / 4)) * (t1 - t2) := by ring
      rw [this, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
      have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
      rw [hσabs, one_mul]
      nlinarith [abs_nonneg (t1 - t2), Real.pi_lt_four]
    have h2q_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    calc 2 ^ (1 / 4 : ℝ) * |Real.exp (-(σ * (Real.pi / 4) * t1)) -
          Real.exp (-(σ * (Real.pi / 4) * t2))|
        ≤ 2 ^ (1 / 4 : ℝ) * (2 * Real.exp (-(σ * (Real.pi / 4) * t2)) *
            |(-(σ * (Real.pi / 4) * t1)) - (-(σ * (Real.pi / 4) * t2))|) :=
          mul_le_mul_of_nonneg_left hE h2q_pos.le
      _ ≤ 2 ^ (1 / 4 : ℝ) * (2 * Real.exp (-(σ * (Real.pi / 4) * t2)) * |t1 - t2|) := by
          gcongr
      _ = 2 * |t1 - t2| * (2 ^ (1 / 4 : ℝ) * Real.exp (-(σ * (Real.pi / 4) * t2))) := by ring
  have hQdiff : |‖J t1‖ - ‖J t2‖| ≤ (43 / 10 : ℝ) * |t1 - t2| :=
    (abs_norm_sub_norm_le _ _).trans hJdiff
  have hmain : |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t1)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t2)‖| ≤
      W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
        (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
          (43 / 10 : ℝ))) := by
    rw [hrep t1, hrep t2]
    have hsplit : |W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t1)‖ * ‖J t1‖ -
        W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t2)‖ * ‖J t2‖| ≤
        W ^ (-(1 / 2 : ℝ)) *
          (|‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
            ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖|) := by
      have hfac : W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t1)‖ * ‖J t1‖ -
          W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s t2)‖ * ‖J t2‖ =
          W ^ (-(1 / 2 : ℝ)) * ((‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖ +
            ‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (Real.rpow_nonneg hWpos.le _)]
      have htri : |(‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖ +
            ‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖)| ≤
          |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
            ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖| := by
        have h1 := abs_add_le ((‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) * ‖J t1‖)
          (‖r ^ (s t2)‖ * (‖J t1‖ - ‖J t2‖))
        have h2 := abs_mul (‖r ^ (s t1)‖ - ‖r ^ (s t2)‖) ‖J t1‖
        have h3 := abs_mul ‖r ^ (s t2)‖ (‖J t1‖ - ‖J t2‖)
        rw [abs_of_nonneg (norm_nonneg _)] at h2 h3
        rw [h2, h3] at h1
        exact h1
      exact mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hWpos.le _)
    refine hsplit.trans ?_
    have hWfac : 0 ≤ W ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hWpos.le _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left ?_ hWfac
    calc |‖r ^ (s t1)‖ - ‖r ^ (s t2)‖| * ‖J t1‖ +
          ‖r ^ (s t2)‖ * |‖J t1‖ - ‖J t2‖|
        ≤ (2 * |t1 - t2| * ‖r ^ (s t2)‖) * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
          ‖r ^ (s t2)‖ * ((43 / 10 : ℝ) * |t1 - t2|) := by
          apply add_le_add
          · exact mul_le_mul hRdiff hQle (norm_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_left hQdiff (norm_nonneg _)
      _ = |t1 - t2| * (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
            (43 / 10 : ℝ))) := by ring
  have hbound : ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
        (43 / 10 : ℝ)) ≤ 24 * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
    rcases hσ with hσ1 | hσm1
    · have hσ1eq : σ = 1 := hσ1
      rw [hσ1eq] at hJinf1 hJinf0
      have hJb := d431_Jinf_plus_E_pos_le h1lo h1hi
      have hgap := d431_Jinf_pos_gap
      have hPle : Real.exp (-(1 * (Real.pi / 4) * (t2 + 1))) ≤ 7 / 5 := by
        have harg : -(1 * (Real.pi / 4) * (t2 + 1)) ≤ 19 * Real.pi / 192 := by
          calc -(1 * (Real.pi / 4) * (t2 + 1)) = (Real.pi / 4) * (-(t2 + 1)) := by ring
            _ ≤ (Real.pi / 4) * (19 / 48) := by
                gcongr; linarith
            _ = 19 * Real.pi / 192 := by ring
        calc Real.exp (-(1 * (Real.pi / 4) * (t2 + 1)))
            ≤ Real.exp (19 * Real.pi / 192) := Real.exp_le_exp.mpr harg
          _ ≤ 7 / 5 := d431_exp_19pi_192_le_7_5
      have hR2 : ‖r ^ (s t2)‖ = ‖r ^ (s (-1))‖ * Real.exp (-(1 * (Real.pi / 4) * (t2 + 1))) := by
        simpa [hσ1eq] using hP t2
      have hR2le : ‖r ^ (s t2)‖ ≤ ‖r ^ (s (-1))‖ * (7 / 5) := by
        rw [hR2]; exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t1‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * t1)) /
            Real.sqrt (Real.cosh (Real.pi * t1))) := by
        simpa [hσ1] using hJinf1
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((1 : ℝ) * (Real.pi / 4) * (-1))) /
            Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa [hσ1] using hJinf0
      have hcoef : 2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤
          (120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (7 / 5)) *
              ((120 / 7 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by have := norm_nonneg (Jinf t1); positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
    · have hσm1eq : σ = -1 := hσm1
      rw [hσm1eq] at hJinf1 hJinf0
      have hJb := d431_Jinf_plus_E_neg_le h1lo h1hi
      have hgap := d431_Jinf_neg_gap
      have hPle : Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1))) ≤ 3 / 4 := by
        have harg : -((-1) * (Real.pi / 4) * (t2 + 1)) ≤ -(3 * Real.pi / 32) := by
          calc -((-1) * (Real.pi / 4) * (t2 + 1)) = (Real.pi / 4) * (t2 + 1) := by ring
            _ ≤ (Real.pi / 4) * (-(3 / 8)) := by
                gcongr; linarith
            _ = -(3 * Real.pi / 32) := by ring
        calc Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1)))
            ≤ Real.exp (-(3 * Real.pi / 32)) := Real.exp_le_exp.mpr harg
          _ ≤ 3 / 4 := d431_exp_neg_3pi_32_le_3_4
      have hR2 : ‖r ^ (s t2)‖ = ‖r ^ (s (-1))‖ * Real.exp (-((-1) * (Real.pi / 4) * (t2 + 1))) := by
        simpa [hσm1eq] using hP t2
      have hR2le : ‖r ^ (s t2)‖ ≤ ‖r ^ (s (-1))‖ * (3 / 4) := by
        rw [hR2]; exact mul_le_mul_of_nonneg_left hPle (norm_nonneg _)
      have hJinf_t1_eq : ‖Jinf t1‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * t1)) /
            Real.sqrt (Real.cosh (Real.pi * t1))) := by
        simpa [hσm1] using hJinf1
      have hJinf0_eq : ‖Jinf (-1)‖ = Real.sqrt Real.pi *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-((-1 : ℝ) * (Real.pi / 4) * (-1))) /
            Real.sqrt (Real.cosh (Real.pi * (-1)))) := by
        simpa [hσm1] using hJinf0
      have hcoef : 2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ) ≤
          (32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by
        rw [hJinf_t1_eq, hJinf0_eq]
        nlinarith [hJb, hgap]
      calc ‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) + (43 / 10 : ℝ))
          ≤ (‖r ^ (s (-1))‖ * (3 / 4)) *
              ((32 : ℝ) * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
            exact mul_le_mul hR2le hcoef (by have := norm_nonneg (Jinf t1); positivity) (by positivity)
        _ = 24 * ‖r ^ (s (-1))‖ * (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) := by ring
  have hfinal : |‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t1)‖ -
      ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s t2)‖| ≤
      24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
    calc _ ≤ W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
          (‖r ^ (s t2)‖ * (2 * (‖Jinf t1‖ + 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2)) +
            (43 / 10 : ℝ))) := hmain
      _ ≤ W ^ (-(1 / 2 : ℝ)) * |t1 - t2| *
          (24 * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by
          gcongr
      _ = 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
            (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := by ring
  have hQ0_eq : ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ =
      W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ * ‖J (-1)‖ := hrep (-1)
  have hQ0_ge : ‖J (-1)‖ ≥ ‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2) := hQge
  calc _ ≤ 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ *
        (‖Jinf (-1)‖ - 3 * Real.sqrt Real.pi / (16 * Real.pi ^ 2))) := hfinal
    _ ≤ 24 * |t1 - t2| * (W ^ (-(1 / 2 : ℝ)) * ‖r ^ (s (-1))‖ * ‖J (-1)‖) := by
        gcongr
    _ = 24 * |t1 - t2| * ‖mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) (s (-1))‖ := by
        rw [hQ0_eq]

section SmallDeltaAux
open Real Complex MeasureTheory Filter Set
open Lean Elab Tactic Meta
open scoped BigOperators Topology
open P2MP1.GaussSmallBridge

namespace TestSD

private lemma ndiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private lemma ite_false_eq_true_loc {c : Prop} [Decidable c] {b : Bool}
    (h : (if c then b else false) = true) : c ∧ b = true := by
  by_cases hc : c
  · exact ⟨hc, by simpa [if_pos hc] using h⟩
  · simp [if_neg hc] at h

private lemma norm_le_of_re_im_sq {w : ℂ} {ar ai u : ℝ}
    (har : |w.re| ≤ ar) (hai : |w.im| ≤ ai) (hu : 0 ≤ u)
    (hsq : ar ^ 2 + ai ^ 2 ≤ u ^ 2) : ‖w‖ ≤ u := by
  have hw2 : ‖w‖ ^ 2 ≤ u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : w.re * w.re ≤ ar ^ 2 := by
      have : |w.re| ^ 2 ≤ ar ^ 2 := pow_le_pow_left₀ (abs_nonneg _) har 2
      rwa [sq_abs, sq] at this
    have hi2 : w.im * w.im ≤ ai ^ 2 := by
      have : |w.im| ^ 2 ≤ ai ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hai 2
      rwa [sq_abs, sq] at this
    linarith
  nlinarith [norm_nonneg w]

private lemma norm_ge_of_re_im_sq {w : ℂ} {lr li l : ℝ}
    (hlr : 0 ≤ lr) (hli : 0 ≤ li) (hr : lr ≤ |w.re|) (hi : li ≤ |w.im|)
    (_hl : 0 ≤ l) (hsq : l ^ 2 ≤ lr ^ 2 + li ^ 2) : l ≤ ‖w‖ := by
  have hw2 : l ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hr2 : lr ^ 2 ≤ w.re * w.re := by
      have : lr ^ 2 ≤ |w.re| ^ 2 := pow_le_pow_left₀ hlr hr 2
      rw [sq_abs] at this; nlinarith [this]
    have hi2 : li ^ 2 ≤ w.im * w.im := by
      have : li ^ 2 ≤ |w.im| ^ 2 := pow_le_pow_left₀ hli hi 2
      rw [sq_abs] at this; nlinarith [this]
    linarith
  nlinarith [norm_nonneg w]

private lemma onatMulDiv_zero_num (z u : Nat) (neg : Bool) (den : Nat) :
    onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

private lemma onatAdd_zero_right (z u : Nat) : onatAdd z u z = u := by
  unfold onatAdd
  exact Nat.add_sub_cancel u z

private theorem strip23_q_bounds_p1
    {bt : BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |valZ Z_nat (btreeGet bt 0 96 n) - (S_nat : ℝ) * bEx ω n| ≤ uSeq n ∧
      |valZ Z_nat (btreeGet bt 0 96 n)| ≤ (S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : checkStrip S_nat Z_nat W6_HI_nat ERR0_nat ERRD_nat ERRT_nat ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖polyJ0 ω s₀‖ ≤ (up : ℝ) / (S_nat : ℝ) ∧
    ‖polyJt ω s₀‖ ≤ (udp : ℝ) / (S_nat : ℝ) ∧
    ‖polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (S_nat : ℝ) ∧
    ‖polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (S_nat : ℝ) := by
  intro s₀
  simp only [checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is checkQTree ... false 0 4 = true
  simp only [checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num, onatAdd_zero_right] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |valZ Z_nat v0r - (S_nat : ℝ) * (polyJ0 ω s₀).re| ≤ E_SUM := by simpa [s₀] using s0r
  have s0i' : |valZ Z_nat v0i - (S_nat : ℝ) * (polyJ0 ω s₀).im| ≤ E_SUM := by simpa [s₀] using s0i
  have sdr' : |valZ Z_nat vdr - (S_nat : ℝ) * (polyJdRaw ω s₀).re| ≤ E_SUM := by simpa [s₀] using sdr
  have sdi' : |valZ Z_nat vdi - (S_nat : ℝ) * (polyJdRaw ω s₀).im| ≤ E_SUM := by simpa [s₀] using sdi
  have str' : |valZ Z_nat vtr - (S_nat : ℝ) * (polyJt ω s₀).re| ≤ E_SUM := by simpa [s₀] using str
  have sti' : |valZ Z_nat vti - (S_nat : ℝ) * (polyJt ω s₀).im| ≤ E_SUM := by simpa [s₀] using sti
  have st2r' : |valZ Z_nat vt2r - (S_nat : ℝ) * (polyJt2 ω s₀).re| ≤ E_SUM := by simpa [s₀] using st2r
  have st2i' : |valZ Z_nat vt2i - (S_nat : ℝ) * (polyJt2 ω s₀).im| ≤ E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |valZ Z_nat vr - (S_nat : ℝ) * c.re| ≤ E_SUM)
      (hv_i : |valZ Z_nat vi - (S_nat : ℝ) * c.im| ≤ E_SUM)
      (hok : (onatAbs Z_nat vr + PAD_nat : ℕ) * (onatAbs Z_nat vr + PAD_nat : ℕ) +
        (onatAbs Z_nat vi + PAD_nat : ℕ) * (onatAbs Z_nat vi + PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (S_nat : ℝ) := by
    have hre : |(S_nat : ℝ) * c.re| ≤ (onatAbs Z_nat vr + PAD_nat : ℕ) := by
      rw [Nat.cast_add, onatAbs_eq_abs]
      have := abs_le_abs_add_err ((S_nat : ℝ) * c.re) (valZ Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [E_SUM_le_PAD]
    have him : |(S_nat : ℝ) * c.im| ≤ (onatAbs Z_nat vi + PAD_nat : ℕ) := by
      rw [Nat.cast_add, onatAbs_eq_abs]
      have := abs_le_abs_add_err ((S_nat : ℝ) * c.im) (valZ Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [E_SUM_le_PAD]
    have hnormS : ‖((S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((S_nat : ℝ) : ℂ) * c)
        (ar := ((onatAbs Z_nat vr + PAD_nat : ℕ) : ℝ))
        (ai := ((onatAbs Z_nat vi + PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (onatAbs Z_nat vr + PAD_nat : ℕ) ^ 2 +
            (onatAbs Z_nat vi + PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S_nat_pos.le] at hnormS
    rw [le_div_iff₀ S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [PAD_nat] using hok1)
  · exact bound_of (polyJt ω s₀) vtr vti udp str' sti' (by simpa [PAD_nat] using hok2)
  · exact bound_of (polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [PAD_nat] using hok3)
  · have hre : |valZ Z_nat vdr - (S_nat : ℝ) * (polyJdRaw ω s₀).re| ≤ E_SUM := sdr'
    have him : |valZ Z_nat vdi - (S_nat : ℝ) * (polyJdRaw ω s₀).im| ≤ E_SUM := sdi' 
    exact bound_of (polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [PAD_nat] using hokUd)

end TestSD

namespace TestSD

private theorem poly_integrals_eq_p1 (ω t₀ : ℝ) :
    let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
    let P : ℝ → ℂ := odePoly ω 95
    (IntegrableOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, (w : ℂ) ^ (s₀ - 1) * P w = polyJ0 ω s₀) ∧
    (IntegrableOn (fun w : ℝ => (w : ℂ) ^ s₀ * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, (w : ℂ) ^ s₀ * P w = polyJdRaw ω s₀) ∧
    (IntegrableOn (fun w : ℝ => Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * P w = polyJt ω s₀) ∧
    (IntegrableOn (fun w : ℝ => -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * P w) (Ioc (0 : ℝ) 1) ∧
      ∫ w : ℝ in Ioc (0 : ℝ) 1, -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * P w = polyJt2 ω s₀) := by
  run_tac do
    let env ← getEnv
    let some (n, _) := env.constants.map₁.toList.find? (fun (n, _) =>
      (toString n).endsWith ".P2MP1.GaussSmallBridge.poly_integrals_eq") | throwError "missing poly_integrals_eq"
    let c ← mkConstWithFreshMVarLevels n
    let g ← getMainGoal
    let gs ← g.apply c
    for h in gs do
      try h.assumption
      catch _ =>
        let (gs2, _) ← Lean.Elab.runTactic h (← `(tactic| first | assumption | rfl | norm_num))
        unless gs2.isEmpty do throwError "unresolved poly_integrals_eq"

private lemma exp_I_quad_bound_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)‖ ≤ x ^ 2 / 2 := by
  have hderiv : ∀ (y t : ℝ),
      HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1) * Complex.exp (Complex.I * (t : ℂ)))
        ((((y - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro y t
    have hlinC : HasDerivAt (fun t : ℝ => ((y - t : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h : HasDerivAt (fun t : ℝ => y - t) (-1 : ℝ) t := by
        have := (hasDerivAt_id t).const_sub y
        simpa using this
      simpa using h.ofReal_comp
    have hfac : HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1)) Complex.I t := by
      have h1 : HasDerivAt (fun t : ℝ => ((y - t : ℝ) : ℂ) * Complex.I) ((-1 : ℂ) * Complex.I) t :=
        hlinC.mul_const Complex.I
      have h2 : HasDerivAt (fun t : ℝ => -(((y - t : ℝ) : ℂ) * Complex.I + 1)) (-((-1 : ℂ) * Complex.I)) t :=
        (h1.add_const 1).neg
      convert h2 using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
      have h : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        simpa using hid.const_mul Complex.I
      simpa [mul_comm] using h.cexp
    have hmul := hfac.mul hexp
    convert hmul using 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((↑(y - t)) * Complex.exp (Complex.I * (t : ℂ))) * hI
  have hFTC : ∀ x0 : ℝ, 0 ≤ x0 →
      Complex.exp (Complex.I * (x0 : ℂ)) - 1 - Complex.I * (x0 : ℂ) =
        -∫ t in (0)..x0, ((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by
    intro x0 hx0
    have hcont : Continuous fun t : ℝ =>
        (((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) := by
      fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x0)
      (fun t _ => hderiv x0 t) (hcont.intervalIntegrable 0 x0)
    rw [h]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.I_mul_I, zero_add, mul_one,
      Complex.exp_zero]
    push_cast
    ring
  have hbound0 : ∀ x0 : ℝ, 0 ≤ x0 →
      ‖Complex.exp (Complex.I * (x0 : ℂ)) - 1 - Complex.I * (x0 : ℂ)‖ ≤ x0 ^ 2 / 2 := by
    intro x0 hx0
    rw [hFTC x0 hx0, norm_neg]
    have h : ‖∫ t in (0)..x0, ((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ ≤
        |∫ t in (0)..x0, ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    refine h.trans ?_
    have hnorm : ∀ t ∈ Set.uIcc (0 : ℝ) x0,
        ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ = x0 - t := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm Complex.I ((t : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I]
      rw [Set.uIcc_of_le hx0] at ht
      have : 0 ≤ x0 - t := by linarith [ht.2]
      rw [abs_of_nonneg this, mul_one]
    have hint : ∫ t in (0)..x0, ‖((((x0 - t : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ)))‖ =
        ∫ t in (0)..x0, (x0 - t) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hEq : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) x0 → t ∈ Set.uIcc (0 : ℝ) x0 := by
        filter_upwards with t
        intro ht
        exact Set.Ioc_subset_Icc_self ht
      filter_upwards [hEq] with t ht_mem
      intro ht
      exact hnorm t (ht_mem ht)
    rw [hint, abs_of_nonneg]
    · have hcalc : ∫ t in (0)..x0, (x0 - t) = x0 ^ 2 / 2 := by
        have hintconst : IntervalIntegrable (fun _ : ℝ => x0) volume (0 : ℝ) x0 :=
          continuous_const.intervalIntegrable _ _
        have hintid : IntervalIntegrable (fun t : ℝ => t) volume (0 : ℝ) x0 :=
          continuous_id.intervalIntegrable _ _
        have := intervalIntegral.integral_sub hintconst hintid
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
        rw [this]
        have hid : ∫ t in (0 : ℝ)..x0, t = x0 ^ 2 / 2 := by
          have hd : ∀ t : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
            intro t
            have hpow := (hasDerivAt_pow 2 t).div_const 2
            simpa [pow_one] using hpow
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x0)
            (fun t _ => hd t) (continuous_id.intervalIntegrable 0 x0)
          simpa [pow_two] using h
        rw [hid]; ring
      rw [hcalc]
    · exact intervalIntegral.integral_nonneg hx0 (fun t ht => by linarith [ht.2])
  by_cases hx : 0 ≤ x
  · exact hbound0 x hx
  · have hx' : 0 ≤ -x := by linarith
    have h := hbound0 (-x) hx'
    have h1 : star (Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (x : ℂ)) := by
      have he := Complex.exp_conj (x := Complex.I * ((-x : ℝ) : ℂ))
      have harg : starRingEnd ℂ (Complex.I * ((-x : ℝ) : ℂ)) = Complex.I * (x : ℂ) := by
        simp [Complex.star_def]
      rw [harg] at he
      exact he.symm
    have hconj : Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) =
        star (Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) - 1 - Complex.I * ((-x : ℝ) : ℂ)) := by
      have harg2 : star (Complex.I * ((-x : ℝ) : ℂ)) = Complex.I * (x : ℂ) := by
        simp
      rw [star_sub, star_sub, star_one, h1, harg2]
    rw [hconj, norm_star]
    simpa [neg_sq] using h


private lemma cexp_I_cubic_diff_le (a b : ℝ) :
    ‖(Complex.exp (Complex.I * (a : ℂ)) - 1 - Complex.I * (a : ℂ) + (a : ℂ) ^ 2 / 2) -
      (Complex.exp (Complex.I * (b : ℂ)) - 1 - Complex.I * (b : ℂ) + (b : ℂ) ^ 2 / 2)‖
    ≤ |a - b| * (max |a| |b|) ^ 2 / 2 := by
  let F : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2
  have hFderiv : ∀ x : ℝ,
      HasDerivAt F (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
      have h : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
        simpa using hlin.const_mul Complex.I
      simpa [mul_comm] using h.cexp
    have hlinI : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
      simpa using hlin.const_mul Complex.I
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2 / 2) (x : ℂ) x := by
      have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        have h := (hasDerivAt_pow 2 (x : ℂ)).comp x hlin
        simp only [Function.comp_def] at h ⊢
        convert h using 1
        norm_num
      have h2 := hp.div_const 2
      convert h2 using 1
      ring
    have hcomb := ((hexp.sub_const 1).sub hlinI).add hsq
    convert hcomb using 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(x : ℂ)) * hI
  have hM_nonneg : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hdiff : ∀ x ∈ Set.Icc (min a b) (max a b), DifferentiableAt ℝ F x :=
    fun x _ => (hFderiv x).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (min a b) (max a b),
      ‖deriv F x‖ ≤ (max |a| |b|) ^ 2 / 2 := by
    intro x hx
    rw [(hFderiv x).deriv]
    have hxabs : |x| ≤ max |a| |b| := by
      rw [abs_le]
      constructor
      · have h1 : min a b ≤ x := hx.1
        have h2 : -max |a| |b| ≤ min a b := by
          have hma : -max |a| |b| ≤ a := by
            have ha : -|a| ≤ a := neg_abs_le a
            have hm : |a| ≤ max |a| |b| := le_max_left _ _
            linarith
          have hmb : -max |a| |b| ≤ b := by
            have hb : -|b| ≤ b := neg_abs_le b
            have hm : |b| ≤ max |a| |b| := le_max_right _ _
            linarith
          exact le_min hma hmb
        linarith
      · have h1 : x ≤ max a b := hx.2
        have h2 : max a b ≤ max |a| |b| := max_le_max (le_abs_self a) (le_abs_self b)
        linarith
    have hq : ‖Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))‖
        ≤ (max |a| |b|) ^ 2 / 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have := exp_I_quad_bound_le x
      have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) hxabs 2
      linarith
    exact hq
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Set.Icc (min a b) (max a b)) (f := F) hdiff hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr (min_le_max)) (Set.right_mem_Icc.mpr (min_le_max))
  have hmvt' : ‖F (max a b) - F (min a b)‖ ≤
      (max |a| |b|) ^ 2 / 2 * |a - b| := by
    have hspan : |max a b - min a b| = |a - b| := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h]
        rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonpos (by linarith : a - b ≤ 0)]
        ring
      · rw [max_eq_left h, min_eq_right h]
    simpa [Real.norm_eq_abs, hspan] using hmvt
  have hFnorm : ‖F a - F b‖ = ‖F (max a b) - F (min a b)‖ := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, norm_sub_rev]
    · rw [max_eq_left h, min_eq_right h]
  rw [hFnorm]
  calc ‖F (max a b) - F (min a b)‖ ≤ (max |a| |b|) ^ 2 / 2 * |a - b| := hmvt'
    _ = |a - b| * (max |a| |b|) ^ 2 / 2 := by ring


private lemma tail_majorant_integrable_and_le :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|)
        (Ioi (3 : ℝ)) ∧
      ∫ u : ℝ in Ioi (3 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤ 1 / 4 := by
  have hprim : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2))
      (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
      have := (hasDerivAt_pow 2 u).neg.div_const 2
      exact this.congr_deriv (by ring)
    exact (h1.exp.neg).congr_deriv (by ring)
  have htend_top : Tendsto (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun x => by
        dsimp [Function.comp]; ring_nf
    simpa using h2.neg
  have hcont3 : ContinuousWithinAt (fun x : ℝ => -Real.exp (-x ^ 2 / 2)) (Ici 3) 3 :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have h_u_int : IntegrableOn (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) (Ioi 3) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-9 / 2)) 3
      (fun b => Continuous.integrableOn_Ioc (by fun_prop)) tendsto_id ?_
    filter_upwards [Ici_mem_atTop (3 : ℝ)] with b hb
    dsimp only [id]
    have heq : ∫ x in (3)..b, ‖x * Real.exp (-x ^ 2 / 2)‖ =
        ∫ x in (3)..b, x * Real.exp (-x ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      exact Real.norm_of_nonneg (mul_nonneg (by linarith [hx.1]) (Real.exp_nonneg _))
    rw [heq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprim x)
      (Continuous.intervalIntegrable (by fun_prop) 3 b)
    rw [hftc]
    have h3 : -(Real.exp (-(3 : ℝ) ^ 2 / 2)) = -Real.exp (-9 / 2) := by norm_num
    linarith [Real.exp_pos (-b ^ 2 / 2), h3]
  have h_u_val : ∫ u : ℝ in Ioi 3, u * Real.exp (-u ^ 2 / 2) = Real.exp (-9 / 2) := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont3 (fun u _ => hprim u) h_u_int htend_top
    norm_num at hftc ⊢
    linarith
  have hmajor_meas : AEStronglyMeasurable
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|)
      (volume.restrict (Ioi (3 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))) ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (by have : (3:ℝ) < u := hu; linarith))
    · refine ContinuousOn.abs (Real.continuousOn_log.mono ?_)
      intro u hu
      have h3 : (3:ℝ) < u := hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      ‖u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|‖ ≤ u * Real.exp (-u ^ 2 / 2) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu3 : (3 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := by
      have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hlog : |Real.log u| = Real.log u := abs_of_pos (Real.log_pos (by linarith))
    rw [hlog]
    have hlog_le : Real.log u ≤ u := by
      have h1 := Real.log_le_sub_one_of_pos hu0
      linarith
    have hrp : u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hu0.le]
    have hfac : u ^ (-(1 / 2 : ℝ)) * Real.log u ≤ u := by
      rw [hrp]
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
      have hsq : Real.sqrt u ≤ u := by
        rw [Real.sqrt_le_iff]
        constructor <;> nlinarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt u := by
        nlinarith [Real.sq_sqrt hu0.le, Real.sqrt_nonneg u, hu3]
      have hmul : Real.log u ≤ u * Real.sqrt u := by
        have hu_le : u ≤ u * Real.sqrt u := by nlinarith
        linarith
      rw [inv_mul_eq_div, div_le_iff₀ hsu]
      linarith
    have hexpnn : 0 ≤ Real.exp (-u ^ 2 / 2) := Real.exp_nonneg _
    calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * Real.log u
        = (u ^ (-(1 / 2 : ℝ)) * Real.log u) * Real.exp (-u ^ 2 / 2) := by ring
      _ ≤ u * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hfac hexpnn
  have h_int : IntegrableOn
      (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) (Ioi 3) :=
    h_u_int.mono' hmajor_meas hpt
  refine ⟨h_int, ?_⟩
  have hpt_le : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤ u * Real.exp (-u ^ 2 / 2) := by
    filter_upwards [hpt, ae_restrict_mem measurableSet_Ioi] with u hu hmem
    have hu3 : (3:ℝ) < u := hmem
    have hu0 : 0 < u := by linarith
    have hnn : 0 ≤ u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := by
      have : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu0.le _
      positivity
    rwa [Real.norm_of_nonneg hnn] at hu
  have hle : ∫ u : ℝ in Ioi (3 : ℝ), u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| ≤
      ∫ u : ℝ in Ioi (3 : ℝ), u * Real.exp (-u ^ 2 / 2) :=
    integral_mono_ae h_int h_u_int hpt_le
  rw [h_u_val] at hle
  have hexp_le : Real.exp (-9 / 2) ≤ (1 / 4 : ℝ) := by
    have h9 : (4 : ℝ) ≤ Real.exp (9 / 2) := by
      have := Real.add_one_le_exp (9 / 2 : ℝ)
      norm_num at this ⊢
      linarith
    have hrew : Real.exp (-9 / 2) = (Real.exp (9 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hrew]
    calc (Real.exp (9 / 2))⁻¹ ≤ (4 : ℝ)⁻¹ := by
          exact inv_anti₀ (by norm_num) h9
      _ = 1 / 4 := by norm_num
  linarith


private lemma tail_diff_le (δ t1 t2 : ℝ) :
    ‖(∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))) -
      (∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))))‖ ≤
      (1 / 4) * |t1 - t2| := by
  let F : ℝ → ℝ → ℂ := fun t u =>
    (u : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      ((Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
  have h1 : IntegrableOn (F t1) (Ioi 3) := by
    simpa [F] using (tail3_int_and_bound δ t1).1
  have h2 : IntegrableOn (F t2) (Ioi 3) := by
    simpa [F] using (tail3_int_and_bound δ t2).1
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi (3 : ℝ)),
      ‖F t1 u - F t2 u‖ ≤
        |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu3 : (3 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    let s1 : ℂ := (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I
    let s2 : ℂ := (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I
    let θ : ℝ := (t1 - t2) * Real.log u
    have hsplit : (u : ℂ) ^ (s1 - 1) =
        (u : ℂ) ^ (s2 - 1) * Complex.exp (Complex.I * (θ : ℂ)) := by
      have hsum : s1 - 1 = (s2 - 1) + ((((t1 - t2 : ℝ) : ℂ)) * Complex.I) := by
        dsimp [s1, s2]; push_cast; ring
      rw [hsum, Complex.cpow_add _ _ hne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hu0.le]
      congr 1
      dsimp [θ]; push_cast; ring
    have hdiff_eq : F t1 u - F t2 u =
        ((u : ℂ) ^ (s2 - 1) * (Complex.exp (Complex.I * (θ : ℂ)) - 1)) *
          ((Real.exp (-u ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) := by
      dsimp [F]
      rw [← sub_mul]
      congr 2
      rw [hsplit]
      ring
    rw [hdiff_eq, norm_mul, norm_mul]
    have hcpow_norm : ‖(u : ℂ) ^ (s2 - 1)‖ = u ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (s2 - 1).re = -(1 / 2 : ℝ) := by dsimp [s2]; simp; ring
      rw [hre]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    have hE_norm : ‖(Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ =
        Real.exp (-u ^ 2 / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hce : ‖Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ = 1 := by
        have harg : 2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ) =
            ((2 * Real.pi * (δ * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hce, mul_one]
    rw [hcpow_norm, hE_norm]
    have hθabs : |θ| = |t1 - t2| * |Real.log u| := by
      dsimp [θ]; rw [abs_mul]
    have hbound : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |t1 - t2| * |Real.log u| := by
      rw [← hθabs]; exact hexp_norm
    calc u ^ (-(1 / 2 : ℝ)) * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * Real.exp (-u ^ 2 / 2)
        ≤ u ^ (-(1 / 2 : ℝ)) * (|t1 - t2| * |Real.log u|) * Real.exp (-u ^ 2 / 2) := by
          gcongr
      _ = |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := by
          ring
  obtain ⟨hmaj_int, hmaj_le⟩ := tail_majorant_integrable_and_le
  have hdiff_int : IntegrableOn (fun u : ℝ => F t1 u - F t2 u) (Ioi 3) := h1.sub h2
  have hint_le : ‖∫ u : ℝ in Ioi (3 : ℝ), (F t1 u - F t2 u)‖ ≤
      ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ := norm_integral_le_integral_norm _
  have hmono : ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ ≤
      ∫ u : ℝ in Ioi (3 : ℝ),
        |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) :=
    integral_mono_ae hdiff_int.norm (hmaj_int.const_mul _) hpt
  have hval : ∫ u : ℝ in Ioi (3 : ℝ),
      |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) =
      |t1 - t2| * ∫ u : ℝ in Ioi (3 : ℝ),
        u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| :=
    integral_const_mul _ _
  have hsub := integral_sub h1 h2
  rw [← hsub]
  calc ‖∫ u : ℝ in Ioi (3 : ℝ), (F t1 u - F t2 u)‖
      ≤ ∫ u : ℝ in Ioi (3 : ℝ), ‖F t1 u - F t2 u‖ := hint_le
    _ ≤ ∫ u : ℝ in Ioi (3 : ℝ),
          |t1 - t2| * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u|) := hmono
    _ = |t1 - t2| * ∫ u : ℝ in Ioi (3 : ℝ),
          u ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / 2) * |Real.log u| := hval
    _ ≤ |t1 - t2| * (1 / 4) := mul_le_mul_of_nonneg_left hmaj_le (abs_nonneg _)
    _ = (1 / 4) * |t1 - t2| := by ring


private lemma mellinVal_eq_G3_add_tail (δ t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    mellinVal δ s = (3 : ℂ) ^ s * G3 δ t +
      ∫ u : ℝ in Ioi (3 : ℝ),
        (u : ℂ) ^ (s - 1) * ((Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) := by
  intro s
  let f : ℝ → ℂ := fun u =>
    (u : ℂ) ^ (s - 1) * ((Real.exp (-u ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))
  obtain ⟨hf_int3, htail_le⟩ := tail3_int_and_bound δ t
  have hf_int03 : IntegrableOn f (Ioc (0 : ℝ) 3) := by
    have hgam_ioi : IntegrableOn (fun u : ℝ => Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ))) (Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (1 / 2))
    have hgam : IntegrableOn (fun u : ℝ => Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ))) (Ioc (0 : ℝ) 3) :=
      hgam_ioi.mono_set Ioc_subset_Ioi_self
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc (0 : ℝ) 3)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul (fun u hu => (continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    refine hgam.mono' hf_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hcexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ) =
          ((2 * Real.pi * (δ * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hs1 : (s - 1).re = 1 / 2 - 1 := by simp [s]
    rw [hcexp, mul_one, hs1]
    have hexp_le : Real.exp (-u ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (u - 1) ^ 2 := sq_nonneg (u - 1)
      linarith
    calc
      u ^ (1 / 2 - 1 : ℝ) * Real.exp (-u ^ 2 / 2)
        ≤ u ^ (1 / 2 - 1 : ℝ) * (Real.exp (1 / 2) * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hu.1.le _)
      _ = Real.exp (1 / 2) * (Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ)) := by ring
  have hmellin_eq : mellinVal δ s = (∫ u : ℝ in Ioc (0 : ℝ) 3, f u) + (∫ u : ℝ in Ioi (3 : ℝ), f u) := by
    dsimp [mellinVal]
    unfold mellin
    have h_f : (fun u : ℝ => (u : ℂ) ^ (s - 1) •
        ((Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ)))) = f := by
      ext u; simp [f, smul_eq_mul]
    change ∫ u : ℝ in Ioi (0 : ℝ), _ = _
    rw [h_f, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3)]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int03 hf_int3
  have h03_eq : (∫ u : ℝ in Ioc (0 : ℝ) 3, f u) = (3 : ℂ) ^ s * G3 δ t := by
    have hiv := intervalIntegral.integral_comp_mul_left (f := f) (c := (3 : ℝ)) (by norm_num : (3 : ℝ) ≠ 0) (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hiv
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    have h3_smul : ∫ u in (0)..3, f u = (3 : ℂ) * ∫ w in (0)..1, f (3 * w) := by
      have := congrArg ((3 : ℝ) • ·) hiv
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul] at this
      rw [← this, Complex.real_smul, Complex.ofReal_ofNat]
    rw [h3_smul, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    dsimp [G3]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    have hw0 : 0 < w := hw.1
    dsimp [f]
    have hcpow : ((3 * w : ℝ) : ℂ) ^ (s - 1) = (3 : ℂ) ^ (s - 1) * (w : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) hw0.le, Complex.ofReal_ofNat]
    have h3s : (3 : ℂ) * (3 : ℂ) ^ (s - 1) = (3 : ℂ) ^ s := by
      calc
        (3 : ℂ) * (3 : ℂ) ^ (s - 1) = (3 : ℂ) ^ (1 : ℂ) * (3 : ℂ) ^ (s - 1) := by rw [Complex.cpow_one]
        _ = (3 : ℂ) ^ s := by rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; ring
    have hexp : ((Real.exp (-(3 * w) ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * (3 * w) : ℝ) : ℂ))) =
        Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ : ℂ) * (w : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hcpow, hexp]
    calc
      (3 : ℂ) * ((3 : ℂ) ^ (s - 1) * ↑w ^ (s - 1) *
          cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w))
        = ((3 : ℂ) * (3 : ℂ) ^ (s - 1)) *
            (↑w ^ (s - 1) * cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w)) := by ring
      _ = (3 : ℂ) ^ s *
            (↑w ^ (s - 1) * cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ * ↑w)) := by rw [h3s]
  rw [hmellin_eq, h03_eq]


private lemma phi_diff_bound (ht1 ht2 hδ w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (h1 : |ht1| ≤ 1 / 16) (h2 : |ht2| ≤ 1 / 16) :
    ‖( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
          ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
      ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
          ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)))‖
      ≤ |ht1 - ht2| * (|Real.log w| ^ 3 / 512 +
          |Real.log w| * |6 * Real.pi * hδ * w|) := by
  let L := Real.log w
  let A1 := ht1 * L
  let A2 := ht2 * L
  let B := 6 * Real.pi * hδ * w
  let F : ℝ → ℂ := fun A =>
    Complex.exp (Complex.I * (A : ℂ)) - 1 - Complex.I * (A : ℂ) + (A : ℂ) ^ 2 / 2
  let G : ℝ → ℂ := fun A => Complex.exp (Complex.I * (A : ℂ)) - 1
  let φ : ℝ → ℂ := fun A => F A + G A * (Complex.exp (Complex.I * (B : ℂ)) - 1) +
    (Complex.exp (Complex.I * (B : ℂ)) - 1 - Complex.I * (B : ℂ))
  have hφ : ( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
          ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
      ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
          Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
          ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
        (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
        (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
          Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) = φ A1 - φ A2 := by
    simp only [φ, F, G, A1, A2, B, L]
  rw [hφ]
  have hFdiff : ‖F A1 - F A2‖ ≤ |ht1 - ht2| * |L| ^ 3 / 512 := by
    have hc := cexp_I_cubic_diff_le A1 A2
    have hmax : max |A1| |A2| ≤ |L| / 16 := by
      have ha1 : |A1| ≤ |L| / 16 := by
        dsimp [A1]
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg L)
        linarith [show (1 / 16) * |L| = |L| / 16 by ring]
      have ha2 : |A2| ≤ |L| / 16 := by
        dsimp [A2]
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_right h2 (abs_nonneg L)
        linarith [show (1 / 16) * |L| = |L| / 16 by ring]
      exact max_le ha1 ha2
    have hA_diff : |A1 - A2| = |ht1 - ht2| * |L| := by
      dsimp [A1, A2]; rw [← sub_mul, abs_mul]
    have hmax_nonneg : 0 ≤ max |A1| |A2| := le_trans (abs_nonneg A1) (le_max_left _ _)
    have hsq : (max |A1| |A2|) ^ 2 ≤ (|L| / 16) ^ 2 :=
      pow_le_pow_left₀ hmax_nonneg hmax 2
    calc ‖F A1 - F A2‖ ≤ |A1 - A2| * (max |A1| |A2|) ^ 2 / 2 := hc
      _ ≤ (|ht1 - ht2| * |L|) * (|L| / 16) ^ 2 / 2 := by
          rw [hA_diff]
          gcongr
      _ = |ht1 - ht2| * |L| ^ 3 / 512 := by ring
  have hGdiff : ‖(G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖ ≤
      |ht1 - ht2| * |L| * |B| := by
    rw [norm_mul]
    have hG : ‖G A1 - G A2‖ ≤ |A1 - A2| := by
      have hfac : G A1 - G A2 = Complex.exp (Complex.I * (A2 : ℂ)) *
          (Complex.exp (Complex.I * ((A1 - A2 : ℝ) : ℂ)) - 1) := by
        dsimp [G]
        have hsum : Complex.I * (A1 : ℂ) = Complex.I * (A2 : ℂ) +
            Complex.I * ((A1 - A2 : ℝ) : ℂ) := by push_cast; ring
        rw [hsum, Complex.exp_add]
        ring
      rw [hfac, norm_mul]
      have hunit : ‖Complex.exp (Complex.I * (A2 : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [hunit, one_mul]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := A1 - A2)
      simpa [Real.norm_eq_abs] using this
    have hB : ‖Complex.exp (Complex.I * (B : ℂ)) - 1‖ ≤ |B| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := B)
      simpa [Real.norm_eq_abs] using this
    have hA_diff : |A1 - A2| = |ht1 - ht2| * |L| := by
      dsimp [A1, A2]; rw [← sub_mul, abs_mul]
    calc ‖G A1 - G A2‖ * ‖Complex.exp (Complex.I * (B : ℂ)) - 1‖
        ≤ |A1 - A2| * |B| := mul_le_mul hG hB (norm_nonneg _) (abs_nonneg _)
      _ = |ht1 - ht2| * |L| * |B| := by rw [hA_diff]
  have hphi_split : φ A1 - φ A2 = (F A1 - F A2) + (G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1) := by
    dsimp [φ]; ring
  rw [hphi_split]
  calc ‖(F A1 - F A2) + (G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖
      ≤ ‖F A1 - F A2‖ + ‖(G A1 - G A2) * (Complex.exp (Complex.I * (B : ℂ)) - 1)‖ := norm_add_le _ _
    _ ≤ |ht1 - ht2| * |L| ^ 3 / 512 + |ht1 - ht2| * |L| * |B| := add_le_add hFdiff hGdiff
    _ = |ht1 - ht2| * (|L| ^ 3 / 512 + |L| * |B|) := by ring


private lemma exp_neg_92_le_one_local (w : ℝ) : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg w]

private lemma gTrue_odePoly_diff {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (w : ℝ) (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)) -
      odePoly (6 * pi0R * δ₀) 95 w‖ ≤ 121 / 10000000 := by
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  let ω : ℝ := 6 * pi0R * δ₀
  have hω : |ω| ≤ 19 := by
    dsimp [ω]
    have h6_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
    rw [abs_mul, abs_of_pos h6_pos]
    have := mul_le_mul_of_nonneg_left hδ₀ h6_pos.le
    linarith
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  let g0 : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (w : ℂ))
  let P : ℝ → ℂ := odePoly ω 95
  have h1 : ‖gTrue w - g0 w‖ ≤ 6 / 10 ^ 11 := by
    dsimp [gTrue, g0]
    have hfac : cexp (-(9 / 2) * ↑w ^ 2 + 6 * ↑Real.pi * Complex.I * ↑δ₀ * ↑w) -
        cexp (-(9 / 2) * ↑w ^ 2 + Complex.I * ↑ω * ↑w) =
        cexp (-(9 / 2) * ↑w ^ 2 + Complex.I * ↑ω * ↑w) *
          (cexp (Complex.I * ↑(6 * (Real.pi - pi0R) * δ₀ * w)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; dsimp [ω]; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp]
    have hre : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (w : ℂ)).re = -(9 / 2) * w ^ 2 := by
      simp [sq]
    rw [hre]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hsub := norm_cexp_I_sub_T0 (6 * (Real.pi - pi0R) * δ₀ * w)
    have habs : |6 * (Real.pi - pi0R) * δ₀ * w| ≤ 6 / 10 ^ 11 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hw.1]
      have hdw : |δ₀| * w ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)) (by linarith only [hδ₀])
      have hp_dw := mul_le_mul hpi_diff hdw (mul_nonneg (abs_nonneg _) hw.1.le) (by norm_num)
      linarith only [hp_dw]
    exact le_trans (mul_le_mul hexp1 (le_trans hsub habs) (norm_nonneg _) zero_le_one) (one_mul _).le
  have h2 := norm_g0_sub_odePoly_95_le hω hw.1.le hw.2
  calc
    ‖gTrue w - P w‖ ≤ ‖gTrue w - g0 w‖ + ‖g0 w - P w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 6 / 10 ^ 11 + 12 / 1000000 := add_le_add h1 h2
    _ ≤ 121 / 10000000 := by norm_num

private lemma integral_ft_sub_polyJt_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (t₀ : ℝ) :
    ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I) - 1) *
          Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))) -
      polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ ≤ 1 / 20000 := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  obtain ⟨⟨hP0_int, hP0_val⟩, ⟨hPd_int, hPd_val⟩, ⟨hPt_int, hPt_val⟩, ⟨hPt2_int, hPt2_val⟩⟩ :=
    poly_integrals_eq_p1 ω t₀
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hg_diff : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTrue w - odePoly ω 95 w‖ ≤ 121 / 10000000 := by
    intro w hw
    exact gTrue_odePoly_diff hδ₀ w hw
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hi1 : IntegrableOn (fun w : ℝ => Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) (Ioc (0 : ℝ) 1) := by
    refine hr1_int.mono'
      ((((continuousOn_const.mul hc_log).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    calc
      -Real.log w * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ -Real.log w * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le _))
      _ = w ^ (1 / 2 - 1 : ℝ) * -Real.log w := by ring
  have hsub_eq : (∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
      (∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w) =
      ∫ w : ℝ in Ioc (0 : ℝ) 1,
        (Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)) := by
    rw [← integral_sub hi1 hPt_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ => by ring
  have hbound : ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
        (Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w))‖ ≤ 1 / 20000 := by
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)‖ ≤
          (121 / 10000000) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw]
      have hmul := mul_le_mul_of_nonneg_left (hg_diff w hw)
        (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le (1 / 2 - 1 : ℝ)))
      linarith only [hmul]
    calc
      ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * (gTrue w - odePoly ω 95 w)‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, (121 / 10000000 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w)) :=
          le_trans (norm_integral_le_integral_norm _)
            (integral_mono_ae ((hi1.sub hPt_int).congr_fun (fun w _ => by
              change Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w -
                Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
              ring) measurableSet_Ioc).norm
              (hr1_int.const_mul _) hpt)
      _ = (121 / 10000000) * ∫ w : ℝ in Ioc (0 : ℝ) 1, w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) := integral_const_mul _ _
      _ ≤ 1 / 20000 := by rw [hr1_val]; norm_num
  calc ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
      polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖
      = ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * gTrue w) -
        (∫ w : ℝ in Ioc (0 : ℝ) 1,
          Complex.I * ↑(Real.log w) * ↑w ^ (s₀ - 1) * odePoly ω 95 w)‖ := by
          dsimp [ω, s₀]; rw [hPt_val]
    _ ≤ 1 / 20000 := by rw [hsub_eq]; exact hbound


private lemma integral_ft2_sub_polyJt2_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (t₀ : ℝ) :
    ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) *
          (w : ℂ) ^ (((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I) - 1) *
          Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))) -
      polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ ≤ 1 / 10000 := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  obtain ⟨⟨hP0_int, hP0_val⟩, ⟨hPd_int, hPd_val⟩, ⟨hPt_int, hPt_val⟩, ⟨hPt2_int, hPt2_val⟩⟩ :=
    poly_integrals_eq_p1 ω t₀
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hg_diff : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTrue w - odePoly ω 95 w‖ ≤ 121 / 10000000 := by
    intro w hw
    exact gTrue_odePoly_diff hδ₀ w hw
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hi2 : IntegrableOn (fun w : ℝ =>
      -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * gTrue w) (Ioc (0 : ℝ) 1) := by
    refine (hr2_int.const_mul (1 / 2)).mono'
      ((((continuousOn_const.mul (hc_log.mul hc_log)).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
    rw [hll]
    calc
      1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ 1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hw.1.le _))
      _ = 1 / 2 * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by ring
  have hsub_eq : (∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
      (∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w) =
      ∫ w : ℝ in Ioc (0 : ℝ) 1,
        (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
          (gTrue w - odePoly ω 95 w)) := by
    rw [← integral_sub hi2 hPt2_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ => by
      change -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w -
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
      ring
  have hbound : ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
        (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
          (gTrue w - odePoly ω 95 w))‖ ≤ 1 / 10000 := by
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖-(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) *
            (gTrue w - odePoly ω 95 w)‖ ≤
          ((1 / 2) * (121 / 10000000)) * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw]
      have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
      rw [hll]
      have hmul := mul_le_mul_of_nonneg_left (hg_diff w hw)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (Real.log w)))
          (Real.rpow_nonneg hw.1.le (1 / 2 - 1 : ℝ)))
      linarith only [hmul]
    calc
      ‖∫ w : ℝ in Ioc (0 : ℝ) 1,
          (-(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) *
            (gTrue w - odePoly ω 95 w))‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1,
            ((1 / 2) * (121 / 10000000) : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) :=
          le_trans (norm_integral_le_integral_norm _)
            (integral_mono_ae ((hi2.sub hPt2_int).congr_fun (fun w _ => by
              change -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w -
                -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w = _
              ring) measurableSet_Ioc).norm
              (hr2_int.const_mul _) hpt)
      _ = ((1 / 2) * (121 / 10000000)) * ∫ w : ℝ in Ioc (0 : ℝ) 1, w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2 :=
            integral_const_mul _ _
      _ ≤ 1 / 10000 := by rw [hr2_val]; norm_num
  calc ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
        -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
      polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖
      = ‖(∫ w : ℝ in Ioc (0 : ℝ) 1,
          -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * gTrue w) -
        (∫ w : ℝ in Ioc (0 : ℝ) 1,
          -(1 / 2 : ℂ) * (↑(Real.log w) * ↑(Real.log w)) * ↑w ^ (s₀ - 1) * odePoly ω 95 w)‖ := by
          dsimp [ω, s₀]; rw [hPt2_val]
    _ ≤ 1 / 10000 := by rw [hsub_eq]; exact hbound


private lemma G3_diff_le {δ₀ : ℝ} (hδ₀ : |δ₀| ≤ 1) (hδ t₀ ht1 ht2 : ℝ)
    (h1 : |ht1| ≤ 1 / 16) (h2 : |ht2| ≤ 1 / 16) :
    ‖G3 (δ₀ + hδ) (t₀ + ht1) - G3 (δ₀ + hδ) (t₀ + ht2)‖ ≤
      |ht1 - ht2| * (
        (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I
  let gTrue : ℝ → ℂ := fun w =>
    Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ))
  let base : ℝ → ℂ := fun w => (w : ℂ) ^ (s₀ - 1) * gTrue w
  let Ft : ℝ → ℂ := fun w =>
    Complex.I * (Real.log w : ℂ) * (w : ℂ) ^ (s₀ - 1) * gTrue w
  let Ft2 : ℝ → ℂ := fun w =>
    -(1 / 2 : ℂ) * ((Real.log w : ℂ) * (Real.log w : ℂ)) * (w : ℂ) ^ (s₀ - 1) * gTrue w
  let fd : ℝ → ℂ := fun w => (hδ : ℂ) * (6 * Real.pi * Complex.I * ((w : ℂ) ^ s₀ * gTrue w))
  let fFull : ℝ → ℝ → ℂ := fun ht w =>
    (w : ℂ) ^ (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1) *
      Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ))
  let φ : ℝ → ℝ → ℂ := fun ht w =>
    let A := ht * Real.log w
    let B := 6 * Real.pi * hδ * w
    (Complex.exp (Complex.I * (A : ℂ)) - 1 - Complex.I * (A : ℂ) + (A : ℂ) ^ 2 / 2) +
      (Complex.exp (Complex.I * (A : ℂ)) - 1) * (Complex.exp (Complex.I * (B : ℂ)) - 1) +
      (Complex.exp (Complex.I * (B : ℂ)) - 1 - Complex.I * (B : ℂ))
  obtain ⟨⟨hr0_int, hr0_val⟩, ⟨hr1_int, hr1_val⟩, ⟨hr2_int, hr2_val⟩, ⟨hr3_int, hr3_val⟩⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨⟨hr32_0_int, hr32_0_val⟩, ⟨hr32_1_int, hr32_1_val⟩, _, _⟩ :=
    real_integral_rpow_neg_log_pow_Ioc (by norm_num : (0 : ℝ) < 3 / 2)
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have hw_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖(w : ℂ) ^ (s₀ - 1)‖ = w ^ (1 / 2 - 1 : ℝ) := by
    intro w hw
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw.1]
    have : (s₀ - 1).re = 1 / 2 - 1 := by simp [s₀]
    rw [this]
  have hgTrue_norm : ∀ w : ℝ, ‖gTrue w‖ = Real.exp (-(9 / 2) * w ^ 2) := by
    intro w
    dsimp [gTrue]
    rw [Complex.norm_exp]
    have : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I * (δ₀ : ℂ) * (w : ℂ)).re =
        -(9 / 2) * w ^ 2 := by
      have h6 : (6 : ℂ) * ↑Real.pi * Complex.I * ↑δ₀ * ↑w = ↑(6 * Real.pi * δ₀ * w) * Complex.I := by
        push_cast; ring
      rw [h6]; simp [sq]
    rw [this]
  have hc_wp : ContinuousOn (fun w : ℝ => (w : ℂ) ^ (s₀ - 1)) (Ioc (0 : ℝ) 1) :=
    fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
  have hc_log : ContinuousOn (fun w : ℝ => (Real.log w : ℂ)) (Ioc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.comp (Real.continuousOn_log.mono fun w hw => hw.1.ne') (mapsTo_univ _ _)
  have hc_gT : ContinuousOn gTrue (Ioc (0 : ℝ) 1) := Continuous.continuousOn (by dsimp [gTrue]; fun_prop)
  have hbase_int : IntegrableOn base (Ioc (0 : ℝ) 1) := by
    refine hr0_int.mono' ((hc_wp.mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [base]; rw [norm_mul, hw_norm w hw, hgTrue_norm]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
      (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hFt_int : IntegrableOn Ft (Ioc (0 : ℝ) 1) := by
    refine hr1_int.mono'
      ((((continuousOn_const.mul hc_log).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [Ft]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (Real.log_nonpos hw.1.le hw.2), hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    calc
      -Real.log w * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ -Real.log w * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)) (Real.rpow_nonneg hw.1.le _))
      _ = w ^ (1 / 2 - 1 : ℝ) * -Real.log w := by ring
  have hFt2_int : IntegrableOn Ft2 (Ioc (0 : ℝ) 1) := by
    refine (hr2_int.const_mul (1 / 2)).mono'
      ((((continuousOn_const.mul (hc_log.mul hc_log)).mul hc_wp).mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    dsimp [Ft2]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm w hw, hgTrue_norm]
    have hexp1 : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
    have hll : |Real.log w| * |Real.log w| = (Real.log w) ^ 2 := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
    rw [hll]
    calc
      1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)
        ≤ 1 / 2 * (Real.log w) ^ 2 * w ^ (1 / 2 - 1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hw.1.le _))
      _ = 1 / 2 * (w ^ (1 / 2 - 1 : ℝ) * (Real.log w) ^ 2) := by ring
  have hws0_gT_int : IntegrableOn (fun w : ℝ => (w : ℂ) ^ s₀ * gTrue w) (Ioc (0 : ℝ) 1) := by
    have hc_ws0 : ContinuousOn (fun w : ℝ => (w : ℂ) ^ s₀) (Ioc (0 : ℝ) 1) :=
      fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt
    refine hr32_0_int.mono' ((hc_ws0.mul hc_gT).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, hgTrue_norm]
    have : s₀.re = 3 / 2 - 1 := by simp [s₀]; norm_num
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
      (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hfd_int : IntegrableOn fd (Ioc (0 : ℝ) 1) :=
    (hws0_gT_int.const_mul (6 * Real.pi * Complex.I)).const_mul (hδ : ℂ)
  have hfull_int : ∀ ht : ℝ, IntegrableOn (fFull ht) (Ioc (0 : ℝ) 1) := by
    intro ht
    refine hr0_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul (fun w hw => (continuousAt_ofReal_cpow_const _ _ (Or.inr hw.1.ne')).continuousWithinAt)
        (Continuous.continuousOn (by fun_prop))
    · rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with w hw
      dsimp [fFull]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, Complex.norm_exp]
      have hre1 : (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1).re = 1 / 2 - 1 := by simp
      have hre2 : (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * (Real.pi : ℂ) * Complex.I *
            ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ)).re = -(9 / 2) * w ^ 2 := by
        have h6 : (6 : ℂ) * (Real.pi : ℂ) * Complex.I * ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ) =
            ((6 * Real.pi * (δ₀ + hδ) * w : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h6]; simp [sq]
      rw [hre1, hre2]
      exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg w]))
        (Real.rpow_nonneg hw.1.le _)) (mul_one _).le
  have hfull_eq : ∀ ht : ℝ, ∀ w ∈ Ioc (0 : ℝ) 1,
      fFull ht w = base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w +
        base w * φ ht w := by
    intro ht w hw
    have hw0 : 0 < w := hw.1
    have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
    let A : ℝ := ht * Real.log w
    let B : ℝ := 6 * Real.pi * hδ * w
    have hw_split : (w : ℂ) ^ (((1 / 2 : ℂ) + ((t₀ + ht : ℝ) : ℂ) * Complex.I) - 1) =
        (w : ℂ) ^ (s₀ - 1) * Complex.exp (Complex.I * (A : ℂ)) := by
      have hexp_ht : Complex.exp (Complex.I * (A : ℂ)) = (w : ℂ) ^ ((ht : ℂ) * Complex.I) := by
        dsimp [A]
        rw [Complex.cpow_def_of_ne_zero hw_ne, ← Complex.ofReal_log hw0.le]
        congr 1; push_cast; ring
      rw [hexp_ht, ← Complex.cpow_add _ _ hw_ne]
      congr 1; dsimp [s₀]; push_cast; ring
    have hg_split : Complex.exp (-(9 / 2 : ℂ) * (w : ℂ) ^ 2 + 6 * Real.pi * Complex.I *
          ((δ₀ + hδ : ℝ) : ℂ) * (w : ℂ)) = gTrue w * Complex.exp (Complex.I * (B : ℂ)) := by
      dsimp [gTrue, B]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hws0_split : (w : ℂ) ^ s₀ = (w : ℂ) ^ (s₀ - 1) * (w : ℂ) := by
      conv_lhs => rw [show s₀ = (s₀ - 1) + 1 by ring, Complex.cpow_add _ _ hw_ne, Complex.cpow_one]
    dsimp only [fFull, base, Ft, Ft2, fd, φ]
    rw [hw_split, hg_split, hws0_split]
    dsimp only [A, B]
    push_cast
    ring
  have hG3_decomp : ∀ ht : ℝ, G3 (δ₀ + hδ) (t₀ + ht) =
      (∫ w : ℝ in Ioc (0 : ℝ) 1, base w) + (ht : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, fd w) + (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * φ ht w) := by
    intro ht
    have hφint : IntegrableOn (fun w => base w * φ ht w) (Ioc (0 : ℝ) 1) := by
      have hlin : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w)
          (Ioc (0 : ℝ) 1) :=
        (((hbase_int.add (hFt_int.const_mul _)).add (hFt2_int.const_mul _)).add hfd_int)
      have hsub := (hfull_int ht).sub hlin
      refine hsub.congr_fun ?_ measurableSet_Ioc
      intro w hw
      change fFull ht w - (base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w) =
        base w * φ ht w
      rw [hfull_eq ht w hw]
      ring
    have hcongr : ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, (base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w +
          base w * φ ht w) :=
      setIntegral_congr_fun measurableSet_Ioc (fun w hw => hfull_eq ht w hw)
    have h1 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w) (Ioc (0 : ℝ) 1) :=
      hbase_int.add (hFt_int.const_mul _)
    have h2 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w)
        (Ioc (0 : ℝ) 1) := h1.add (hFt2_int.const_mul _)
    have h3 : IntegrableOn (fun w => base w + (ht : ℂ) * Ft w + ((ht ^ 2 : ℝ) : ℂ) * Ft2 w + fd w)
        (Ioc (0 : ℝ) 1) := h2.add hfd_int
    change ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w = _
    rw [hcongr]
    rw [integral_add h3 hφint, integral_add h2 hfd_int, integral_add h1 (hFt2_int.const_mul _),
      integral_add hbase_int (hFt_int.const_mul _), integral_const_mul, integral_const_mul]
  -- bound the three parts
  have hFt_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w‖ ≤
      ‖polyJt ω s₀‖ + 1 / 20000 := by
    have := integral_ft_sub_polyJt_le hδ₀ t₀
    have h := norm_sub_norm_le (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) (polyJt ω s₀)
    -- h : ‖∫Ft‖ - ‖polyJt‖ ≤ ‖∫Ft - polyJt‖
    dsimp [Ft, ω, s₀] at h ⊢
    linarith [this, h]
  have hFt2_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w‖ ≤
      ‖polyJt2 ω s₀‖ + 1 / 10000 := by
    have := integral_ft2_sub_polyJt2_le hδ₀ t₀
    have h := norm_sub_norm_le (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) (polyJt2 ω s₀)
    dsimp [Ft2, ω, s₀] at h ⊢
    linarith [this, h]
  have hφ_bd : ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖ ≤
      |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by
    let maj : ℝ → ℝ := fun w =>
      |ht1 - ht2| * ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
        6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w)))
    have hbase_norm : ∀ w ∈ Ioc (0 : ℝ) 1, ‖base w‖ =
        w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2) := by
      intro w hw
      dsimp [base]
      rw [norm_mul, hw_norm w hw, hgTrue_norm]
    have hpt : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖base w * (φ ht1 w - φ ht2 w)‖ ≤ maj w := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with w hw
      have hw0 : 0 < w := hw.1
      have hw1 : w ≤ 1 := hw.2
      have hphi := phi_diff_bound ht1 ht2 hδ w hw0 hw1 h1 h2
      have hφeq : ( (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1 -
            Complex.I * ((ht1 * Real.log w : ℝ) : ℂ) +
            ((ht1 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
          (Complex.exp (Complex.I * ((ht1 * Real.log w : ℝ) : ℂ)) - 1) *
            (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
            Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) -
        ( (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1 -
            Complex.I * ((ht2 * Real.log w : ℝ) : ℂ) +
            ((ht2 * Real.log w : ℝ) : ℂ) ^ 2 / 2) +
          (Complex.exp (Complex.I * ((ht2 * Real.log w : ℝ) : ℂ)) - 1) *
            (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1) +
          (Complex.exp (Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ)) - 1 -
            Complex.I * ((6 * Real.pi * hδ * w : ℝ) : ℂ))) = φ ht1 w - φ ht2 w := by
        dsimp [φ]
      rw [norm_mul, hbase_norm w hw, hφeq]
      have hLnonpos : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw1
      have hLnn : 0 ≤ -Real.log w := by linarith
      have hLabs : |Real.log w| = -Real.log w := abs_of_nonpos hLnonpos
      have hL3 : |Real.log w| ^ 3 = (-Real.log w) ^ 3 := by rw [hLabs]
      have hBabs : |6 * Real.pi * hδ * w| = 6 * Real.pi * |hδ| * w := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos Real.pi_pos, abs_of_pos hw0]
      have hphi' := hphi
      rw [hL3, hLabs, hBabs] at hphi'
      have hexp_le : Real.exp (-(9 / 2) * w ^ 2) ≤ 1 := exp_neg_92_le_one_local w
      have hbrnn : 0 ≤ |ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
          (-Real.log w) * (6 * Real.pi * |hδ| * w)) := by positivity
      calc (w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)) * ‖φ ht1 w - φ ht2 w‖
          ≤ (w ^ (1 / 2 - 1 : ℝ) * Real.exp (-(9 / 2) * w ^ 2)) *
              (|ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
                (-Real.log w) * (6 * Real.pi * |hδ| * w))) := by
              exact mul_le_mul_of_nonneg_left hphi' (by positivity)
        _ ≤ (w ^ (1 / 2 - 1 : ℝ) * 1) *
              (|ht1 - ht2| * ((-Real.log w) ^ 3 / 512 +
                (-Real.log w) * (6 * Real.pi * |hδ| * w))) := by
              gcongr
        _ = maj w := by
              dsimp [maj]
              have hpow : w ^ (1 / 2 - 1 : ℝ) * w = w ^ (3 / 2 - 1 : ℝ) := by
                calc w ^ (1 / 2 - 1 : ℝ) * w = w ^ (1 / 2 - 1 : ℝ) * w ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = w ^ ((1 / 2 - 1) + 1 : ℝ) := by rw [← Real.rpow_add hw0]
                  _ = w ^ (3 / 2 - 1 : ℝ) := by congr 1; ring
              rw [← hpow]
              ring
    have hlin12 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) (Ioc (0 : ℝ) 1) :=
      (hFt_int.const_mul (ht1 - ht2 : ℂ)).add (hFt2_int.const_mul ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ))
    have hcomb := ((hfull_int ht1).sub (hfull_int ht2)).sub hlin12
    have hφint : IntegrableOn (fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) (Ioc (0 : ℝ) 1) := by
      refine hcomb.congr_fun ?_ measurableSet_Ioc
      intro w hw
      have hh1 := hfull_eq ht1 w hw
      have hh2 := hfull_eq ht2 w hw
      change (fFull ht1 w - fFull ht2 w) - ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) = base w * (φ ht1 w - φ ht2 w)
      rw [hh1, hh2]
      push_cast
      ring
    have hmaj_eq : maj = fun w : ℝ => |ht1 - ht2| *
        ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
          6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) := by
      funext w; dsimp [maj]
    have hmaj_int : IntegrableOn maj (Ioc (0 : ℝ) 1) := by
      have h1int : IntegrableOn (fun w : ℝ => (1 / 512 : ℝ) *
          (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3)) (Ioc (0 : ℝ) 1) :=
        hr3_int.const_mul _
      have h2int : IntegrableOn (fun w : ℝ => (6 * Real.pi * |hδ|) *
          (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        hr32_1_int.const_mul _
      have hsum : IntegrableOn (fun w : ℝ =>
          (1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        h1int.add h2int
      have hsm : IntegrableOn (fun w : ℝ => |ht1 - ht2| *
          ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w)))) (Ioc (0 : ℝ) 1) :=
        hsum.const_mul |ht1 - ht2|
      rw [hmaj_eq]
      exact hsm
    have hmaj_val : ∫ w : ℝ in Ioc (0 : ℝ) 1, maj w =
        |ht1 - ht2| * ((1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9)) := by
      have h1int : IntegrableOn (fun w : ℝ => (1 / 512 : ℝ) *
          (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3)) (Ioc (0 : ℝ) 1) :=
        hr3_int.const_mul _
      have h2int : IntegrableOn (fun w : ℝ => (6 * Real.pi * |hδ|) *
          (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) (Ioc (0 : ℝ) 1) :=
        hr32_1_int.const_mul _
      have hsum_int : ∫ w : ℝ in Ioc (0 : ℝ) 1,
          ((1 / 512 : ℝ) * (w ^ (1 / 2 - 1 : ℝ) * (-Real.log w) ^ 3) +
            6 * Real.pi * |hδ| * (w ^ (3 / 2 - 1 : ℝ) * (-Real.log w))) =
          (1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9) := by
        rw [integral_add h1int h2int, integral_const_mul, integral_const_mul, hr3_val, hr32_1_val]
        ring
      rw [hmaj_eq, integral_const_mul, hsum_int]
    calc ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖
        ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, ‖base w * (φ ht1 w - φ ht2 w)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℝ in Ioc (0 : ℝ) 1, maj w := integral_mono_ae hφint.norm hmaj_int hpt
      _ = |ht1 - ht2| * ((1 / 512 : ℝ) * 96 + 6 * Real.pi * |hδ| * (4 / 9)) := hmaj_val
      _ ≤ |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hpi : Real.pi ≤ 315 / 100 := le_of_lt hpi_lt_315
          have hpi_pos : 0 ≤ Real.pi := Real.pi_pos.le
          nlinarith [abs_nonneg hδ]
  -- assemble difference
  have hpoint : ∀ w ∈ Ioc (0 : ℝ) 1, fFull ht1 w - fFull ht2 w =
      (ht1 - ht2 : ℂ) * Ft w + ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w +
        base w * (φ ht1 w - φ ht2 w) := by
    intro w hw
    have h1e := hfull_eq ht1 w hw
    have h2e := hfull_eq ht2 w hw
    rw [h1e, h2e]
    push_cast
    ring
  have hG3_diff_eq : G3 (δ₀ + hδ) (t₀ + ht1) - G3 (δ₀ + hδ) (t₀ + ht2) =
      (ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)) := by
    have hlin1 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w) (Ioc (0 : ℝ) 1) :=
      hFt_int.const_mul (ht1 - ht2 : ℂ)
    have hlin2 : IntegrableOn (fun w : ℝ => ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w)
        (Ioc (0 : ℝ) 1) :=
      hFt2_int.const_mul ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ)
    have hlin12 : IntegrableOn (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) (Ioc (0 : ℝ) 1) :=
      hlin1.add hlin2
    have hφint : IntegrableOn (fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) (Ioc (0 : ℝ) 1) := by
      have hcomb := ((hfull_int ht1).sub (hfull_int ht2)).sub hlin12
      refine hcomb.congr_fun ?_ measurableSet_Ioc
      intro w hw
      have hh := hpoint w hw
      change (fFull ht1 w - fFull ht2 w) - ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) = base w * (φ ht1 w - φ ht2 w)
      rw [hh]; ring
    have hG3_eq (ht : ℝ) : G3 (δ₀ + hδ) (t₀ + ht) =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, fFull ht w := by
      simp only [G3, fFull]
    rw [hG3_eq ht1, hG3_eq ht2, ← integral_sub (hfull_int ht1) (hfull_int ht2)]
    have hcongr : ∫ w : ℝ in Ioc (0 : ℝ) 1, (fFull ht1 w - fFull ht2 w) =
        ∫ w : ℝ in Ioc (0 : ℝ) 1, ((ht1 - ht2 : ℂ) * Ft w +
          ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w + base w * (φ ht1 w - φ ht2 w)) :=
      setIntegral_congr_fun measurableSet_Ioc hpoint
    have hsum12 : (fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w +
          ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w + base w * (φ ht1 w - φ ht2 w)) =
        ((fun w : ℝ => (ht1 - ht2 : ℂ) * Ft w + ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) +
          fun w : ℝ => base w * (φ ht1 w - φ ht2 w)) := by
      funext w; simp
    rw [hcongr, hsum12]
    change (∫ w : ℝ in Ioc (0 : ℝ) 1, ((ht1 - ht2 : ℂ) * Ft w +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * Ft2 w) + base w * (φ ht1 w - φ ht2 w)) =
      (((ht1 - ht2 : ℂ) * ∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * ∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        ∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)
    rw [integral_add hlin12 hφint, integral_add hlin1 hlin2, integral_const_mul, integral_const_mul]
  have hsq_diff : |ht1 ^ 2 - ht2 ^ 2| ≤ |ht1 - ht2| / 8 := by
    rw [show ht1 ^ 2 - ht2 ^ 2 = (ht1 - ht2) * (ht1 + ht2) by ring, abs_mul]
    have hsum : |ht1 + ht2| ≤ 1 / 8 := by
      calc |ht1 + ht2| ≤ |ht1| + |ht2| := abs_add_le _ _
        _ ≤ 1 / 16 + 1 / 16 := add_le_add h1 h2
        _ = 1 / 8 := by norm_num
    have := mul_le_mul_of_nonneg_left hsum (abs_nonneg (ht1 - ht2))
    linarith
  have hA_bd : ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w)‖ ≤
      |ht1 - ht2| * (‖polyJt ω s₀‖ + 1 / 20000) := by
    have hcast : ((ht1 - ht2 : ℝ) : ℂ) = (ht1 : ℂ) - (ht2 : ℂ) := by push_cast; ring
    have hnorm : ‖((ht1 - ht2 : ℝ) : ℂ)‖ = |ht1 - ht2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, ← hcast, hnorm]
    exact mul_le_mul_of_nonneg_left hFt_bd (abs_nonneg _)
  have hB_bd : ‖((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w)‖ ≤
      |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) := by
    have hnorm : ‖(((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ))‖ = |ht1 ^ 2 - ht2 ^ 2| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hnorm]
    have := mul_le_mul hsq_diff hFt2_bd (norm_nonneg _) (div_nonneg (abs_nonneg _) (by norm_num))
    calc |ht1 ^ 2 - ht2 ^ 2| * ‖∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w‖
        ≤ (|ht1 - ht2| / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000) := this
      _ = |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) := by ring
  have hC_bd := hφ_bd
  rw [hG3_diff_eq]
  have htri : ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))‖
      ≤ ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w)‖ +
        ‖((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w)‖ +
        ‖∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w)‖ := by
    have h1 := norm_add_le
      ((ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w))
      (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))
    have h2 := norm_add_le
      ((ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w))
      (((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w))
    linarith
  calc ‖(ht1 - ht2 : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft w) +
        ((ht1 ^ 2 - ht2 ^ 2 : ℝ) : ℂ) * (∫ w : ℝ in Ioc (0 : ℝ) 1, Ft2 w) +
        (∫ w : ℝ in Ioc (0 : ℝ) 1, base w * (φ ht1 w - φ ht2 w))‖
      ≤ |ht1 - ht2| * (‖polyJt ω s₀‖ + 1 / 20000) +
        |ht1 - ht2| * ((1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000)) +
        |ht1 - ht2| * (3 / 16 + 9 * |hδ|) := by linarith [hA_bd, hB_bd, hC_bd]
    _ = |ht1 - ht2| * (
        (‖polyJt ω s₀‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 ω s₀‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by ring
    _ = |ht1 - ht2| * (
        (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + (t₀ : ℝ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ|) := by rfl


private lemma nat_div_add_one_ge_local (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    calc
      a = b * (a / b) + a % b := h1.symm
      _ < b * (a / b) + b := Nat.add_lt_add_left h2 _
      _ = (a / b + 1) * b := by ring
  exact_mod_cast hlt.le

private lemma den_flow_lower {δ₀ hδ : ℝ} (hδ₀ : |δ₀| ≤ 1)
    (shD : ℕ) (hshD : 0 < shD) (hhδ : |hδ| ≤ 1 / (shD : ℝ))
    (lDen udDenSum denLo : ℕ)
    (hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen)
    (hlDen : (lDen : ℝ) ≤ (S_nat : ℝ) *
      ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖)
    (hudDen : (S_nat : ℝ) *
      ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ)) :
    Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)) ≤
      ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
  let ω : ℝ := 6 * pi0R * δ₀
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  let udDen : ℕ := W6_HI_nat * udDenSum / S_nat + 1
  let subDen : ℕ := ((udDen + ERRD_nat) / shD + 1) + (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
  have hsub_eq : subDen = (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) := rfl
  have hdenLo' : denLo + subDen = lDen := by rw [hsub_eq]; exact hdenLo
  have hsub_le_l : subDen ≤ lDen := by omega
  have h6pi0_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have hsub_le : (S_nat : ℝ) * ((1 / 780 : ℝ) +
      |hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + (1 / 6000 : ℝ)) + 40 * hδ ^ 2) ≤ (subDen : ℝ) := by
    have hudDen_le : (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) ≤ (udDen : ℝ) := by
      dsimp only [udDen]
      calc
        (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖)
          = (6 * pi0R) * ((S_nat : ℝ) * ‖polyJdRaw ω sm1‖) := by ring
        _ ≤ ((W6_HI_nat : ℝ) / (S_nat : ℝ)) * (udDenSum : ℝ) :=
            mul_le_mul w6_pi0_le (by simpa [ω, sm1] using hudDen)
              (mul_nonneg S_nat_pos.le (norm_nonneg _))
              (div_nonneg (Nat.cast_nonneg _) S_nat_pos.le)
        _ = ((W6_HI_nat * udDenSum : ℕ) : ℝ) / (S_nat : ℝ) := by push_cast; ring
        _ ≤ ((W6_HI_nat * udDenSum / S_nat + 1 : ℕ) : ℝ) :=
            nat_div_add_one_ge_local _ _ S_nat_pos_nat
    have hterm_d : (S_nat : ℝ) * (|hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + 1 / 6000)) ≤
        (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) := by
      have hnn_inner : 0 ≤ (S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) + (S_nat : ℝ) * (1 / 6000) :=
        add_nonneg (mul_nonneg S_nat_pos.le (mul_nonneg h6pi0_pos.le (norm_nonneg _)))
          (mul_nonneg S_nat_pos.le (by norm_num))
      calc
        (S_nat : ℝ) * (|hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + 1 / 6000))
          = |hδ| * ((S_nat : ℝ) * ((6 * pi0R) * ‖polyJdRaw ω sm1‖) + (S_nat : ℝ) * (1 / 6000)) := by ring
        _ ≤ (1 / (shD : ℝ)) * ((udDen : ℝ) + (ERRD_nat : ℝ)) :=
            mul_le_mul hhδ (add_le_add hudDen_le S_errD_le) hnn_inner (by positivity)
        _ = ((udDen + ERRD_nat : ℕ) : ℝ) / (shD : ℝ) := by push_cast; ring
        _ ≤ (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) := nat_div_add_one_ge_local _ _ hshD
    have hhδ2 : hδ ^ 2 ≤ 1 / ((shD * shD : ℕ) : ℝ) := by
      have h1 : |hδ| ^ 2 ≤ (1 / (shD : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hhδ 2
      rw [sq_abs, div_pow] at h1; simpa [sq] using h1
    have hterm_40 : (S_nat : ℝ) * (40 * hδ ^ 2) ≤ ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ) := by
      calc
        (S_nat : ℝ) * (40 * hδ ^ 2) = (40 * (S_nat : ℝ)) * hδ ^ 2 := by ring
        _ ≤ (40 * (S_nat : ℝ)) * (1 / ((shD * shD : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hhδ2 (mul_nonneg (by norm_num) S_nat_pos.le)
        _ = ((40 * S_nat : ℕ) : ℝ) / ((shD * shD : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ) :=
            nat_div_add_one_ge_local _ _ (Nat.mul_pos hshD hshD)
    have hsub_cast : (subDen : ℝ) =
        (((udDen + ERRD_nat) / shD + 1 : ℕ) : ℝ) + ((ERR0_nat : ℝ) + ((40 * S_nat / (shD * shD) + 1 : ℕ) : ℝ)) := by
      dsimp only [subDen]; push_cast; ring
    rw [hsub_cast]
    linarith only [S_err0_le, hterm_d, hterm_40]
  let baseReal : ℝ := (1 / 780 : ℝ) + |hδ| * ((6 * pi0R) * ‖polyJdRaw ω sm1‖ + (1 / 6000 : ℝ)) +
    40 * hδ ^ 2
  have hden_le : (denLo : ℝ) / (S_nat : ℝ) ≤ ‖polyJ0 ω sm1‖ - baseReal := by
    rw [div_le_iff₀ S_nat_pos]
    have hcast : (lDen : ℝ) = (denLo : ℝ) + (subDen : ℝ) := by
      rw [← hdenLo']; push_cast; ring
    have h1 : (denLo : ℝ) ≤ (lDen : ℝ) := by
      have : (subDen : ℝ) ≥ 0 := Nat.cast_nonneg _
      linarith
    have h2 : (lDen : ℝ) ≤ (S_nat : ℝ) * ‖polyJ0 ω sm1‖ := by simpa [ω, sm1] using hlDen
    rw [show (‖polyJ0 ω sm1‖ - baseReal) * (S_nat : ℝ) =
      (S_nat : ℝ) * ‖polyJ0 ω sm1‖ - (S_nat : ℝ) * baseReal by ring]
    have hsub_le' : (S_nat : ℝ) * baseReal ≤ (subDen : ℝ) := by
      simpa [baseReal] using hsub_le
    have h3 : (denLo : ℝ) + (S_nat : ℝ) * baseReal ≤ (S_nat : ℝ) * ‖polyJ0 ω sm1‖ := by
      linarith only [h2, hcast, hsub_le']
    linarith only [h3]
  have hden_val := mellin_den_jet_ge hδ₀ hδ
  have hden_val' : Real.sqrt 3 * (‖polyJ0 ω sm1‖ - baseReal) ≤
      ‖mellinVal (δ₀ + hδ) sm1‖ := by
    simpa [ω, sm1, baseReal] using hden_val
  have hsqrt3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))
      ≤ Real.sqrt 3 * (‖polyJ0 ω sm1‖ - baseReal) :=
        mul_le_mul_of_nonneg_left hden_le hsqrt3_nonneg
    _ ≤ ‖mellinVal (δ₀ + hδ) sm1‖ := hden_val'


private theorem leaf_core_p1
    (δ₀ hδ : ℝ) (hδ₀ : |δ₀| ≤ 1) (shD : ℕ) (hshD : 0 < shD)
    (hhδ : |hδ| ≤ 1 / (shD : ℝ))
    (up udp uvt2 udMSum lDen udDenSum denLo : ℕ)
    (hup : ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (up : ℝ) / (S_nat : ℝ))
    (hudp : ‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (udp : ℝ) / (S_nat : ℝ))
    (huvt2 : ‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (uvt2 : ℝ) / (S_nat : ℝ))
    (hudM : ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤
      (udMSum : ℝ) / (S_nat : ℝ))
    (hlDen : (lDen : ℝ) ≤ (S_nat : ℝ) *
      ‖polyJ0 (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖)
    (hudDen : (S_nat : ℝ) *
      ‖polyJdRaw (6 * pi0R * δ₀) ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ))
    (hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen)
    (hnum : ((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
        (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
        3 / 16 + 9 / (shD : ℝ) +
        2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
          (242 / 10000000 + (1 / (shD : ℝ)) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
            40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 + 10 / (16 * (shD : ℝ)) + 1 / 256)) +
        1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ)))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
  let ω : ℝ := 6 * pi0R * δ₀
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  let s1c : ℂ := (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I
  let s2c : ℂ := (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I
  let shR : ℝ := (shD : ℝ)
  have hshR_pos : 0 < shR := by dsimp [shR]; exact_mod_cast hshD
  have hshR_ne : shR ≠ 0 := hshR_pos.ne'
  have hS_pos : (0 : ℝ) < (S_nat : ℝ) := S_nat_pos
  obtain ⟨hpi_le_pi0, hpi_diff, hpi_lt_315, h6pi0_le19⟩ := pi_approx_pi0R
  have h6pi0_pos : (0 : ℝ) < 6 * pi0R := by unfold pi0R; norm_num
  -- G3 uniform bound on the window
  let E0 : ℝ := 242 / 10000000 + (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
    40 / shR ^ 2 + 1 / 320000 + 1 / 2560000 + 10 / (16 * shR) + 1 / 256
  let G3max : ℝ := ((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
    (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) + E0
  let D3 : ℝ := ((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
    (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) + 3 / 16 + 9 / shR
  have hup' : ‖polyJ0 ω s23‖ ≤ (up : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hup
  have hudp' : ‖polyJt ω s23‖ ≤ (udp : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hudp
  have huvt2' : ‖polyJt2 ω s23‖ ≤ (uvt2 : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using huvt2
  have hudM' : ‖polyJdRaw ω s23‖ ≤ (udMSum : ℝ) / (S_nat : ℝ) := by simpa [ω, s23] using hudM
  have hG3_uniform : ∀ t : ℝ, -(67 / 48) ≤ t → t ≤ -(11 / 8) →
      ‖G3 (δ₀ + hδ) t‖ ≤ G3max := by
    intro t htlo hthi
    let ht : ℝ := t + 23 / 16
    have hht_lo : (1 / 24 : ℝ) ≤ ht := by dsimp [ht]; linarith
    have hht_hi : ht ≤ 1 / 16 := by dsimp [ht]; linarith
    have hht_abs : |ht| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> linarith
    have hjet := G3_jet_approx hδ₀ hδ (-(23 / 16)) ht
    have ht_eq : (-(23 / 16 : ℝ)) + ht = t := by dsimp [ht]; ring
    rw [ht_eq] at hjet
    have hpoly : ‖polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ ≤
        ((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) := by
      have htri1 := norm_add_le (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23)
        (((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      have htri2 := norm_add_le (polyJ0 ω s23) ((ht : ℂ) * polyJt ω s23)
      have hht1 : ‖(ht : ℂ) * polyJt ω s23‖ ≤ (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hht_abs hudp' (norm_nonneg _) (by norm_num)
      have hht2 : ‖((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ ≤
          (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsq : |ht ^ 2| ≤ 1 / 256 := by
          have := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 2
          rw [sq_abs] at this
          norm_num at this ⊢
          linarith [sq_nonneg ht]
        exact mul_le_mul hsq huvt2' (norm_nonneg _) (by norm_num)
      have h1 := norm_add_le (polyJ0 ω s23) ((ht : ℂ) * polyJt ω s23)
      have h2 := norm_add_le (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23)
        (((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      linarith only [h1, h2, hup', hht1, hht2]
    have herr : 242 / 10000000 +
        |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) +
        |ht| * (1 / 20000 : ℝ) + ht ^ 2 * (1 / 10000 : ℝ) +
        40 * hδ ^ 2 + 10 * |ht| * |hδ| + 16 * |ht| ^ 3 ≤ E0 := by
      have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
      have htermD : |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) ≤
          (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) := by
        have h1 : (6 * pi0R) * ‖polyJdRaw ω s23‖ ≤ 19 * ((udMSum : ℝ) / (S_nat : ℝ)) := by
          have hnn : 0 ≤ ‖polyJdRaw ω s23‖ := norm_nonneg _
          have h6 : 6 * pi0R ≤ 19 := h6pi0_le19
          calc (6 * pi0R) * ‖polyJdRaw ω s23‖ ≤ 19 * ‖polyJdRaw ω s23‖ :=
                mul_le_mul_of_nonneg_right h6 hnn
            _ ≤ 19 * ((udMSum : ℝ) / (S_nat : ℝ)) :=
                mul_le_mul_of_nonneg_left hudM' (by norm_num)
        have hinner : 0 ≤ (6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000 := by positivity
        calc |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000)
            ≤ (1 / shR) * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + 1 / 6000) :=
              mul_le_mul_of_nonneg_right hδabs hinner
          _ ≤ (1 / shR) * (19 * ((udMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) := by
              gcongr
      have hht_t : |ht| * (1 / 20000 : ℝ) ≤ 1 / 320000 := by
        calc |ht| * (1 / 20000 : ℝ) ≤ (1 / 16) * (1 / 20000) :=
              mul_le_mul_of_nonneg_right hht_abs (by norm_num)
          _ = 1 / 320000 := by norm_num
      have hht_t2 : ht ^ 2 * (1 / 10000 : ℝ) ≤ 1 / 2560000 := by
        have hsq : ht ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 2
          rwa [sq_abs] at this
        calc ht ^ 2 * (1 / 10000 : ℝ) ≤ (1 / 16) ^ 2 * (1 / 10000) :=
              mul_le_mul_of_nonneg_right hsq (by norm_num)
          _ = 1 / 2560000 := by norm_num
      have hδ2 : 40 * hδ ^ 2 ≤ 40 / shR ^ 2 := by
        have h1 : hδ ^ 2 ≤ 1 / shR ^ 2 := by
          have h2 : |hδ| ^ 2 ≤ (1 / shR) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (by simpa [shR] using hhδ) 2
          rw [sq_abs, div_pow] at h2
          simpa [div_pow] using h2
        calc 40 * hδ ^ 2 ≤ 40 * (1 / shR ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 40 / shR ^ 2 := by ring
      have hcross : 10 * |ht| * |hδ| ≤ 10 / (16 * shR) := by
        have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
        calc 10 * |ht| * |hδ| ≤ 10 * (1 / 16) * (1 / shR) := by
              gcongr
          _ = 10 / (16 * shR) := by ring
      have hcube : 16 * |ht| ^ 3 ≤ 1 / 256 := by
        have h1 : |ht| ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg ht) hht_abs 3
        calc 16 * |ht| ^ 3 ≤ 16 * (1 / 16) ^ 3 := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 1 / 256 := by norm_num
      dsimp [E0]
      linarith only [htermD, hht_t, hht_t2, hδ2, hcross, hcube]
    have hG3_le : ‖G3 (δ₀ + hδ) t‖ ≤
        ‖polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23‖ +
          (242 / 10000000 +
            |hδ| * ((6 * pi0R) * ‖polyJdRaw ω s23‖ + (1 / 6000 : ℝ)) +
            |ht| * (1 / 20000 : ℝ) + ht ^ 2 * (1 / 10000 : ℝ) +
            40 * hδ ^ 2 + 10 * |ht| * |hδ| + 16 * |ht| ^ 3) := by
      have := norm_sub_norm_le (G3 (δ₀ + hδ) t)
        (polyJ0 ω s23 + (ht : ℂ) * polyJt ω s23 + ((ht ^ 2 : ℝ) : ℂ) * polyJt2 ω s23)
      linarith only [this, hjet]
    have : ‖G3 (δ₀ + hδ) t‖ ≤ G3max := by
      dsimp [G3max]
      linarith only [hG3_le, hpoly, herr]
    exact this
  -- G3 difference bound
  have hG3_diff : ‖G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2‖ ≤ D3 * |t1 - t2| := by
    let ht1 : ℝ := t1 + 23 / 16
    let ht2 : ℝ := t2 + 23 / 16
    have h1a : |ht1| ≤ 1 / 16 := by
      dsimp [ht1]; rw [abs_le]; constructor <;> linarith
    have h2a : |ht2| ≤ 1 / 16 := by
      dsimp [ht2]; rw [abs_le]; constructor <;> linarith
    have hdiff := G3_diff_le hδ₀ hδ (-(23 / 16)) ht1 ht2 h1a h2a
    have ht_eq1 : (-(23 / 16 : ℝ)) + ht1 = t1 := by dsimp [ht1]; ring
    have ht_eq2 : (-(23 / 16 : ℝ)) + ht2 = t2 := by dsimp [ht2]; ring
    rw [ht_eq1, ht_eq2] at hdiff
    have hdt : |ht1 - ht2| = |t1 - t2| := by dsimp [ht1, ht2]; ring_nf
    rw [hdt] at hdiff
    have hJt_eq : ‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ = ‖polyJt ω s23‖ := by
      rfl
    have hJt2_eq : ‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ = ‖polyJt2 ω s23‖ := by
      rfl
    have hinside : (‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 20000) +
        (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 10000) +
        3 / 16 + 9 * |hδ| ≤ D3 := by
      rw [hJt_eq, hJt2_eq]
      have hδabs : |hδ| ≤ 1 / shR := by simpa [shR] using hhδ
      dsimp [D3]
      have h9 : 9 * |hδ| ≤ 9 / shR := by
        calc 9 * |hδ| ≤ 9 * (1 / shR) := mul_le_mul_of_nonneg_left hδabs (by norm_num)
          _ = 9 / shR := by ring
      linarith only [hudp', huvt2', h9]
    calc ‖G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2‖
        ≤ |t1 - t2| * ((‖polyJt (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 20000) +
          (1 / 8) * (‖polyJt2 (6 * pi0R * δ₀) ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ + 1 / 10000) +
          3 / 16 + 9 * |hδ|) := hdiff
      _ ≤ |t1 - t2| * D3 := mul_le_mul_of_nonneg_left hinside (abs_nonneg _)
      _ = D3 * |t1 - t2| := by ring
  -- reference lower bound
  have hFlow : Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)) ≤
      ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ :=
    den_flow_lower hδ₀ shD hshD hhδ lDen udDenSum denLo hdenLo hlDen hudDen
  -- split Mellin value into G3 and tail
  let T : ℝ → ℂ := fun t => ∫ u : ℝ in Ioi (3 : ℝ),
    (u : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      ((Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ₀ + hδ) * u : ℝ) : ℂ)))
  have hsplit1 : mellinVal (δ₀ + hδ) s1c = (3 : ℂ) ^ s1c * G3 (δ₀ + hδ) t1 + T t1 := by
    dsimp [s1c, T]
    simpa only using mellinVal_eq_G3_add_tail (δ₀ + hδ) t1
  have hsplit2 : mellinVal (δ₀ + hδ) s2c = (3 : ℂ) ^ s2c * G3 (δ₀ + hδ) t2 + T t2 := by
    dsimp [s2c, T]
    simpa only using mellinVal_eq_G3_add_tail (δ₀ + hδ) t2
  have htail : ‖T t1 - T t2‖ ≤ (1 / 4) * |t1 - t2| := by
    dsimp [T]
    simpa only using tail_diff_le (δ₀ + hδ) t1 t2
  -- bounds on the three pieces
  have hnorm3 : ‖(3 : ℂ) ^ s1c‖ = Real.sqrt 3 := by
    have hbase : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hre : s1c.re = (1 / 2 : ℝ) := by simp [s1c]
    rw [hre, ← Real.sqrt_eq_rpow]
  have h3diff : ‖(3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c‖ ≤ 2 * Real.sqrt 3 * |t1 - t2| := by
    have hne3 : (3 : ℂ) ≠ 0 := by norm_num
    have hfac : (3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c =
        (3 : ℂ) ^ s2c * ((3 : ℂ) ^ (s1c - s2c) - 1) := by
      rw [mul_sub, mul_one, ← Complex.cpow_add _ _ hne3]
      congr 2; ring
    have hsub : s1c - s2c = ((t1 - t2 : ℝ) : ℂ) * Complex.I := by
      dsimp [s1c, s2c]; push_cast; ring
    rw [hfac, norm_mul, hsub]
    have hnorm3s2 : ‖(3 : ℂ) ^ s2c‖ = Real.sqrt 3 := by
      have hbase : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hre : s2c.re = (1 / 2 : ℝ) := by simp [s2c]
      rw [hre, ← Real.sqrt_eq_rpow]
    rw [hnorm3s2]
    have hcpowI : (3 : ℂ) ^ (((t1 - t2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero hne3]
      have hlog3 : Complex.log (3 : ℂ) = ((Real.log 3 : ℝ) : ℂ) := by
        simpa using (Complex.ofReal_log (x := (3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 3)).symm
      rw [hlog3]
      congr 1; push_cast; ring
    rw [hcpowI]
    have hexp := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t1 - t2) * Real.log 3)
    have hexp' : ‖Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) - 1‖ ≤
        |t1 - t2| * Real.log 3 := by
      have := hexp
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))] at this
      exact this
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at this ⊢
      linarith
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hmul : |t1 - t2| * Real.log 3 ≤ |t1 - t2| * 2 :=
      mul_le_mul_of_nonneg_left hlog3 (abs_nonneg _)
    calc Real.sqrt 3 * ‖Complex.exp (Complex.I * ((((t1 - t2) * Real.log 3 : ℝ) : ℂ))) - 1‖
        ≤ Real.sqrt 3 * (|t1 - t2| * Real.log 3) :=
          mul_le_mul_of_nonneg_left hexp' (Real.sqrt_nonneg 3)
      _ ≤ Real.sqrt 3 * (|t1 - t2| * 2) :=
          mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 3)
      _ = 2 * Real.sqrt 3 * |t1 - t2| := by ring
  -- assemble
  have hG3_t2 := hG3_uniform t2 h2lo h2hi
  have hG3_t1 := hG3_uniform t1 h1lo h1hi
  have hdiff_eq : mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
      mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) =
      (3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2) := by
    have hs1 : s1c = (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I := rfl
    have hs2 : s2c = (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I := rfl
    rw [hs1, hs2, hsplit1, hsplit2]
    ring
  have hA : ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2)‖ ≤
      Real.sqrt 3 * (D3 * |t1 - t2|) := by
    rw [norm_mul, hnorm3]
    exact mul_le_mul_of_nonneg_left hG3_diff (Real.sqrt_nonneg 3)
  have hB : ‖((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2‖ ≤
      (2 * Real.sqrt 3 * |t1 - t2|) * G3max := by
    rw [norm_mul]
    exact mul_le_mul h3diff hG3_t2 (norm_nonneg _) (by positivity)
  have htri : ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2)‖ ≤
      Real.sqrt 3 * (D3 * |t1 - t2|) + (2 * Real.sqrt 3 * |t1 - t2|) * G3max +
        (1 / 4) * |t1 - t2| := by
    have h12 := norm_add_le
      ((3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
        ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2) (T t1 - T t2)
    have h1 := norm_add_le
      ((3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2))
      (((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2)
    linarith only [h12, h1, hA, hB, htail]
  have hsqrt3_ge : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hconst : Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4 ≤ 24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg 3)
    have h1 : (1 / 4 : ℝ) ≤ Real.sqrt 3 * (1 / 6) := by
      have hm := mul_le_mul_of_nonneg_left hsqrt3_ge (by norm_num : (0 : ℝ) ≤ 1 / 6)
      norm_num at hm ⊢
      linarith
    have h2 : Real.sqrt 3 * (D3 + 2 * G3max + 1 / 6) =
        Real.sqrt 3 * (D3 + 2 * G3max) + Real.sqrt 3 * (1 / 6) := by ring
    have h3 : Real.sqrt 3 * (D3 + 2 * G3max + 1 / 6) ≤
        Real.sqrt 3 * (24 * ((denLo : ℝ) / (S_nat : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
      simpa [D3, G3max, E0, shR] using hnum
    nlinarith only [h1, h2, h3]
  have htarget_mul : |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) ≤
      24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by
    have hstep : |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) ≤
        |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) :=
      mul_le_mul_of_nonneg_left hconst (abs_nonneg _)
    have hflow' : |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) ≤
        |t1 - t2| * (24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖) := by
      have h24 : 24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ))) ≤
          24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ :=
        mul_le_mul_of_nonneg_left hFlow (by norm_num)
      exact mul_le_mul_of_nonneg_left h24 (abs_nonneg _)
    calc |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4)
        ≤ |t1 - t2| * (24 * (Real.sqrt 3 * ((denLo : ℝ) / (S_nat : ℝ)))) := hstep
      _ ≤ |t1 - t2| * (24 * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖) := hflow'
      _ = 24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := by ring
  calc ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖
      = ‖(3 : ℂ) ^ s1c * (G3 (δ₀ + hδ) t1 - G3 (δ₀ + hδ) t2) +
          ((3 : ℂ) ^ s1c - (3 : ℂ) ^ s2c) * G3 (δ₀ + hδ) t2 + (T t1 - T t2)‖ := by rw [hdiff_eq]
    _ ≤ Real.sqrt 3 * (D3 * |t1 - t2|) + (2 * Real.sqrt 3 * |t1 - t2|) * G3max +
          (1 / 4) * |t1 - t2| := htri
    _ = |t1 - t2| * (Real.sqrt 3 * (D3 + 2 * G3max) + 1 / 4) := by ring
    _ ≤ 24 * |t1 - t2| * ‖mellinVal (δ₀ + hδ) ((1 / 2 : ℂ) - Complex.I)‖ := htarget_mul


private theorem leaf_extract_p1
    {bt : P2MP1.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP1.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP1.GaussSmallBridge.checkFastDTree P2MP1.GaussSmallBridge.S_nat
      P2MP1.GaussSmallBridge.Z_nat P2MP1.GaussSmallBridge.PI0_DEN_nat
      P2MP1.GaussSmallBridge.W6_NUM_nat P2MP1.GaussSmallBridge.W6_HI_nat
      P2MP1.GaussSmallBridge.ERR0_nat P2MP1.GaussSmallBridge.ERRD_nat
      P2MP1.GaussSmallBridge.ERRT_nat P2MP1.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP1.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP1.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP1.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP1.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP1.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP1.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP1.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP1.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP1.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP1.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP1.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP1.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP1.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP1.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP1.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP1.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP1.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP1.GaussSmallBridge.pi0R := by
    unfold P2MP1.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP1.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP1.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP1.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP1.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP1.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0r -
      P2MP1.GaussSmallBridge.PAD_nat
    let iLo := P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0i -
      P2MP1.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP1.GaussSmallBridge.PAD_nat ≤
          P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
        have := abs_ge_abs_sub_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
          (P2MP1.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP1.GaussSmallBridge.PAD_nat ≤
          P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
        have := abs_ge_abs_sub_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
          (P2MP1.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP1.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dvdr +
          P2MP1.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
      have := abs_le_abs_add_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
        (P2MP1.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP1.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP1.GaussSmallBridge.onatAbs P2MP1.GaussSmallBridge.Z_nat dvdi +
          P2MP1.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP1.GaussSmallBridge.onatAbs_eq_abs]
      have := abs_le_abs_add_err ((P2MP1.GaussSmallBridge.S_nat : ℝ) *
        (P2MP1.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP1.GaussSmallBridge.valZ P2MP1.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP1.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP1.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP1.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP1.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p1 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP1.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP1.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP1.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP1.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
      (ERR0_nat + (40 * S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup' hudp' huvt2' hudM'
    hlDen_le hudDen_sum hdenLo ?_ h1lo h1hi h2lo h2hi
  dsimp [subDen, denLo, shD, dq1]
  simpa [subDen, denLo, shD, dq1] using hnum


private lemma bEx_eq_p1_p2 : P2MP1.GaussSmallBridge.bEx = P2MP2.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP2.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma bEx_eq_p1_p3 : P2MP1.GaussSmallBridge.bEx = P2MP3.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP3.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma bEx_eq_p1_p4 : P2MP1.GaussSmallBridge.bEx = P2MP4.GaussSmallBridge.bEx := by
  funext ω n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [P2MP1.GaussSmallBridge.bEx, P2MP4.GaussSmallBridge.bEx]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma polyJ0_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP2.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP2.GaussSmallBridge.polyJ0, bEx_eq_p1_p2]
private lemma polyJdRaw_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP2.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP2.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p2]
private lemma polyJt_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJt = P2MP2.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP2.GaussSmallBridge.polyJt, bEx_eq_p1_p2]
private lemma polyJt2_eq_p1_p2 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP2.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP2.GaussSmallBridge.polyJt2, bEx_eq_p1_p2]

private lemma polyJ0_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP3.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP3.GaussSmallBridge.polyJ0, bEx_eq_p1_p3]
private lemma polyJdRaw_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP3.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP3.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p3]
private lemma polyJt_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJt = P2MP3.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP3.GaussSmallBridge.polyJt, bEx_eq_p1_p3]
private lemma polyJt2_eq_p1_p3 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP3.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP3.GaussSmallBridge.polyJt2, bEx_eq_p1_p3]

private lemma polyJ0_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJ0 = P2MP4.GaussSmallBridge.polyJ0 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJ0, P2MP4.GaussSmallBridge.polyJ0, bEx_eq_p1_p4]
private lemma polyJdRaw_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJdRaw = P2MP4.GaussSmallBridge.polyJdRaw := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJdRaw, P2MP4.GaussSmallBridge.polyJdRaw, bEx_eq_p1_p4]
private lemma polyJt_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJt = P2MP4.GaussSmallBridge.polyJt := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt, P2MP4.GaussSmallBridge.polyJt, bEx_eq_p1_p4]
private lemma polyJt2_eq_p1_p4 :
    P2MP1.GaussSmallBridge.polyJt2 = P2MP4.GaussSmallBridge.polyJt2 := by
  funext ω s; simp only [P2MP1.GaussSmallBridge.polyJt2, P2MP4.GaussSmallBridge.polyJt2, bEx_eq_p1_p4]

private lemma S_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.S_nat = P2MP2.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP2.GaussSmallBridge.S_nat_eq]
private lemma Z_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP2.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP2.GaussSmallBridge.Z_nat_eq]
private lemma PAD_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP2.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP2.GaussSmallBridge.PAD_nat_eq]
private lemma PI0_DEN_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP2.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP2.GaussSmallBridge.PI0_DEN_nat_eq]
private lemma W6_NUM_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP2.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP2.GaussSmallBridge.W6_NUM_nat_eq]
private lemma W6_HI_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP2.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP2.GaussSmallBridge.W6_HI_nat_eq]
private lemma ERR0_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP2.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP2.GaussSmallBridge.ERR0_nat_eq]
private lemma ERRD_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP2.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP2.GaussSmallBridge.ERRD_nat_eq]
private lemma ERRT_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP2.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP2.GaussSmallBridge.ERRT_nat_eq]
private lemma ERRT2_nat_eq_p1_p2 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP2.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP2.GaussSmallBridge.ERRT2_nat_eq]
private lemma pi0R_eq_p1_p2 :
    P2MP1.GaussSmallBridge.pi0R = P2MP2.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP2.GaussSmallBridge.pi0R
  rfl
private lemma S_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.S_nat = P2MP3.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP3.GaussSmallBridge.S_nat_eq]
private lemma Z_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP3.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP3.GaussSmallBridge.Z_nat_eq]
private lemma PAD_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP3.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP3.GaussSmallBridge.PAD_nat_eq]
private lemma PI0_DEN_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP3.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP3.GaussSmallBridge.PI0_DEN_nat_eq]
private lemma W6_NUM_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP3.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP3.GaussSmallBridge.W6_NUM_nat_eq]
private lemma W6_HI_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP3.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP3.GaussSmallBridge.W6_HI_nat_eq]
private lemma ERR0_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP3.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP3.GaussSmallBridge.ERR0_nat_eq]
private lemma ERRD_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP3.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP3.GaussSmallBridge.ERRD_nat_eq]
private lemma ERRT_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP3.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP3.GaussSmallBridge.ERRT_nat_eq]
private lemma ERRT2_nat_eq_p1_p3 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP3.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP3.GaussSmallBridge.ERRT2_nat_eq]
private lemma pi0R_eq_p1_p3 :
    P2MP1.GaussSmallBridge.pi0R = P2MP3.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP3.GaussSmallBridge.pi0R
  rfl
private lemma S_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.S_nat = P2MP4.GaussSmallBridge.S_nat := by
  rw [P2MP1.GaussSmallBridge.S_nat_eq, P2MP4.GaussSmallBridge.S_nat_eq]
private lemma Z_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.Z_nat = P2MP4.GaussSmallBridge.Z_nat := by
  rw [P2MP1.GaussSmallBridge.Z_nat_eq, P2MP4.GaussSmallBridge.Z_nat_eq]
private lemma PAD_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.PAD_nat = P2MP4.GaussSmallBridge.PAD_nat := by
  rw [P2MP1.GaussSmallBridge.PAD_nat_eq, P2MP4.GaussSmallBridge.PAD_nat_eq]
private lemma PI0_DEN_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.PI0_DEN_nat = P2MP4.GaussSmallBridge.PI0_DEN_nat := by
  rw [P2MP1.GaussSmallBridge.PI0_DEN_nat_eq, P2MP4.GaussSmallBridge.PI0_DEN_nat_eq]
private lemma W6_NUM_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.W6_NUM_nat = P2MP4.GaussSmallBridge.W6_NUM_nat := by
  rw [P2MP1.GaussSmallBridge.W6_NUM_nat_eq, P2MP4.GaussSmallBridge.W6_NUM_nat_eq]
private lemma W6_HI_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.W6_HI_nat = P2MP4.GaussSmallBridge.W6_HI_nat := by
  rw [P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP4.GaussSmallBridge.W6_HI_nat_eq]
private lemma ERR0_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERR0_nat = P2MP4.GaussSmallBridge.ERR0_nat := by
  rw [P2MP1.GaussSmallBridge.ERR0_nat_eq, P2MP4.GaussSmallBridge.ERR0_nat_eq]
private lemma ERRD_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRD_nat = P2MP4.GaussSmallBridge.ERRD_nat := by
  rw [P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP4.GaussSmallBridge.ERRD_nat_eq]
private lemma ERRT_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRT_nat = P2MP4.GaussSmallBridge.ERRT_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT_nat_eq, P2MP4.GaussSmallBridge.ERRT_nat_eq]
private lemma ERRT2_nat_eq_p1_p4 :
    P2MP1.GaussSmallBridge.ERRT2_nat = P2MP4.GaussSmallBridge.ERRT2_nat := by
  rw [P2MP1.GaussSmallBridge.ERRT2_nat_eq, P2MP4.GaussSmallBridge.ERRT2_nat_eq]
private lemma pi0R_eq_p1_p4 :
    P2MP1.GaussSmallBridge.pi0R = P2MP4.GaussSmallBridge.pi0R := by
  unfold P2MP1.GaussSmallBridge.pi0R P2MP4.GaussSmallBridge.pi0R
  rfl
private lemma onatMulDiv_zero_num_p2 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP2.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP2.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

private lemma onatAdd_zero_right_p2 (z u : Nat) :
    P2MP2.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP2.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

private theorem strip23_q_bounds_p2
    {bt : P2MP2.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP2.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat (P2MP2.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP2.GaussSmallBridge.S_nat : ℝ) * P2MP2.GaussSmallBridge.bEx ω n| ≤ P2MP2.GaussSmallBridge.uSeq n ∧
      |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat (P2MP2.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP2.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP2.GaussSmallBridge.checkStrip P2MP2.GaussSmallBridge.S_nat P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.W6_HI_nat P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP2.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP2.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP2.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP2.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP2.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p2, onatAdd_zero_right_p2] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP2.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat v0r - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat v0i - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vtr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vti - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vt2r - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vt2i - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP2.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP2.GaussSmallBridge.E_SUM)
      (hok : (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) * (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) * (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vr + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat vi + P2MP2.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP2.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP2.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP2.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP2.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdr - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP2.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat vdi - (P2MP2.GaussSmallBridge.S_nat : ℝ) * (P2MP2.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP2.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP2.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP2.GaussSmallBridge.PAD_nat] using hokUd)


private theorem leaf_extract_p2
    {bt : P2MP2.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP2.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP2.GaussSmallBridge.checkFastDTree P2MP2.GaussSmallBridge.S_nat
      P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.PI0_DEN_nat
      P2MP2.GaussSmallBridge.W6_NUM_nat P2MP2.GaussSmallBridge.W6_HI_nat
      P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat
      P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP2.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP2.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP2.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP2.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP2.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP2.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP2.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP2.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP2.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP2.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP2.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP2.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP2.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP2.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP2.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP2.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP2.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP2.GaussSmallBridge.pi0R := by
    unfold P2MP2.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP2.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP2.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP2.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP2.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP2.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP2.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP2.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0r -
      P2MP2.GaussSmallBridge.PAD_nat
    let iLo := P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0i -
      P2MP2.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP2.GaussSmallBridge.PAD_nat ≤
          P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP2.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
          (P2MP2.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP2.GaussSmallBridge.PAD_nat ≤
          P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP2.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
          (P2MP2.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP2.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP2.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dvdr +
          P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
        (P2MP2.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP2.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP2.GaussSmallBridge.onatAbs P2MP2.GaussSmallBridge.Z_nat dvdi +
          P2MP2.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP2.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP2.GaussSmallBridge.abs_le_abs_add_err ((P2MP2.GaussSmallBridge.S_nat : ℝ) *
        (P2MP2.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP2.GaussSmallBridge.valZ P2MP2.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP2.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP2.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP2.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP2.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p2 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP2.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP2.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP2.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP2.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP2.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP2.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP2.GaussSmallBridge.S_nat + 1 + P2MP2.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP2.GaussSmallBridge.ERR0_nat + (40 * P2MP2.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p2, ← S_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p2, ← S_nat_eq_p1_p2, ← ERRD_nat_eq_p1_p2,
      ← ERR0_nat_eq_p1_p2] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p2, ← S_nat_eq_p1_p2, ← ERRD_nat_eq_p1_p2, ← ERR0_nat_eq_p1_p2, ← pi0R_eq_p1_p2] using hnum



private lemma onatMulDiv_zero_num_p3 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP3.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP3.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

private lemma onatAdd_zero_right_p3 (z u : Nat) :
    P2MP3.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP3.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

private theorem strip23_q_bounds_p3
    {bt : P2MP3.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP3.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat (P2MP3.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP3.GaussSmallBridge.S_nat : ℝ) * P2MP3.GaussSmallBridge.bEx ω n| ≤ P2MP3.GaussSmallBridge.uSeq n ∧
      |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat (P2MP3.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP3.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP3.GaussSmallBridge.checkStrip P2MP3.GaussSmallBridge.S_nat P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.W6_HI_nat P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP3.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP3.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP3.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP3.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP3.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p3, onatAdd_zero_right_p3] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP3.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat v0r - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat v0i - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vtr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vti - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vt2r - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vt2i - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP3.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP3.GaussSmallBridge.E_SUM)
      (hok : (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) * (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) * (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vr + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat vi + P2MP3.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP3.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP3.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP3.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP3.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdr - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP3.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat vdi - (P2MP3.GaussSmallBridge.S_nat : ℝ) * (P2MP3.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP3.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP3.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP3.GaussSmallBridge.PAD_nat] using hokUd)


private theorem leaf_extract_p3
    {bt : P2MP3.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP3.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP3.GaussSmallBridge.checkFastDTree P2MP3.GaussSmallBridge.S_nat
      P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.PI0_DEN_nat
      P2MP3.GaussSmallBridge.W6_NUM_nat P2MP3.GaussSmallBridge.W6_HI_nat
      P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat
      P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP3.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP3.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP3.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP3.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP3.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP3.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP3.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP3.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP3.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP3.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP3.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP3.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP3.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP3.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP3.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP3.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP3.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP3.GaussSmallBridge.pi0R := by
    unfold P2MP3.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP3.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP3.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP3.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP3.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP3.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP3.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP3.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0r -
      P2MP3.GaussSmallBridge.PAD_nat
    let iLo := P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0i -
      P2MP3.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP3.GaussSmallBridge.PAD_nat ≤
          P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP3.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
          (P2MP3.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP3.GaussSmallBridge.PAD_nat ≤
          P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP3.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
          (P2MP3.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP3.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP3.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dvdr +
          P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
        (P2MP3.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP3.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP3.GaussSmallBridge.onatAbs P2MP3.GaussSmallBridge.Z_nat dvdi +
          P2MP3.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP3.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP3.GaussSmallBridge.abs_le_abs_add_err ((P2MP3.GaussSmallBridge.S_nat : ℝ) *
        (P2MP3.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP3.GaussSmallBridge.valZ P2MP3.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP3.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP3.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP3.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP3.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p3 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP3.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP3.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP3.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP3.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP3.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP3.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP3.GaussSmallBridge.S_nat + 1 + P2MP3.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP3.GaussSmallBridge.ERR0_nat + (40 * P2MP3.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p3, ← S_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p3, ← S_nat_eq_p1_p3, ← ERRD_nat_eq_p1_p3,
      ← ERR0_nat_eq_p1_p3] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p3, ← S_nat_eq_p1_p3, ← ERRD_nat_eq_p1_p3, ← ERR0_nat_eq_p1_p3, ← pi0R_eq_p1_p3] using hnum



private lemma onatMulDiv_zero_num_p4 (z u : Nat) (neg : Bool) (den : Nat) :
    P2MP4.GaussSmallBridge.onatMulDiv z u neg 0 den = z := by
  have hdiv : Nat.div 0 den = 0 := by
    rw [ndiv_eq, Nat.div_eq_zero_iff]
    omega
  unfold P2MP4.GaussSmallBridge.onatMulDiv
  split_ifs <;> simp [Nat.mul_zero, hdiv]

private lemma onatAdd_zero_right_p4 (z u : Nat) :
    P2MP4.GaussSmallBridge.onatAdd z u z = u := by
  unfold P2MP4.GaussSmallBridge.onatAdd
  exact Nat.add_sub_cancel u z

private theorem strip23_q_bounds_p4
    {bt : P2MP4.GaussSmallBridge.BTree} {ω : ℝ} {shD denLo : Nat}
    {v0r v0i vdr vdi vtr vti vt2r vt2i udMSum up udp uvt2 : Nat}
    (hω : |ω| ≤ 19)
    (hshape : P2MP4.GaussSmallBridge.checkBShape bt 0 96 = true)
    (hb : ∀ n < 96,
      |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat (P2MP4.GaussSmallBridge.btreeGet bt 0 96 n) - (P2MP4.GaussSmallBridge.S_nat : ℝ) * P2MP4.GaussSmallBridge.bEx ω n| ≤ P2MP4.GaussSmallBridge.uSeq n ∧
      |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat (P2MP4.GaussSmallBridge.btreeGet bt 0 96 n)| ≤ (P2MP4.GaussSmallBridge.S_nat : ℝ) * 3 ^ 22 + 20000 * 3 ^ 22)
    (hchk : P2MP4.GaussSmallBridge.checkStrip P2MP4.GaussSmallBridge.S_nat P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.W6_HI_nat P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat shD (shD * shD) denLo bt 23
      (.M v0r v0i vdr vdi vtr vti vt2r vt2i udMSum (.Q up udp uvt2)) = true) :
    let s₀ : ℂ := (1 / 2 : ℂ) + ((((-((23 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)
    ‖P2MP4.GaussSmallBridge.polyJ0 ω s₀‖ ≤ (up : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJt ω s₀‖ ≤ (udp : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJt2 ω s₀‖ ≤ (uvt2 : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) ∧
    ‖P2MP4.GaussSmallBridge.polyJdRaw ω s₀‖ ≤ (udMSum : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
  intro s₀
  simp only [P2MP4.GaussSmallBridge.checkStrip, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, ndiv_eq] at hchk
  obtain ⟨⟨ev0r, ev0i, evdr, evdi, evtr, evti, evt2r, evt2i⟩, hokUd, hqt⟩ := hchk
  -- hqt is P2MP4.GaussSmallBridge.checkQTree ... false 0 4 = true
  simp only [P2MP4.GaussSmallBridge.checkQTree, Bool.and_eq_true, Nat.ble_eq, Nat.pow_eq, Nat.mul_eq, Nat.add_eq,
    ndiv_eq, Nat.mul_zero, Nat.zero_mul, onatMulDiv_zero_num_p4, onatAdd_zero_right_p4] at hqt
  obtain ⟨_, hok1, hok2, hok3, _⟩ := hqt
  obtain ⟨s0r, s0i, sdr, sdi, str, sti, st2r, st2i⟩ :=
    P2MP4.GaussSmallBridge.all_strip_sums_sound hω hshape hb 23 16 (by norm_num)
  rw [← ev0r] at s0r; rw [← ev0i] at s0i; rw [← evdr] at sdr; rw [← evdi] at sdi
  rw [← evtr] at str; rw [← evti] at sti; rw [← evt2r] at st2r; rw [← evt2i] at st2i
  have s0r' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat v0r - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJ0 ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using s0r
  have s0i' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat v0i - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJ0 ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using s0i
  have sdr' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sdr
  have sdi' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sdi
  have str' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vtr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using str
  have sti' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vti - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using sti
  have st2r' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vt2r - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt2 ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using st2r
  have st2i' : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vt2i - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJt2 ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := by simpa [s₀] using st2i
  -- helper: bound S*complex from sum info and ok1/2/3
  have bound_of (c : ℂ) (vr vi : Nat) (u : Nat)
      (hv_r : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ P2MP4.GaussSmallBridge.E_SUM)
      (hv_i : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ P2MP4.GaussSmallBridge.E_SUM)
      (hok : (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) * (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) +
        (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) * (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ≤ u * u) :
      ‖c‖ ≤ (u : ℝ) / (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    have hre : |(P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re| ≤ (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) * c.re) (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vr)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im| ≤ (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) := by
      rw [Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) * c.im) (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vi)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have hnormS : ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) * c‖ ≤ (u : ℝ) := by
      refine norm_le_of_re_im_sq
        (w := ((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) * c)
        (ar := ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (ai := ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ))
        (u := (u : ℝ)) ?_ ?_ (Nat.cast_nonneg _) ?_
      · simpa [Complex.mul_re] using hre
      · simpa [Complex.mul_im] using him
      · have hok' : (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vr + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ^ 2 +
            (P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat vi + P2MP4.GaussSmallBridge.PAD_nat : ℕ) ^ 2 ≤ u ^ 2 := by
          simpa [sq] using hok
        exact_mod_cast hok'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at hnormS
    rw [le_div_iff₀ P2MP4.GaussSmallBridge.S_nat_pos]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bound_of (P2MP4.GaussSmallBridge.polyJ0 ω s₀) v0r v0i up s0r' s0i' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok1)
  · exact bound_of (P2MP4.GaussSmallBridge.polyJt ω s₀) vtr vti udp str' sti' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok2)
  · exact bound_of (P2MP4.GaussSmallBridge.polyJt2 ω s₀) vt2r vt2i uvt2 st2r' st2i' (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hok3)
  · have hre : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdr - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).re| ≤ P2MP4.GaussSmallBridge.E_SUM := sdr'
    have him : |P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat vdi - (P2MP4.GaussSmallBridge.S_nat : ℝ) * (P2MP4.GaussSmallBridge.polyJdRaw ω s₀).im| ≤ P2MP4.GaussSmallBridge.E_SUM := sdi' 
    exact bound_of (P2MP4.GaussSmallBridge.polyJdRaw ω s₀) vdr vdi udMSum hre him (by simpa [P2MP4.GaussSmallBridge.PAD_nat] using hokUd)


private theorem leaf_extract_p4
    {bt : P2MP4.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP4.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP4.GaussSmallBridge.checkFastDTree P2MP4.GaussSmallBridge.S_nat
      P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.PI0_DEN_nat
      P2MP4.GaussSmallBridge.W6_NUM_nat P2MP4.GaussSmallBridge.W6_HI_nat
      P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat
      P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat dNeg
      (P2MP4.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
        (P2MP4.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
          (P2MP4.GaussSmallBridge.QTree.Q up udp uvt2))) kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP4.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  set dNum := 2 * kAbs + 1
  set dq1 := qD + 1
  set shD := 2 ^ dq1
  have hshD_pos : 0 < shD := Nat.pos_of_ne_zero (pow_ne_zero dq1 (by norm_num))
  have hshDR_pos : (0 : ℝ) < (shD : ℝ) := Nat.cast_pos.mpr hshD_pos
  have hdNum_le : dNum ≤ shD := by dsimp [dNum, shD, dq1]; rw [pow_succ]; omega
  let δMid : ℝ := P2MP4.GaussSmallBridge.signB dNeg * ((2 * kAbs + 1 : ℕ) : ℝ) /
    ((2 ^ (qD + 1) : ℕ) : ℝ)
  let δRad : ℝ := 1 / ((2 ^ (qD + 1) : ℕ) : ℝ)
  have hδMid_abs : |δMid| ≤ 1 := by
    dsimp [δMid]
    rw [abs_div, abs_mul, P2MP4.GaussSmallBridge.abs_signB, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hshDR_pos]
    exact (div_le_one hshDR_pos).mpr (Nat.cast_le.mpr hdNum_le)
  unfold P2MP4.GaussSmallBridge.checkFastDTree at hchk
  rw [← P2MP4.GaussSmallBridge.PAD_nat_eq] at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, P2MP4.GaussSmallBridge.nat_div_def] at hchk
  obtain ⟨hB_and_den, hchk⟩ := ite_false_eq_true_loc hchk
  obtain ⟨hDen_checks, hchk⟩ := ite_false_eq_true_loc hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hB_and_den
  obtain ⟨hBTree, edv0r, edv0i, edvdr, edvdi⟩ := hB_and_den
  simp only [Bool.and_eq_true, Nat.ble_eq] at hDen_checks
  obtain ⟨hokL, hokUd, hsub_lt_l⟩ := hDen_checks
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hs17, hs19, hs21, hs23⟩ := hchk
  let denBase := P2MP4.GaussSmallBridge.PI0_DEN_nat * shD
  let numW := P2MP4.GaussSmallBridge.W6_NUM_nat * dNum
  have hdenBase_pos : 0 < denBase := Nat.mul_pos P2MP4.GaussSmallBridge.PI0_DEN_nat_pos hshD_pos
  have hPI0R_ne : (P2MP4.GaussSmallBridge.PI0_DEN_nat : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr P2MP4.GaussSmallBridge.PI0_DEN_nat_pos).ne'
  have hω_eq : P2MP4.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ) =
      6 * P2MP4.GaussSmallBridge.pi0R * δMid := by
    dsimp only [numW, denBase, δMid, shD, dq1, dNum]
    push_cast; rw [P2MP4.GaussSmallBridge.w6_num_eq_pi0]
    field_simp [hPI0R_ne, hshDR_pos.ne']
  have h6pi0_pos : (0 : ℝ) < 6 * P2MP4.GaussSmallBridge.pi0R := by
    unfold P2MP4.GaussSmallBridge.pi0R; norm_num
  have hω_le19 : |P2MP4.GaussSmallBridge.signB dNeg * (numW : ℝ) / (denBase : ℝ)| ≤ 19 := by
    rw [hω_eq]
    obtain ⟨_, _, _, h6⟩ := P2MP4.GaussSmallBridge.pi_approx_pi0R
    rw [abs_mul, abs_of_pos h6pi0_pos]
    linarith [mul_le_mul_of_nonneg_left hδMid_abs h6pi0_pos.le]
  obtain ⟨hshape, hb⟩ := P2MP4.GaussSmallBridge.checkBTree_sound hdenBase_pos hω_le19 hBTree
  rw [hω_eq] at hb
  let ω : ℝ := 6 * P2MP4.GaussSmallBridge.pi0R * δMid
  have hω : |ω| ≤ 19 := by dsimp [ω]; rwa [← hω_eq]
  obtain ⟨sd0r, sd0i, sddr, sddi, _, _, _, _⟩ :=
    P2MP4.GaussSmallBridge.all_strip_sums_sound hω hshape hb 1 1 (by norm_num)
  have hsm1_eq : ((1 / 2 : ℂ) + ((-((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - Complex.I := by
    norm_num; ring
  rw [hsm1_eq] at sd0r sd0i sddr sddi
  rw [← edv0r] at sd0r; rw [← edv0i] at sd0i
  rw [← edvdr] at sddr; rw [← edvdi] at sddi
  let sm1 : ℂ := (1 / 2 : ℂ) - Complex.I
  have hlDen_le : (lDen : ℝ) ≤ (P2MP4.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP4.GaussSmallBridge.polyJ0 ω sm1‖ := by
    let rLo := P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0r -
      P2MP4.GaussSmallBridge.PAD_nat
    let iLo := P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0i -
      P2MP4.GaussSmallBridge.PAD_nat
    have hr_ge : (rLo : ℝ) ≤
        |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1).re| := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hge : P2MP4.GaussSmallBridge.PAD_nat ≤
          P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0r
      · dsimp [rLo]; rw [Nat.cast_sub hge, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP4.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
          (P2MP4.GaussSmallBridge.polyJ0 ω sm1).re)
          (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dv0r)
        linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : rLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have hi_ge : (iLo : ℝ) ≤
        |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1).im| := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      by_cases hge : P2MP4.GaussSmallBridge.PAD_nat ≤
          P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dv0i
      · dsimp [iLo]; rw [Nat.cast_sub hge, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
        have := P2MP4.GaussSmallBridge.abs_ge_abs_sub_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
          (P2MP4.GaussSmallBridge.polyJ0 ω sm1).im)
          (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dv0i)
        linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
      · have h0 : iLo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hge)
        rw [h0, Nat.cast_zero]; exact abs_nonneg _
    have h1 : (lDen : ℝ) ≤
        ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJ0 ω sm1‖ := by
      refine norm_ge_of_re_im_sq
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr_ge hi_ge (Nat.cast_nonneg _) ?_
      have hsq : ((lDen * lDen : ℕ) : ℝ) ≤ ((rLo * rLo + iLo * iLo : ℕ) : ℝ) := by
        exact_mod_cast hokL
      push_cast at hsq; simpa [sq] using hsq
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at h1
  have hudDen_sum : (P2MP4.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP4.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
    have hre : |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJdRaw ω sm1).re| ≤
        ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dvdr +
          P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
        (P2MP4.GaussSmallBridge.polyJdRaw ω sm1).re)
        (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dvdr)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have him : |(((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
          P2MP4.GaussSmallBridge.polyJdRaw ω sm1).im| ≤
        ((P2MP4.GaussSmallBridge.onatAbs P2MP4.GaussSmallBridge.Z_nat dvdi +
          P2MP4.GaussSmallBridge.PAD_nat : ℕ) : ℝ) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Nat.cast_add, P2MP4.GaussSmallBridge.onatAbs_eq_abs]
      have := P2MP4.GaussSmallBridge.abs_le_abs_add_err ((P2MP4.GaussSmallBridge.S_nat : ℝ) *
        (P2MP4.GaussSmallBridge.polyJdRaw ω sm1).im)
        (P2MP4.GaussSmallBridge.valZ P2MP4.GaussSmallBridge.Z_nat dvdi)
      rw [abs_sub_comm] at this
      linarith [P2MP4.GaussSmallBridge.E_SUM_le_PAD]
    have h1 : ‖((P2MP4.GaussSmallBridge.S_nat : ℝ) : ℂ) *
        P2MP4.GaussSmallBridge.polyJdRaw ω sm1‖ ≤ (udDenSum : ℝ) := by
      refine norm_le_of_re_im_sq hre him (Nat.cast_nonneg _) ?_
      rw [sq, sq, sq]; exact_mod_cast hokUd
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg P2MP4.GaussSmallBridge.S_nat_pos.le] at h1
  -- extract strip bounds at s23
  have hstrip := strip23_q_bounds_p4 (bt := bt) (ω := ω) (shD := shD)
    (denLo := lDen - (((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))))
    (v0r := sv0r) (v0i := sv0i) (vdr := svdr) (vdi := svdi)
    (vtr := svtr) (vti := svti) (vt2r := svt2r) (vt2i := svt2i)
    (udMSum := sudMSum) (up := up) (udp := udp) (uvt2 := uvt2)
    hω hshape hb hs23
  obtain ⟨hup, hudp, huvt2, hudM⟩ := hstrip
  let s23 : ℂ := (1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I
  have hup' : ‖P2MP4.GaussSmallBridge.polyJ0 ω s23‖ ≤ (up : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hup using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudp' : ‖P2MP4.GaussSmallBridge.polyJt ω s23‖ ≤ (udp : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hudp using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have huvt2' : ‖P2MP4.GaussSmallBridge.polyJt2 ω s23‖ ≤ (uvt2 : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert huvt2 using 2 <;> dsimp [s23] <;> push_cast <;> ring
  have hudM' : ‖P2MP4.GaussSmallBridge.polyJdRaw ω s23‖ ≤ (sudMSum : ℝ) /
      (P2MP4.GaussSmallBridge.S_nat : ℝ) := by
    convert hudM using 2 <;> dsimp [s23] <;> push_cast <;> ring
  let subDen : ℕ := ((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum /
      P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
    (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))
  let denLo : ℕ := lDen - subDen
  have hsub_le_l : subDen ≤ lDen := by
    dsimp [subDen, shD, dq1] at hsub_lt_l ⊢
    omega
  have hdenLo : denLo + (((P2MP4.GaussSmallBridge.W6_HI_nat * udDenSum / P2MP4.GaussSmallBridge.S_nat + 1 + P2MP4.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP4.GaussSmallBridge.ERR0_nat + (40 * P2MP4.GaussSmallBridge.S_nat / (shD * shD) + 1))) = lDen := by
    dsimp [denLo, subDen]
    have := Nat.sub_add_cancel hsub_le_l
    omega
  -- convert pk bounds and loophole data to P2MP1 form for leaf_core_p1
  have hup_p1 : ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (up : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJ0_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hup'
  have hudp_p1 : ‖P2MP1.GaussSmallBridge.polyJt (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (udp : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudp'
  have huvt2_p1 : ‖P2MP1.GaussSmallBridge.polyJt2 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (uvt2 : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJt2_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using huvt2'
  have hudM_p1 : ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
      ((1 / 2 : ℂ) + ((-(23 / 16) : ℝ) : ℂ) * Complex.I)‖ ≤ (sudMSum : ℝ) /
      (P2MP1.GaussSmallBridge.S_nat : ℝ) := by
    simpa [ω, s23, ← polyJdRaw_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudM'
  have hlDen_p1 : (lDen : ℝ) ≤ (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJ0 (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ := by
    simpa [ω, sm1, ← polyJ0_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hlDen_le
  have hudDen_p1 : (P2MP1.GaussSmallBridge.S_nat : ℝ) *
      ‖P2MP1.GaussSmallBridge.polyJdRaw (6 * P2MP1.GaussSmallBridge.pi0R * δMid)
        ((1 / 2 : ℂ) - Complex.I)‖ ≤ (udDenSum : ℝ) := by
    simpa [ω, sm1, ← polyJdRaw_eq_p1_p4, ← S_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hudDen_sum
  have hdenLo_p1 : denLo + (((P2MP1.GaussSmallBridge.W6_HI_nat * udDenSum /
        P2MP1.GaussSmallBridge.S_nat + 1 + P2MP1.GaussSmallBridge.ERRD_nat) / shD + 1) +
      (P2MP1.GaussSmallBridge.ERR0_nat + (40 * P2MP1.GaussSmallBridge.S_nat /
        (shD * shD) + 1))) = lDen := by
    simpa [← W6_HI_nat_eq_p1_p4, ← S_nat_eq_p1_p4, ← ERRD_nat_eq_p1_p4,
      ← ERR0_nat_eq_p1_p4] using hdenLo
  let hδ : ℝ := δ - δMid
  have hhδ : |hδ| ≤ 1 / (shD : ℝ) := by
    simpa [hδ, δMid, δRad, shD, dq1, dNum] using hδbox
  have hδeq : δMid + hδ = δ := by dsimp [hδ]; ring
  rw [← hδeq]
  refine leaf_core_p1 δMid hδ hδMid_abs shD hshD_pos hhδ
    up udp uvt2 sudMSum lDen udDenSum denLo hup_p1 hudp_p1 huvt2_p1 hudM_p1
    hlDen_p1 hudDen_p1 hdenLo_p1 ?_ h1lo h1hi h2lo h2hi
  simpa [shD, dq1, denLo, subDen, ← W6_HI_nat_eq_p1_p4, ← S_nat_eq_p1_p4, ← ERRD_nat_eq_p1_p4, ← ERR0_nat_eq_p1_p4, ← pi0R_eq_p1_p4] using hnum





private theorem cfast_split_p1
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP1.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP1.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP1.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP1.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h

private theorem leaf_extract_dt_p1
    {bt : P2MP1.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP1.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP1.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP1.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP1.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP1.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP1.GaussSmallBridge.checkFastDTree P2MP1.GaussSmallBridge.S_nat
      P2MP1.GaussSmallBridge.Z_nat P2MP1.GaussSmallBridge.PI0_DEN_nat
      P2MP1.GaussSmallBridge.W6_NUM_nat P2MP1.GaussSmallBridge.W6_HI_nat
      P2MP1.GaussSmallBridge.ERR0_nat P2MP1.GaussSmallBridge.ERRD_nat
      P2MP1.GaussSmallBridge.ERRT_nat P2MP1.GaussSmallBridge.ERRT2_nat dNeg dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP1.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p1 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

private theorem cfast_split_p2
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP2.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP2.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP2.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP2.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


private theorem cfast_split_p3
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP3.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP3.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP3.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP3.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


private theorem cfast_split_p4
    {s z pi0Den w6Num w6Hi err0I errDI errTI errT2I : Nat} {dNeg : Bool}
    {l r : P2MP4.GaussSmallBridge.FastDTree} {k q : Nat}
    (h : P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
          dNeg (P2MP4.GaussSmallBridge.FastDTree.dsplit l r) k q = true) :
    P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg l (2 * k) (q + 1) = true ∧
    P2MP4.GaussSmallBridge.checkFastDTree s z pi0Den w6Num w6Hi err0I errDI errTI errT2I
        dNeg r (2 * k + 1) (q + 1) = true := by
  simp only [P2MP4.GaussSmallBridge.checkFastDTree, Bool.and_eq_true] at h
  exact h


private theorem leaf_extract_dt_p2
    {bt : P2MP2.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP2.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP2.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP2.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP2.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP2.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP2.GaussSmallBridge.checkFastDTree P2MP2.GaussSmallBridge.S_nat
      P2MP2.GaussSmallBridge.Z_nat P2MP2.GaussSmallBridge.PI0_DEN_nat
      P2MP2.GaussSmallBridge.W6_NUM_nat P2MP2.GaussSmallBridge.W6_HI_nat
      P2MP2.GaussSmallBridge.ERR0_nat P2MP2.GaussSmallBridge.ERRD_nat
      P2MP2.GaussSmallBridge.ERRT_nat P2MP2.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP2.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p2 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

private theorem leaf_extract_dt_p3
    {bt : P2MP3.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP3.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP3.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP3.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP3.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP3.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP3.GaussSmallBridge.checkFastDTree P2MP3.GaussSmallBridge.S_nat
      P2MP3.GaussSmallBridge.Z_nat P2MP3.GaussSmallBridge.PI0_DEN_nat
      P2MP3.GaussSmallBridge.W6_NUM_nat P2MP3.GaussSmallBridge.W6_HI_nat
      P2MP3.GaussSmallBridge.ERR0_nat P2MP3.GaussSmallBridge.ERRD_nat
      P2MP3.GaussSmallBridge.ERRT_nat P2MP3.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP3.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p3 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi

private theorem leaf_extract_dt_p4
    {bt : P2MP4.GaussSmallBridge.BTree}
    {dv0r dv0i dvdr dvdi lDen udDenSum : ℕ}
    {s17 s19 s21 : P2MP4.GaussSmallBridge.StripCert}
    {sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum up udp uvt2 : ℕ}
    {kAbs qD : ℕ} {dNeg : Bool}
    (dt : P2MP4.GaussSmallBridge.FastDTree)
    (hdt : dt = P2MP4.GaussSmallBridge.FastDTree.dleaf bt dv0r dv0i dvdr dvdi lDen udDenSum s17 s19 s21
      (P2MP4.GaussSmallBridge.StripCert.M sv0r sv0i svdr svdi svtr svti svt2r svt2i sudMSum
        (P2MP4.GaussSmallBridge.QTree.Q up udp uvt2)))
    (hk_inv : kAbs < 2 ^ qD)
    (hchk : P2MP4.GaussSmallBridge.checkFastDTree P2MP4.GaussSmallBridge.S_nat
      P2MP4.GaussSmallBridge.Z_nat P2MP4.GaussSmallBridge.PI0_DEN_nat
      P2MP4.GaussSmallBridge.W6_NUM_nat P2MP4.GaussSmallBridge.W6_HI_nat
      P2MP4.GaussSmallBridge.ERR0_nat P2MP4.GaussSmallBridge.ERRD_nat
      P2MP4.GaussSmallBridge.ERRT_nat P2MP4.GaussSmallBridge.ERRT2_nat dNeg
      dt kAbs qD = true)
    (hnum : let shD : ℕ := 2 ^ (qD + 1)
            let subDen : ℕ := ((W6_HI_nat * udDenSum / S_nat + 1 + ERRD_nat) / shD + 1) +
              (ERR0_nat + (40 * S_nat / (shD * shD) + 1))
            let denLo : ℕ := lDen - subDen
            (((udp : ℝ) / (S_nat : ℝ)) + 1 / 20000 +
              (1 / 8) * (((uvt2 : ℝ) / (S_nat : ℝ)) + 1 / 10000) +
              3 / 16 + 9 / (shD : ℝ) +
              2 * (((up : ℝ) / (S_nat : ℝ)) + (1 / 16) * ((udp : ℝ) / (S_nat : ℝ)) +
                (1 / 256) * ((uvt2 : ℝ) / (S_nat : ℝ)) +
                (242 / 10000000 + (1 / (shD : ℝ)) *
                    (19 * ((sudMSum : ℝ) / (S_nat : ℝ)) + 1 / 6000) +
                  40 / (shD : ℝ) ^ 2 + 1 / 320000 + 1 / 2560000 +
                  10 / (16 * (shD : ℝ)) + 1 / 256)) +
              1 / 6 ≤ 24 * ((denLo : ℝ) / (S_nat : ℝ))))
    (δ : ℝ)
    (hδbox : |δ - P2MP4.GaussSmallBridge.signB dNeg *
        ((2 * kAbs + 1 : ℕ) : ℝ) / ((2 ^ (qD + 1) : ℕ) : ℝ)| ≤
      1 / ((2 ^ (qD + 1) : ℕ) : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| *
        ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  cases hdt
  exact leaf_extract_p4 hk_inv hchk hnum δ hδbox h1lo h1hi h2lo h2hi


private theorem tree_vals_p1_clll (δ : ℝ)
    (hbox : |δ - (-49/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-49/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-97/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-99/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_cllr (δ : ℝ)
    (hbox : |δ - (-51/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-51/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-101/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-103/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_clrl (δ : ℝ)
    (hbox : |δ - (-53/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-53/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-105/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-107/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_clrr (δ : ℝ)
    (hbox : |δ - (-55/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-55/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-109/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-111/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_crll (δ : ℝ)
    (hbox : |δ - (-57/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-57/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-113/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-115/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_crlr (δ : ℝ)
    (hbox : |δ - (-59/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-59/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-117/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-119/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_crrl (δ : ℝ)
    (hbox : |δ - (-61/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-61/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-121/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-123/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1_crrr (δ : ℝ)
    (hbox : |δ - (-63/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-63/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-125/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-127/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_nok_24")
        let rootT := mkConst (← findS ".P2MP1.GaussSmallBridge.cneg_node_24")
        let splitNm := ``cfast_split_p1
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p1
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p1 (δ : ℝ)
    (hbox : |δ - (-7/8 : ℝ)| ≤ (1/8 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-7/8 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-13/16 : ℝ) ≤ δ
    · by_cases hsplit_2 : (-25/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-49/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_clll δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-51/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_cllr δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-27/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-53/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_clrl δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-55/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_clrr δ hbox_child h1lo h1hi h2lo h2hi
  · by_cases hsplit_1 : (-15/16 : ℝ) ≤ δ
    · by_cases hsplit_2 : (-29/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-57/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_crll δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-59/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_crlr δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-31/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-61/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_crrl δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-63/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p1_crrr δ hbox_child h1lo h1hi h2lo h2hi

private theorem tree_vals_p2_clll (δ : ℝ)
    (hbox : |δ - (-33/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-33/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-65/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-67/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_cllr (δ : ℝ)
    (hbox : |δ - (-35/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-35/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-69/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-71/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_clrl (δ : ℝ)
    (hbox : |δ - (-37/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-37/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-73/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-75/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_clrr (δ : ℝ)
    (hbox : |δ - (-39/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-39/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-77/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-79/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_crll (δ : ℝ)
    (hbox : |δ - (-41/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-41/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-81/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-83/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_crlr (δ : ℝ)
    (hbox : |δ - (-43/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-43/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-85/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-87/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_crrl (δ : ℝ)
    (hbox : |δ - (-45/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-45/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-89/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-91/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2_crrr (δ : ℝ)
    (hbox : |δ - (-47/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-47/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-93/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-95/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_nok_17")
        let rootT := mkConst (← findS ".P2MP2.GaussSmallBridge.cneg_node_17")
        let splitNm := ``cfast_split_p2
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p2
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p2 (δ : ℝ)
    (hbox : |δ - (-5/8 : ℝ)| ≤ (1/8 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP2.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-5/8 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-9/16 : ℝ) ≤ δ
    · by_cases hsplit_2 : (-17/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-33/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_clll δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-35/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_cllr δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-19/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-37/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_clrl δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-39/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_clrr δ hbox_child h1lo h1hi h2lo h2hi
  · by_cases hsplit_1 : (-11/16 : ℝ) ≤ δ
    · by_cases hsplit_2 : (-21/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-41/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_crll δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-43/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_crlr δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-23/32 : ℝ) ≤ δ
      · have hbox_child : |δ - (-45/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_crrl δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-47/64 : ℝ)| ≤ (1/64 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p2_crrr δ hbox_child h1lo h1hi h2lo h2hi

private theorem tree_vals_p3_cll (δ : ℝ)
    (hbox : |δ - (-1/16 : ℝ)| ≤ (1/16 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-1/16 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-1/32 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-3/32 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_clrl (δ : ℝ)
    (hbox : |δ - (-5/32 : ℝ)| ≤ (1/32 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-5/32 : ℝ) ≤ δ
  · run_tac do
      let env ← getEnv
      let findS (suf : String) : MetaM Name := do
        let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
        | throwError "missing {suf}"
        pure nm
      let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
      let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
      let splitNm := ``cfast_split_p3
      let mut hcur := rootH
      let mut tcur := rootT
      for ch in "LRLL".toList do
        let te ← whnf tcur
        let (_, args) := te.getAppFnArgs
        let l := args[0]!; let r := args[1]!
        let p ← mkAppM splitNm #[hcur]
        let lproof ← mkAppM ``And.left #[p]
        let rproof ← mkAppM ``And.right #[p]
        if ch == 'L' then
          hcur := lproof; tcur := l
        else
          hcur := rproof; tcur := r
      let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
      let g ← getMainGoal
      let gs ← g.apply c
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        if ts.contains "checkFastDTree" then
          let (_, ea) := ty.getAppFnArgs
          let (_, ca) := (ea[1]!).getAppFnArgs
          let (_, ha) := (← inferType hcur).getAppFnArgs
          let (_, hca) := (ha[1]!).getAppFnArgs
          for i in [9, 10, 11, 12] do
            unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
          h.assign hcur
        else if ts.contains "FastDTree.dleaf" then
          let (_, ea) := ty.getAppFnArgs
          withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
          h.assign (← mkEqRefl ea[1]!)
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        let tac ← if ts.contains "20000" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
        else if ts.contains "signB" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
          else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
        let (gs2, _) ← Lean.Elab.runTactic h tac
        unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-11/64 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_clrr (δ : ℝ)
    (hbox : |δ - (-7/32 : ℝ)| ≤ (1/32 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-7/32 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-13/64 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-15/64 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crll (δ : ℝ)
    (hbox : |δ - (-9/32 : ℝ)| ≤ (1/32 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-9/32 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-17/64 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-19/64 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crlrl (δ : ℝ)
    (hbox : |δ - (-21/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-21/64 : ℝ) ≤ δ
  · run_tac do
      let env ← getEnv
      let findS (suf : String) : MetaM Name := do
        let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
        | throwError "missing {suf}"
        pure nm
      let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
      let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
      let splitNm := ``cfast_split_p3
      let mut hcur := rootH
      let mut tcur := rootT
      for ch in "RLRLL".toList do
        let te ← whnf tcur
        let (_, args) := te.getAppFnArgs
        let l := args[0]!; let r := args[1]!
        let p ← mkAppM splitNm #[hcur]
        let lproof ← mkAppM ``And.left #[p]
        let rproof ← mkAppM ``And.right #[p]
        if ch == 'L' then
          hcur := lproof; tcur := l
        else
          hcur := rproof; tcur := r
      let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
      let g ← getMainGoal
      let gs ← g.apply c
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        if ts.contains "checkFastDTree" then
          let (_, ea) := ty.getAppFnArgs
          let (_, ca) := (ea[1]!).getAppFnArgs
          let (_, ha) := (← inferType hcur).getAppFnArgs
          let (_, hca) := (ha[1]!).getAppFnArgs
          for i in [9, 10, 11, 12] do
            unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
          h.assign hcur
        else if ts.contains "FastDTree.dleaf" then
          let (_, ea) := ty.getAppFnArgs
          withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
          h.assign (← mkEqRefl ea[1]!)
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        let tac ← if ts.contains "20000" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
        else if ts.contains "signB" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
          else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
        let (gs2, _) ← Lean.Elab.runTactic h tac
        unless gs2.isEmpty do throwError "unresolved"
  · run_tac do
      let env ← getEnv
      let findS (suf : String) : MetaM Name := do
        let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
        | throwError "missing {suf}"
        pure nm
      let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
      let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
      let splitNm := ``cfast_split_p3
      let mut hcur := rootH
      let mut tcur := rootT
      for ch in "RLRLR".toList do
        let te ← whnf tcur
        let (_, args) := te.getAppFnArgs
        let l := args[0]!; let r := args[1]!
        let p ← mkAppM splitNm #[hcur]
        let lproof ← mkAppM ``And.left #[p]
        let rproof ← mkAppM ``And.right #[p]
        if ch == 'L' then
          hcur := lproof; tcur := l
        else
          hcur := rproof; tcur := r
      let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
      let g ← getMainGoal
      let gs ← g.apply c
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        if ts.contains "checkFastDTree" then
          let (_, ea) := ty.getAppFnArgs
          let (_, ca) := (ea[1]!).getAppFnArgs
          let (_, ha) := (← inferType hcur).getAppFnArgs
          let (_, hca) := (ha[1]!).getAppFnArgs
          for i in [9, 10, 11, 12] do
            unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
          h.assign hcur
        else if ts.contains "FastDTree.dleaf" then
          let (_, ea) := ty.getAppFnArgs
          withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
          h.assign (← mkEqRefl ea[1]!)
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        let tac ← if ts.contains "20000" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
        else if ts.contains "signB" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
          else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
        let (gs2, _) ← Lean.Elab.runTactic h tac
        unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crlrr (δ : ℝ)
    (hbox : |δ - (-23/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-23/64 : ℝ) ≤ δ
  · run_tac do
      let env ← getEnv
      let findS (suf : String) : MetaM Name := do
        let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
        | throwError "missing {suf}"
        pure nm
      let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
      let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
      let splitNm := ``cfast_split_p3
      let mut hcur := rootH
      let mut tcur := rootT
      for ch in "RLRRL".toList do
        let te ← whnf tcur
        let (_, args) := te.getAppFnArgs
        let l := args[0]!; let r := args[1]!
        let p ← mkAppM splitNm #[hcur]
        let lproof ← mkAppM ``And.left #[p]
        let rproof ← mkAppM ``And.right #[p]
        if ch == 'L' then
          hcur := lproof; tcur := l
        else
          hcur := rproof; tcur := r
      let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
      let g ← getMainGoal
      let gs ← g.apply c
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        if ts.contains "checkFastDTree" then
          let (_, ea) := ty.getAppFnArgs
          let (_, ca) := (ea[1]!).getAppFnArgs
          let (_, ha) := (← inferType hcur).getAppFnArgs
          let (_, hca) := (ha[1]!).getAppFnArgs
          for i in [9, 10, 11, 12] do
            unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
          h.assign hcur
        else if ts.contains "FastDTree.dleaf" then
          let (_, ea) := ty.getAppFnArgs
          withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
          h.assign (← mkEqRefl ea[1]!)
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        let tac ← if ts.contains "20000" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
        else if ts.contains "signB" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
          else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
        let (gs2, _) ← Lean.Elab.runTactic h tac
        unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-47/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crrll (δ : ℝ)
    (hbox : |δ - (-25/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-25/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-49/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-51/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crrlr (δ : ℝ)
    (hbox : |δ - (-27/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-27/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-53/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-55/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crrrl (δ : ℝ)
    (hbox : |δ - (-29/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-29/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-57/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-59/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3_crrrr (δ : ℝ)
    (hbox : |δ - (-31/64 : ℝ)| ≤ (1/64 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-31/64 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-61/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : (-63/128 : ℝ) ≤ δ
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_nok_10")
        let rootT := mkConst (← findS ".P2MP3.GaussSmallBridge.cneg_node_10")
        let splitNm := ``cfast_split_p3
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p3
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p3 (δ : ℝ)
    (hbox : |δ - (-1/4 : ℝ)| ≤ (1/4 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP3.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : (-1/4 : ℝ) ≤ δ
  · by_cases hsplit_1 : (-1/8 : ℝ) ≤ δ
    · have hbox_child : |δ - (-1/16 : ℝ)| ≤ (1/16 : ℝ) := by
        rcases abs_le.mp hbox with ⟨hb1, hb2⟩
        try simp only [not_le] at *
        rw [abs_le]
        constructor <;> linarith
      exact tree_vals_p3_cll δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-3/16 : ℝ) ≤ δ
      · have hbox_child : |δ - (-5/32 : ℝ)| ≤ (1/32 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p3_clrl δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (-7/32 : ℝ)| ≤ (1/32 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p3_clrr δ hbox_child h1lo h1hi h2lo h2hi
  · by_cases hsplit_1 : (-3/8 : ℝ) ≤ δ
    · by_cases hsplit_2 : (-5/16 : ℝ) ≤ δ
      · have hbox_child : |δ - (-9/32 : ℝ)| ≤ (1/32 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p3_crll δ hbox_child h1lo h1hi h2lo h2hi
      · by_cases hsplit_3 : (-11/32 : ℝ) ≤ δ
        · have hbox_child : |δ - (-21/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crlrl δ hbox_child h1lo h1hi h2lo h2hi
        · have hbox_child : |δ - (-23/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crlrr δ hbox_child h1lo h1hi h2lo h2hi
    · by_cases hsplit_2 : (-7/16 : ℝ) ≤ δ
      · by_cases hsplit_3 : (-13/32 : ℝ) ≤ δ
        · have hbox_child : |δ - (-25/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crrll δ hbox_child h1lo h1hi h2lo h2hi
        · have hbox_child : |δ - (-27/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crrlr δ hbox_child h1lo h1hi h2lo h2hi
      · by_cases hsplit_3 : (-15/32 : ℝ) ≤ δ
        · have hbox_child : |δ - (-29/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crrrl δ hbox_child h1lo h1hi h2lo h2hi
        · have hbox_child : |δ - (-31/64 : ℝ)| ≤ (1/64 : ℝ) := by
            rcases abs_le.mp hbox with ⟨hb1, hb2⟩
            try simp only [not_le] at *
            rw [abs_le]
            constructor <;> linarith
          exact tree_vals_p3_crrrr δ hbox_child h1lo h1hi h2lo h2hi

private theorem tree_vals_p4_clll (δ : ℝ)
    (hbox : |δ - (1/16 : ℝ)| ≤ (1/16 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (1/16 : ℝ)
  · by_cases hsplit_1 : δ ≤ (1/32 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : δ ≤ (3/32 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p4_cllr (δ : ℝ)
    (hbox : |δ - (3/16 : ℝ)| ≤ (1/16 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (3/16 : ℝ)
  · by_cases hsplit_1 : δ ≤ (5/32 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LLRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · run_tac do
      let env ← getEnv
      let findS (suf : String) : MetaM Name := do
        let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
        | throwError "missing {suf}"
        pure nm
      let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
      let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
      let splitNm := ``cfast_split_p4
      let mut hcur := rootH
      let mut tcur := rootT
      for ch in "LLRR".toList do
        let te ← whnf tcur
        let (_, args) := te.getAppFnArgs
        let l := args[0]!; let r := args[1]!
        let p ← mkAppM splitNm #[hcur]
        let lproof ← mkAppM ``And.left #[p]
        let rproof ← mkAppM ``And.right #[p]
        if ch == 'L' then
          hcur := lproof; tcur := l
        else
          hcur := rproof; tcur := r
      let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
      let g ← getMainGoal
      let gs ← g.apply c
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        if ts.contains "checkFastDTree" then
          let (_, ea) := ty.getAppFnArgs
          let (_, ca) := (ea[1]!).getAppFnArgs
          let (_, ha) := (← inferType hcur).getAppFnArgs
          let (_, hca) := (ha[1]!).getAppFnArgs
          for i in [9, 10, 11, 12] do
            unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
          h.assign hcur
        else if ts.contains "FastDTree.dleaf" then
          let (_, ea) := ty.getAppFnArgs
          withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
          h.assign (← mkEqRefl ea[1]!)
      for h in gs do
        if ← h.isAssigned then continue
        let ty ← instantiateMVars (← h.getType)
        let ts := toString ty
        let tac ← if ts.contains "20000" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
        else if ts.contains "signB" then
          pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
          else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
        let (gs2, _) ← Lean.Elab.runTactic h tac
        unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p4_clr (δ : ℝ)
    (hbox : |δ - (3/8 : ℝ)| ≤ (1/8 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (3/8 : ℝ)
  · by_cases hsplit_1 : δ ≤ (5/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : δ ≤ (7/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "LRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p4_crl (δ : ℝ)
    (hbox : |δ - (5/8 : ℝ)| ≤ (1/8 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (5/8 : ℝ)
  · by_cases hsplit_1 : δ ≤ (9/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : δ ≤ (11/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RLRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p4_crr (δ : ℝ)
    (hbox : |δ - (7/8 : ℝ)| ≤ (1/8 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (7/8 : ℝ)
  · by_cases hsplit_1 : δ ≤ (13/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRLR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
  · by_cases hsplit_1 : δ ≤ (15/16 : ℝ)
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRL".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"
    · run_tac do
        let env ← getEnv
        let findS (suf : String) : MetaM Name := do
          let some nm := env.constants.map₁.toList.find? (fun (n, _) => (toString n).endsWith suf) |>.map (fun (n, _) => n)
          | throwError "missing {suf}"
          pure nm
        let rootH := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_nok_31")
        let rootT := mkConst (← findS ".P2MP4.GaussSmallBridge.cpos_node_31")
        let splitNm := ``cfast_split_p4
        let mut hcur := rootH
        let mut tcur := rootT
        for ch in "RRRR".toList do
          let te ← whnf tcur
          let (_, args) := te.getAppFnArgs
          let l := args[0]!; let r := args[1]!
          let p ← mkAppM splitNm #[hcur]
          let lproof ← mkAppM ``And.left #[p]
          let rproof ← mkAppM ``And.right #[p]
          if ch == 'L' then
            hcur := lproof; tcur := l
          else
            hcur := rproof; tcur := r
        let c ← mkConstWithFreshMVarLevels ``leaf_extract_dt_p4
        let g ← getMainGoal
        let gs ← g.apply c
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          if ts.contains "checkFastDTree" then
            let (_, ea) := ty.getAppFnArgs
            let (_, ca) := (ea[1]!).getAppFnArgs
            let (_, ha) := (← inferType hcur).getAppFnArgs
            let (_, hca) := (ha[1]!).getAppFnArgs
            for i in [9, 10, 11, 12] do
              unless ← withTransparency .all <| isDefEq ca[i]! hca[i]! do throwError "arg"
            h.assign hcur
          else if ts.contains "FastDTree.dleaf" then
            let (_, ea) := ty.getAppFnArgs
            withTransparency .all do unless ← isDefEq ea[1]! ea[2]! do throwError "eq"
            h.assign (← mkEqRefl ea[1]!)
        for h in gs do
          if ← h.isAssigned then continue
          let ty ← instantiateMVars (← h.getType)
          let ts := toString ty
          let tac ← if ts.contains "20000" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.S_nat_eq, P2MP1.GaussSmallBridge.W6_HI_nat_eq, P2MP1.GaussSmallBridge.ERRD_nat_eq, P2MP1.GaussSmallBridge.ERR0_nat_eq]; norm_num)))
          else if ts.contains "signB" then
            pure (← `(tactic| (simp only [P2MP1.GaussSmallBridge.signB, P2MP2.GaussSmallBridge.signB, P2MP3.GaussSmallBridge.signB, P2MP4.GaussSmallBridge.signB, not_le] at *; rw [abs_le]; constructor <;> (norm_num at *; linarith))))
            else pure (← `(tactic| first | assumption | norm_num | (norm_num; linarith) | linarith | omega))
          let (gs2, _) ← Lean.Elab.runTactic h tac
          unless gs2.isEmpty do throwError "unresolved"

private theorem tree_vals_p4 (δ : ℝ)
    (hbox : |δ - (1/2 : ℝ)| ≤ (1/2 : ℝ))
    {t1 t2 : ℝ} (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP4.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  obtain ⟨hbox_lo, hbox_hi⟩ := abs_le.mp hbox
  by_cases hsplit_0 : δ ≤ (1/2 : ℝ)
  · by_cases hsplit_1 : δ ≤ (1/4 : ℝ)
    · by_cases hsplit_2 : δ ≤ (1/8 : ℝ)
      · have hbox_child : |δ - (1/16 : ℝ)| ≤ (1/16 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p4_clll δ hbox_child h1lo h1hi h2lo h2hi
      · have hbox_child : |δ - (3/16 : ℝ)| ≤ (1/16 : ℝ) := by
          rcases abs_le.mp hbox with ⟨hb1, hb2⟩
          try simp only [not_le] at *
          rw [abs_le]
          constructor <;> linarith
        exact tree_vals_p4_cllr δ hbox_child h1lo h1hi h2lo h2hi
    · have hbox_child : |δ - (3/8 : ℝ)| ≤ (1/8 : ℝ) := by
        rcases abs_le.mp hbox with ⟨hb1, hb2⟩
        try simp only [not_le] at *
        rw [abs_le]
        constructor <;> linarith
      exact tree_vals_p4_clr δ hbox_child h1lo h1hi h2lo h2hi
  · by_cases hsplit_1 : δ ≤ (3/4 : ℝ)
    · have hbox_child : |δ - (5/8 : ℝ)| ≤ (1/8 : ℝ) := by
        rcases abs_le.mp hbox with ⟨hb1, hb2⟩
        try simp only [not_le] at *
        rw [abs_le]
        constructor <;> linarith
      exact tree_vals_p4_crl δ hbox_child h1lo h1hi h2lo h2hi
    · have hbox_child : |δ - (7/8 : ℝ)| ≤ (1/8 : ℝ) := by
        rcases abs_le.mp hbox with ⟨hb1, hb2⟩
        try simp only [not_le] at *
        rw [abs_le]
        constructor <;> linarith
      exact tree_vals_p4_crr δ hbox_child h1lo h1hi h2lo h2hi


private theorem small_delta_vals_p1 (δ : ℝ) (hδ : |δ| ≤ 1) {t1 t2 : ℝ}
    (h1lo : -(67 / 48) ≤ t1) (h1hi : t1 ≤ -(11 / 8))
    (h2lo : -(67 / 48) ≤ t2) (h2hi : t2 ≤ -(11 / 8)) :
    ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) -
        P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I)‖ ≤
      24 * |t1 - t2| * ‖P2MP1.GaussSmallBridge.mellinVal δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hd := abs_le.mp hδ
  rcases le_total δ (-(3 / 4)) with h1 | h1
  · apply tree_vals_p1 δ ?_ h1lo h1hi h2lo h2hi
    rw [abs_le]; constructor <;> linarith [hd.1, hd.2, h1]
  · rcases le_total δ (-(1 / 2)) with h2 | h2
    · apply tree_vals_p2 δ ?_ h1lo h1hi h2lo h2hi
      rw [abs_le]; constructor <;> linarith [h1, h2]
    · rcases le_total δ 0 with h3 | h3
      · apply tree_vals_p3 δ ?_ h1lo h1hi h2lo h2hi
        rw [abs_le]; constructor <;> linarith [h2, h3]
      · apply tree_vals_p4 δ ?_ h1lo h1hi h2lo h2hi
        rw [abs_le]; constructor <;> linarith [h3, hd.2]


end TestSD

private lemma p1_mellinVal_eq_gaussianMellin (δ : ℝ) (s : ℂ) :
    P2MP1.GaussSmallBridge.mellinVal δ s = gaussianMellin δ s := by
  simp only [P2MP1.GaussSmallBridge.mellinVal, gaussianMellin, e]

end SmallDeltaAux

/-- LEAF: value comparison at the midpoint of the window, P0014 page 43, proof of display 4.43, the
size of F_delta at the ordinate minus one hundred thirty three ninety sixths against its size at
ordinate minus one. HARD: a real analytic comparison of two values of the Mellin integral, uniform
in the smoothing parameter. The norm of F_delta at real part one half and ordinate minus one hundred
thirty three ninety sixths is at most three halves of its norm at ordinate minus one. -/
theorem negative_bottom_gaussian_lower_window_mid_high_value (δ : ℝ) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-(133 / 96) : ℝ) : ℂ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_total |δ| 1 with hδ | hδ
  · have h1 := GaussianMellinBound.small_delta δ hδ (t := (-(133 / 96) : ℝ))
      (by norm_num) (by norm_num)
    simpa only [gaussianMellin, e] using h1
  · have h1 := GaussianMellinBound.large_delta δ hδ (t := (-(133 / 96) : ℝ))
      (by norm_num) (by norm_num)
    simpa only [gaussianMellin, e] using h1

/-- LEAF: ordinate regularity of the norm of F_delta on the window, P0014 page 43, proof of display
4.43, the variation of F_delta between nearby ordinates of the critical line. HARD: a bound for the
derivative in the ordinate of the norm of the Mellin integral, through the logarithmic derivative,
relative to the reference norm and uniform in the smoothing parameter. For two ordinates between
minus sixty seven forty eighths and minus eleven eighths the norms of F_delta at real part one half
differ by at most twenty four times the distance of the ordinates times the norm at ordinate minus
one. -/
theorem negative_bottom_gaussian_lower_window_mid_high_lipschitz (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_total |δ| 1 with hδ | hδ
  · have hval := TestSD.small_delta_vals_p1 δ hδ h₁lo h₁hi h₂lo h₂hi
    have hval' : ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ ≤
        24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      simpa only [p1_mellinVal_eq_gaussianMellin] using hval
    exact (abs_norm_sub_norm_le _ _).trans hval'
  · simpa only [gaussianMellin, e, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul,
      sub_eq_add_neg] using d431_large_delta_step hδ h₁lo h₁hi h₂lo h₂hi

/-- The statement of `negative_bottom_gaussian_lower_window_mid_high`, assembled from the midpoint
value comparison and the Lipschitz bound of the norm: the ordinate is within one ninety sixth of the
midpoint, so the bound is three halves plus one quarter times the reference norm, at most twice it.
-/
theorem negative_bottom_gaussian_lower_window_mid_high_split (δ : ℝ) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hv := negative_bottom_gaussian_lower_window_mid_high_value δ
  have hL := negative_bottom_gaussian_lower_window_mid_high_lipschitz δ hlo hhi
    (show (-(67 / 48) : ℝ) ≤ -(133 / 96) by norm_num)
    (show (-(133 / 96) : ℝ) ≤ -(11 / 8) by norm_num)
  have hR := norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))
  have hd : |t - -(133 / 96)| ≤ 1 / 96 := by
    rw [abs_le]; constructor <;> linarith
  have h1 := (abs_le.mp hL).2
  have h2 : 24 * |t - -(133 / 96)| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≤
      24 * (1 / 96) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    gcongr
  linarith

end LeanLab.HelfgottMajor.Decomp431a
