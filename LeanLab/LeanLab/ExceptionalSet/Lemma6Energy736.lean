import LeanLab.ExceptionalSet.State1539Data264

/-!
A comparison for the global energy approach to Brudern and Perelli 1998,
page 367 displays 29 and 30 and page 369 display 39.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Filter Asymptotics
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (calE)

/-- The global energy budget (X^{3-6δ}) eventually exceeds every fixed
constant times the requested parity moment budget. -/
theorem global_energy_exceeds_target (γ δ κ B : ℝ) (hγ : 1 < γ)
    (hδ : 6 * δ < 1) (hκ : 0 ≤ κ) :
    ∀ᶠ N : ℕ in atTop,
      B * N * F γ N ^ 2 * calE γ κ N ^ (-(1 / 3 : ℝ)) < F γ N ^ (3 - 6 * δ) := by
  have he : 0 < 1 - 6 * δ := by linarith
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hg : Tendsto (fun N : ℕ => Real.log N ^ (γ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hlog
  filter_upwards [hg.eventually_ge_atTop (2 / (1 - 6 * δ)),
    hlog.eventually_ge_atTop 0, hnat.eventually_gt_atTop (max 1 (max B 0))]
    with N hNpow hNlog hNsize
  have hN1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hNsize
  have hNB : B < (N : ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hNsize)
  have hN0 : (0 : ℝ) < N := by linarith
  let X := F γ N
  let E := calE γ κ N
  have hX : 0 < X := Real.exp_pos _
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ (Real.rpow_nonneg hNlog _))
  have hsmall : E ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hE (by norm_num)
  have hNgrowth : (N : ℝ) ^ 2 ≤ X ^ (1 - 6 * δ) := by
    have hexp : 2 ≤ Real.log N ^ (γ - 1) * (1 - 6 * δ) := (div_le_iff₀ he).mp hNpow
    have hsplit : Real.log N ^ (γ - 1) * Real.log N = Real.log N ^ γ := by
      calc
        _ = Real.log N ^ (γ - 1) * Real.log N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (Real.log_pos hN1), sub_add_cancel]
    calc
      (N : ℝ) ^ 2 = Real.exp (2 * Real.log N) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
      _ ≤ Real.exp (Real.log N ^ γ * (1 - 6 * δ)) := by
        apply Real.exp_le_exp.mpr
        rw [← hsplit]
        convert mul_le_mul_of_nonneg_right hexp hNlog using 1
        ring
      _ = X ^ (1 - 6 * δ) := (Real.exp_mul _ _)
  have hterm : B * E ^ (-(1 / 3 : ℝ)) < N := by
    by_cases hB : 0 ≤ B
    · calc
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hsmall hB
        _ < N := by simpa using hNB
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hB) (Real.rpow_nonneg (by linarith) _)).trans_lt hN0
  calc
    B * N * X ^ 2 * E ^ (-(1 / 3 : ℝ)) = (B * E ^ (-(1 / 3 : ℝ))) * (N * X ^ 2) := by ring
    _ < N * (N * X ^ 2) := mul_lt_mul_of_pos_right hterm (by positivity)
    _ = (N : ℝ) ^ 2 * X ^ 2 := by ring
    _ ≤ X ^ (1 - 6 * δ) * X ^ 2 := mul_le_mul_of_nonneg_right hNgrowth (sq_nonneg _)
    _ = X ^ (3 - 6 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hX]
      congr 1
      norm_num
      ring

example : ∀ᶠ N : ℕ in atTop,
    (1 : ℝ) * N * F (5 / 4) N ^ 2 * calE (5 / 4) 1 N ^ (-(1 / 3 : ℝ)) <
      F (5 / 4) N ^ ((3 : ℝ) - 6 * (1 / 100)) :=
  global_energy_exceeds_target (5 / 4) (1 / 100) 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- The exponential saving in the derivative order falls below every fixed
positive multiple of the inverse square saving. -/
theorem exponential_saving_lt_inverse_square (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-(k : ℝ)) < c / (k : ℝ) ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := isLittleO_exp_neg_mul_rpow_atTop hlog (-2 : ℝ)
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (hl.bound (half_pos hc)), Filter.eventually_gt_atTop (0 : ℕ)]
    with k hk hk0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h₂ : (2 : ℝ) ^ (-(k : ℝ)) = Real.exp (-(Real.log 2) * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hkpow : (k : ℝ) ^ (-2 : ℝ) = ((k : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hkR.le, Real.rpow_two]
  have hle : Real.exp (-(Real.log 2) * (k : ℝ)) ≤ (c / 2) * ((k : ℝ) ^ 2)⁻¹ := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      hkpow, abs_of_nonneg (show 0 ≤ ((k : ℝ) ^ 2)⁻¹ by positivity)] using hk
  rw [h₂]
  exact hle.trans_lt (by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity))

example : ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ (-(k : ℝ)) < 1 / (k : ℝ) ^ 2 :=
  exponential_saving_lt_inverse_square 1 (by norm_num)

end LeanLab.ExceptionalSet.Task736
