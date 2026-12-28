import LeanLab.ExceptionalSet.BrudernPerelli1998

/-! P0082 page 354. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.BrudernPerelli1998

open Real
open Filter

/-- The scale of P0082 Theorem 1 on page 354 grows faster than every fixed power.
This gives the growth comparison in the sparse sequence remark. -/
theorem tendsto_rpow_div_F (γ d : ℝ) (hγ : 1 < γ) :
    Tendsto (fun x : ℝ => x ^ d / F γ x) atTop (nhds 0) := by
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp Real.tendsto_log_atTop
  have hdecay : Tendsto (fun x : ℝ => Real.exp (-(Real.log x))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop)
  refine squeeze_zero' ?_ ?_ hdecay
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hpow.eventually_ge_atTop (d + 1)] with x hx hd
    have hxpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hsplit : Real.log x ^ γ = Real.log x * Real.log x ^ (γ - 1) := by
      calc
        _ = Real.log x ^ (1 + (γ - 1)) := by rw [show 1 + (γ - 1) = γ by ring]
        _ = _ := by rw [Real.rpow_add hlog, Real.rpow_one]
    rw [F, Real.rpow_def_of_pos hxpos, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    rw [hsplit]
    change d + 1 ≤ Real.log x ^ (γ - 1) at hd
    have hbound := mul_le_mul_of_nonneg_left hd hlog.le
    nlinarith only [hbound]

end LeanLab.ExceptionalSet.BrudernPerelli1998
