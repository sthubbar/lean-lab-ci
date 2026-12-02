import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanLab.ExceptionalSet.State1539Data264

/-!
Brüdern and Perelli 1998, page 364, case ii d.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct750

open Filter Topology
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (calE)

/-- The target scale in P0082 page 364 case ii d is eventually smaller
than a fixed absolute exponential error at any fixed positive cutoff exponent.
This bounds the reach of the absolute estimate used in case ii b. -/
theorem fixed_absolute_error_exceeds_near_zero_scale_task750
    (γ κ δ b c C : ℝ) (hγ : γ < 3 / 2) (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) <
        C * F γ N * Real.exp (-b / (6 * δ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun N : ℕ => calE γ κ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop (by linarith : 0 < 3 - 2 * γ)).comp hlog).const_mul_atTop hκ)
  have hscale : Tendsto (fun N : ℕ => c * calE γ κ N ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hE)
  filter_upwards [(tendsto_order.mp hscale).2 _ (mul_pos hC (Real.exp_pos _))] with N hN
  have h := mul_lt_mul_of_pos_right hN (show 0 < F γ N from Real.exp_pos _)
  convert h using 1 <;> ring

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct750
