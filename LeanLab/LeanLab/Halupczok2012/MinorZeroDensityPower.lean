import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
The logarithmic power in Perelli and Pintz 1993 page 47 display 18.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Filter Real

/-- An extra logarithmic power cannot be absorbed into the exponent slack
of the PP1993 density estimate uniformly up to the line of real part one. -/
theorem density_log_power_not_absorbed {d : ℝ} (hd : 14 < d) (δ C : ℝ) :
    ¬ ∀ U σ : ℝ, 2 ≤ U → 7 / 12 ≤ σ → σ < 1 →
      log U ^ d ≤ C * U ^ (δ * (1 - σ)) * log U ^ (14 : ℝ) := by
  intro h
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hd)).eventually_gt_atTop (C * exp δ)
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (3 : ℝ)).and hlarge).exists
  have htp : 0 < t := by linarith
  have hU : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have hlow : 7 / 12 ≤ 1 - 1 / t := by
    have haux : 1 / t ≤ (5 / 12 : ℝ) := (div_le_iff₀ htp).2 (by linarith)
    linarith
  have hhigh : 1 - 1 / t < 1 := sub_lt_self _ (one_div_pos.mpr htp)
  have he : exp t ^ (δ * (1 - (1 - 1 / t))) = exp δ := by
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    field_simp
    ring
  have hb := h (exp t) (1 - 1 / t) hU hlow hhigh
  rw [log_exp, he] at hb
  have hle : t ^ (d - 14) ≤ C * exp δ := by
    rw [rpow_sub htp]
    exact (div_le_iff₀ (rpow_pos_of_pos htp _)).2 hb
  exact hlt.not_ge hle

end LeanLab.Halupczok2012
