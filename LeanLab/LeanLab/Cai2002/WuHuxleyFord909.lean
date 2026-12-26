import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Real

noncomputable section
namespace LeanLab.Cai2002

/-- CONDITIONAL on Ford, Zero-Free Regions for the Riemann Zeta Function,
page 3, Theorem 5. Replacing the absolute height by the absolute height
plus three gives the exact large-height leaf used for Wu. -/
theorem wuHux_zero_free_large_of_ford_909
    (hford : ∀ ρ : ℂ, 3 ≤ |ρ.im| →
      1 - ρ.re ≤ 1 / (57.54 * (log |ρ.im| ^ ((2 : ℝ) / 3) *
        log (log |ρ.im|) ^ ((1 : ℝ) / 3))) → riemannZeta ρ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      3 < |ρ.im| →
      ρ.re ≤ 1 - c / (log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        log (log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  refine ⟨1 / 57.54, by norm_num, ?_⟩
  intro ρ hzero _ _ hheight
  let t := |ρ.im|
  let D (u : ℝ) := log u ^ ((2 : ℝ) / 3) * log (log u) ^ ((1 : ℝ) / 3)
  have ht : 3 ≤ t := hheight.le
  have hlog3 : 1 < log 3 :=
    (lt_log_iff_exp_lt (by norm_num)).2 exp_one_lt_three
  have hlog : 1 < log t :=
    hlog3.trans_le (log_le_log (by norm_num) ht)
  have hlog_mono : log t ≤ log (t + 3) :=
    log_le_log (by linarith) (by linarith)
  have hloglog_mono : log (log t) ≤ log (log (t + 3)) :=
    log_le_log (by linarith) hlog_mono
  have hDpos : 0 < D t := by
    exact mul_pos (rpow_pos_of_pos (by linarith) _)
      (rpow_pos_of_pos (log_pos hlog) _)
  have hDle : D t ≤ D (t + 3) := by
    exact mul_le_mul
      (rpow_le_rpow (by linarith) hlog_mono (by norm_num))
      (rpow_le_rpow (log_pos hlog).le hloglog_mono (by norm_num))
      (rpow_nonneg (log_pos hlog).le _) (rpow_nonneg (by linarith) _)
  have hstrict : 1 / (57.54 * D t) < 1 - ρ.re :=
    lt_of_not_ge (fun h => hford ρ ht h hzero)
  have hm : (1 / 57.54 : ℝ) / D (t + 3) ≤ (1 / 57.54 : ℝ) / D t :=
    div_le_div_of_nonneg_left (by norm_num) hDpos hDle
  have hu : (1 / 57.54 : ℝ) / D t < 1 - ρ.re := by
    simpa only [div_div] using hstrict
  change ρ.re ≤ 1 - (1 / 57.54 : ℝ) / D (t + 3)
  linarith only [hm.trans_lt hu]

end LeanLab.Cai2002
