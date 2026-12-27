import Mathlib

/-!
KUML, opus wave. VERBATIM COPY proof of `leaf_conductor_log_budget` in
`KumchevLiu2007/P10ZeroFree916.lean`.

The target closure is about 650 lab modules, more than the forty minute build
limit allows here, so this file imports only Mathlib and restates the target
verbatim as `TargetStatement`. The statement uses no lab definition.

Proof: with `L = log y`, the modulus bound gives `log q ≤ (B + 1) log L`, and
both `log K` and `(B + 1) log L` are eventually at most half of `L ^ (3 / 4)`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.KUML.ConductorLogBudget

open Filter

/-- Verbatim copy of the statement of
`LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916.leaf_conductor_log_budget`. -/
def TargetStatement : Prop :=
  ∀ (B K : ℝ) (hB : 0 < B) (hK : 1 ≤ K),
    ∀ᶠ y : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ Real.log y ^ (B + 1) →
      Real.log (K * q) ≤ Real.log y ^ (3 / 4 : ℝ)

theorem target : TargetStatement := by
  intro B K hB hK
  have hB1 : 0 < B + 1 := by linarith
  have hc : 0 < 1 / (2 * (B + 1)) := by positivity
  -- eventually in L: log L ≤ c * L^(3/4)
  have hlo := (isLittleO_log_rpow_atTop (r := (3 / 4 : ℝ)) (by norm_num)).bound hc
  -- eventually in L: 2 log K ≤ L^(3/4)
  have hbig : Tendsto (fun L : ℝ => L ^ (3 / 4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hK2 := hbig.eventually_ge_atTop (2 * Real.log K)
  have hL : ∀ᶠ L : ℝ in atTop,
      (‖Real.log L‖ ≤ 1 / (2 * (B + 1)) * ‖L ^ (3 / 4 : ℝ)‖) ∧
      2 * Real.log K ≤ L ^ (3 / 4 : ℝ) ∧ 1 ≤ L :=
    hlo.and (hK2.and (eventually_ge_atTop 1))
  filter_upwards [Real.tendsto_log_atTop.eventually hL] with y hy
  obtain ⟨h1, h2, h3⟩ := hy
  intro q hq hqy
  set L := Real.log y with hLdef
  have hL0 : 0 < L := by linarith
  have hLpow : 0 ≤ L ^ (3 / 4 : ℝ) := Real.rpow_nonneg hL0.le _
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg h3
  rw [Real.norm_of_nonneg hlogL0, Real.norm_of_nonneg hLpow] at h1
  have hq0 : 0 < q := by linarith
  have hK0 : 0 < K := by linarith
  have hlogq : Real.log q ≤ (B + 1) * Real.log L := by
    have := Real.log_le_log hq0 hqy
    rwa [Real.log_rpow hL0] at this
  have hmain : (B + 1) * Real.log L ≤ L ^ (3 / 4 : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 hB1.le
    calc (B + 1) * Real.log L ≤ (B + 1) * (1 / (2 * (B + 1)) * L ^ (3 / 4 : ℝ)) := this
      _ = L ^ (3 / 4 : ℝ) / 2 := by field_simp
  rw [Real.log_mul hK0.ne' hq0.ne']
  linarith

#print axioms target

end LeanLab.KumchevLiu2007.KUML.ConductorLogBudget
