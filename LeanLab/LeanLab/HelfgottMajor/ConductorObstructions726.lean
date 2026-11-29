import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanLab.HelfgottMajor.ZeroCount1623
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
Source audit of the conductor leaves in DecompF1618 and DecompF1619.
P0014 page 38 display 4.26 bounds a zero count in terms of the conductor.
It does not bound every conductor by a function of a fixed height.
These witnesses refute those extra conductor restrictions. They assert no paper error.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ConductorObstructions726
open Real

/-- P0014 page 38 display 4.26 source audit. The conductor leaf of DecompF1619
fails at height one hundred and modulus two to the power two thousand. -/
theorem log_conductor_quadratic_counterexample :
    (0.1 : ℝ) * 100 ^ 2 < Real.log ((2 ^ 2000 : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h := Real.log_two_gt_d9
  norm_num at *
  linarith

/-- P0014 page 38 display 4.26 source audit. A concrete nonzero modulus whose
logarithmic conductor term exceeds the proposed fixed exponential budget.
The modulus is the natural ceiling of exp of ten times exp sixty. -/
theorem conductor_fixed_budget_counterexample :
    let q : ℕ := ⌈Real.exp (10 * Real.exp 60)⌉₊
    q ≠ 0 ∧ Real.exp (0.6 * (100 : ℝ)) / 4 <
      0.15 * Real.log (q : ℝ) + 3.389 := by
  dsimp
  have hp : 0 < Real.exp (10 * Real.exp 60) := Real.exp_pos _
  refine ⟨(Nat.ceil_pos.mpr hp).ne', ?_⟩
  have hl : 10 * Real.exp 60 ≤
      Real.log ((⌈Real.exp (10 * Real.exp 60)⌉₊ : ℕ) : ℝ) := by
    calc
      10 * Real.exp 60 = Real.log (Real.exp (10 * Real.exp 60)) :=
        (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log hp (Nat.le_ceil _)
  norm_num
  nlinarith [Real.exp_pos (60 : ℝ)]

/-- Diagnostic witness for the two conductor independent main term budgets.
P0014 page 38 display 4.26 retains the conductor in the logarithm.
At height one hundred the explicit nonzero modulus below refutes both lab bounds. -/
theorem book_main_and_conductor_witness :
    let q : ℕ := ⌈exp (10 * exp 60)⌉₊
    q ≠ 0 ∧ exp 60 / 2 < LeanLab.HelfgottMajor.ZeroCount1623.bookMain q 101 ∧
      exp 60 / 4 < 101 / (2 * π) * log (q : ℝ) := by
  let q : ℕ := ⌈exp (10 * exp 60)⌉₊
  change q ≠ 0 ∧ exp 60 / 2 < LeanLab.HelfgottMajor.ZeroCount1623.bookMain q 101 ∧
    exp 60 / 4 < 101 / (2 * π) * log (q : ℝ)
  have hc : exp (10 * exp 60) ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (exp_pos _) hc
  have hq : q ≠ 0 := by exact_mod_cast hq0.ne'
  have hl : 10 * exp 60 ≤ log (q : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hc
  have hl0 : 0 ≤ log (q : ℝ) := le_trans (by positivity) hl
  have hpi : 0 < 2 * π := by positivity
  have hcoef : 1 ≤ 101 / (2 * π) := by
    apply (le_div_iff₀ hpi).mpr
    have := Real.pi_lt_four
    linarith
  have hproduct : log (q : ℝ) ≤ 101 / (2 * π) * log (q : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hl0
  have hden : 0 < 2 * π * exp 1 := by positivity
  have hsmall : 2 * π * exp 1 ≤ 24 := by
    have h := mul_le_mul (show 2 * π ≤ 8 by linarith [Real.pi_lt_four])
      Real.exp_one_lt_three.le (Real.exp_pos 1).le (by norm_num : (0 : ℝ) ≤ 8)
    norm_num at h ⊢
    exact h
  have harg : (q : ℝ) ≤ (q : ℝ) * 101 / (2 * π * exp 1) := by
    apply (le_div_iff₀ hden).mpr
    exact mul_le_mul_of_nonneg_left (le_trans hsmall (by norm_num)) hq0.le
  have hlogarg := Real.log_le_log hq0 harg
  have hmain : log (q : ℝ) ≤ LeanLab.HelfgottMajor.ZeroCount1623.bookMain q 101 := by
    unfold LeanLab.HelfgottMajor.ZeroCount1623.bookMain
    exact hproduct.trans (mul_le_mul_of_nonneg_left hlogarg (by positivity))
  have he := exp_pos (60 : ℝ)
  exact ⟨hq, by linarith, by linarith⟩

end LeanLab.HelfgottMajor.ConductorObstructions726
